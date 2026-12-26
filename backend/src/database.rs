//! Shared persistent SQLite connection setup and migration runner.
//!
//! Connection setup, PRAGMAs, `schema_migrations`, and the ordered migration
//! registry live here so accounts and post ordering share one database handle
//! and transaction boundary.

use std::path::Path;
use std::sync::{Mutex, MutexGuard};

use diesel::connection::SimpleConnection;
use diesel::prelude::*;
use diesel::sqlite::SqliteConnection;

/// Storage-level database initialization failures.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DatabaseError {
	/// Any connection, PRAGMA, migration, or lock failure.
	Internal,
}

const MIGRATION_ACCOUNTS_UP: &str =
	include_str!("../migrations/20261226000000_create_accounts/up.sql");
const MIGRATION_STRICT_ACCOUNTS_UP: &str =
	include_str!("../migrations/20261226000001_strict_accounts/up.sql");
const MIGRATION_POST_ORDER_UP: &str =
	include_str!("../migrations/20261226000002_post_order/up.sql");
const MIGRATION_CREATE_POSTS_UP: &str =
	include_str!("../migrations/20261226000003_create_posts/up.sql");
const MIGRATION_USED_POST_IDS_UP: &str =
	include_str!("../migrations/20261226000004_create_used_post_ids/up.sql");
const MIGRATION_CREATE_REPLIES_UP: &str =
	include_str!("../migrations/20261226000005_create_replies/up.sql");

/// Ordered migration registry. Applied IDs are recorded in `schema_migrations`
/// and skipped on subsequent opens.
const MIGRATIONS: &[(&str, &str)] = &[
	("20261226000000_create_accounts", MIGRATION_ACCOUNTS_UP),
	(
		"20261226000001_strict_accounts",
		MIGRATION_STRICT_ACCOUNTS_UP,
	),
	("20261226000002_post_order", MIGRATION_POST_ORDER_UP),
	("20261226000003_create_posts", MIGRATION_CREATE_POSTS_UP),
	(
		"20261226000004_create_used_post_ids",
		MIGRATION_USED_POST_IDS_UP,
	),
	("20261226000005_create_replies", MIGRATION_CREATE_REPLIES_UP),
];

const MIGRATIONS_TABLE: &str = "CREATE TABLE IF NOT EXISTS schema_migrations (
    id TEXT NOT NULL COLLATE BINARY PRIMARY KEY
) STRICT;";

#[derive(Debug, diesel::QueryableByName)]
struct MigrationRow {
	#[diesel(sql_type = diesel::sql_types::Text)]
	id: String,
}

/// Shared persistent SQLite database handle.
pub struct Database {
	connection: Mutex<SqliteConnection>,
}

impl Database {
	/// Opens the database at `path` and runs idempotent migrations in order.
	pub fn open(path: impl AsRef<Path>) -> Result<Self, DatabaseError> {
		let mut connection = open_connection(path)?;
		apply_migrations(&mut connection)?;
		Ok(Self {
			connection: Mutex::new(connection),
		})
	}

	/// Locks the shared connection for a storage operation.
	pub fn lock_connection(&self) -> Result<MutexGuard<'_, SqliteConnection>, DatabaseError> {
		self.connection.lock().map_err(|_| DatabaseError::Internal)
	}
}

/// Every SQL migration file under `backend/migrations`, embedded at compile
/// time as `(path relative to migrations/, contents)` pairs. The paths are
/// sorted lexicographically and cover both `down.sql` and `up.sql` for each
/// migration directory.
const MIGRATION_FILES: &[(&str, &str)] = &[
	(
		"20261226000000_create_accounts/down.sql",
		include_str!("../migrations/20261226000000_create_accounts/down.sql"),
	),
	(
		"20261226000000_create_accounts/up.sql",
		include_str!("../migrations/20261226000000_create_accounts/up.sql"),
	),
	(
		"20261226000001_strict_accounts/down.sql",
		include_str!("../migrations/20261226000001_strict_accounts/down.sql"),
	),
	(
		"20261226000001_strict_accounts/up.sql",
		include_str!("../migrations/20261226000001_strict_accounts/up.sql"),
	),
	(
		"20261226000002_post_order/down.sql",
		include_str!("../migrations/20261226000002_post_order/down.sql"),
	),
	(
		"20261226000002_post_order/up.sql",
		include_str!("../migrations/20261226000002_post_order/up.sql"),
	),
	(
		"20261226000003_create_posts/down.sql",
		include_str!("../migrations/20261226000003_create_posts/down.sql"),
	),
	(
		"20261226000003_create_posts/up.sql",
		include_str!("../migrations/20261226000003_create_posts/up.sql"),
	),
	(
		"20261226000004_create_used_post_ids/down.sql",
		include_str!("../migrations/20261226000004_create_used_post_ids/down.sql"),
	),
	(
		"20261226000004_create_used_post_ids/up.sql",
		include_str!("../migrations/20261226000004_create_used_post_ids/up.sql"),
	),
	(
		"20261226000005_create_replies/down.sql",
		include_str!("../migrations/20261226000005_create_replies/down.sql"),
	),
	(
		"20261226000005_create_replies/up.sql",
		include_str!("../migrations/20261226000005_create_replies/up.sql"),
	),
];

/// Lists every SQL migration file path under `backend/migrations`, relative to
/// that directory and sorted lexicographically.
pub fn migration_file_paths() -> Vec<String> {
	MIGRATION_FILES
		.iter()
		.map(|(path, _)| (*path).to_owned())
		.collect()
}

/// Opens a raw connection with the backend's PRAGMAs and migrations applied.
pub fn open_connection(path: impl AsRef<Path>) -> Result<SqliteConnection, DatabaseError> {
	let path = path.as_ref();
	if path != Path::new(":memory:")
		&& let Some(parent) = path.parent()
		&& !parent.as_os_str().is_empty()
	{
		std::fs::create_dir_all(parent).map_err(|_| DatabaseError::Internal)?;
	}
	let database_url = path.to_string_lossy();
	let mut connection =
		SqliteConnection::establish(&database_url).map_err(|_| DatabaseError::Internal)?;
	for pragma in [
		"PRAGMA busy_timeout = 5000;",
		"PRAGMA journal_mode = WAL;",
		"PRAGMA synchronous = NORMAL;",
		"PRAGMA foreign_keys = ON;",
	] {
		connection
			.batch_execute(pragma)
			.map_err(|_| DatabaseError::Internal)?;
	}
	Ok(connection)
}

/// Applies every registered migration transactionally, skipping applied IDs.
pub fn apply_migrations(connection: &mut SqliteConnection) -> Result<(), DatabaseError> {
	connection
		.batch_execute(MIGRATIONS_TABLE)
		.map_err(|_| DatabaseError::Internal)?;
	for (id, sql) in MIGRATIONS {
		connection
			.transaction::<(), diesel::result::Error, _>(|connection| {
				let applied = diesel::sql_query("SELECT id FROM schema_migrations WHERE id = ?")
					.bind::<diesel::sql_types::Text, _>(*id)
					.load::<MigrationRow>(connection)?
					.iter()
					.any(|row| row.id == *id);
				if applied {
					return Ok(());
				}
				connection.batch_execute(sql)?;
				diesel::sql_query("INSERT INTO schema_migrations (id) VALUES (?)")
					.bind::<diesel::sql_types::Text, _>(*id)
					.execute(connection)?;
				Ok(())
			})
			.map_err(|_| DatabaseError::Internal)?;
	}
	Ok(())
}

#[cfg(test)]
mod tests {
	use std::path::PathBuf;
	use std::sync::atomic::{AtomicU64, Ordering};

	use diesel::connection::SimpleConnection;
	use diesel::prelude::*;
	use diesel::sql_types::{BigInt, Integer, Nullable, Text};
	use diesel::sqlite::SqliteConnection;
	use quickcheck::{Arbitrary, Gen, empty_shrinker};
	use quickcheck_macros::quickcheck;

	use super::{
		Database, MIGRATION_ACCOUNTS_UP, MIGRATION_CREATE_POSTS_UP, MIGRATION_POST_ORDER_UP,
		MIGRATION_STRICT_ACCOUNTS_UP, apply_migrations, open_connection,
	};
	use crate::domain::{Post, PostId};
	use crate::visibility::{PostStatus, Visibility};

	const POSTS_MIGRATION_ID: &str = "20261226000003_create_posts";
	const POSTS_UP: &str = include_str!("../migrations/20261226000003_create_posts/up.sql");
	const POSTS_DOWN: &str = include_str!("../migrations/20261226000003_create_posts/down.sql");
	const USED_POST_IDS_MIGRATION_ID: &str = "20261226000004_create_used_post_ids";
	const USED_POST_IDS_UP: &str =
		include_str!("../migrations/20261226000004_create_used_post_ids/up.sql");
	const USED_POST_IDS_DOWN: &str =
		include_str!("../migrations/20261226000004_create_used_post_ids/down.sql");

	struct TempDir {
		path: PathBuf,
	}

	impl TempDir {
		fn new(label: &str) -> Self {
			static NEXT: AtomicU64 = AtomicU64::new(0);
			let id = NEXT.fetch_add(1, Ordering::Relaxed);
			let path = std::env::temp_dir().join(format!(
				"formal-twitter-database-{label}-{}-{id}",
				std::process::id()
			));
			let _ = std::fs::remove_dir_all(&path);
			std::fs::create_dir_all(&path).expect("create temporary database directory");
			Self { path }
		}
	}

	impl Drop for TempDir {
		fn drop(&mut self) {
			let _ = std::fs::remove_dir_all(&self.path);
		}
	}

	#[derive(Debug, diesel::QueryableByName)]
	struct SqlTextRow {
		#[diesel(sql_type = Text)]
		sql: String,
	}

	#[derive(Debug, diesel::QueryableByName)]
	struct MigrationIdRow {
		#[diesel(sql_type = Text)]
		id: String,
	}

	#[derive(Debug, diesel::QueryableByName)]
	struct CountRow {
		#[diesel(sql_type = BigInt)]
		count: i64,
	}

	#[derive(Debug, diesel::QueryableByName)]
	struct TableColumn {
		#[diesel(sql_type = Text)]
		name: String,
		#[diesel(sql_type = Text)]
		column_type: String,
		#[diesel(sql_type = Integer)]
		not_null: i32,
		#[diesel(sql_type = Integer)]
		primary_key: i32,
	}

	#[derive(Debug, diesel::QueryableByName)]
	struct ForeignKeyRow {
		#[diesel(sql_type = Text)]
		target_table: String,
		#[diesel(sql_type = Text)]
		source_column: String,
		#[diesel(sql_type = Text)]
		target_column: String,
	}

	#[derive(Debug, diesel::QueryableByName)]
	struct UsedPostIdRow {
		#[diesel(sql_type = BigInt)]
		post_id: i64,
	}

	#[derive(Debug, diesel::QueryableByName)]
	struct StoredPostRow {
		#[diesel(sql_type = Text)]
		author: String,
		#[diesel(sql_type = Text)]
		text: String,
		#[diesel(sql_type = Text)]
		visibility: String,
		#[diesel(sql_type = Text)]
		status: String,
		#[diesel(sql_type = Nullable<BigInt>)]
		parent_id: Option<i64>,
	}

	#[derive(Debug, diesel::QueryableByName)]
	struct ReplyRow {
		#[diesel(sql_type = BigInt)]
		parent_id: i64,
		#[diesel(sql_type = BigInt)]
		child_id: i64,
	}

	fn open_memory_connection() -> Option<SqliteConnection> {
		let mut connection = SqliteConnection::establish(":memory:").ok()?;
		connection.batch_execute("PRAGMA foreign_keys = ON;").ok()?;
		connection.batch_execute(MIGRATION_ACCOUNTS_UP).ok()?;
		connection.batch_execute(POSTS_UP).ok()?;
		connection.batch_execute(USED_POST_IDS_UP).ok()?;
		Some(connection)
	}

	fn migrated_memory_connection() -> SqliteConnection {
		let mut connection = open_connection(":memory:").expect("open migrated test database");
		apply_migrations(&mut connection).expect("apply migrations");
		connection
	}

	fn memory_connection_with_schema() -> SqliteConnection {
		let mut connection = open_memory_connection().expect("set up test database");
		insert_account(&mut connection, "alice").expect("insert alice account");
		connection
	}

	fn insert_account(
		connection: &mut SqliteConnection,
		username: &str,
	) -> diesel::QueryResult<usize> {
		diesel::sql_query(
			"INSERT INTO accounts (username, password, default_visibility) \
			 VALUES (?, 'pw', 'everyone')",
		)
		.bind::<Text, _>(username)
		.execute(connection)
	}

	fn insert_post(
		connection: &mut SqliteConnection,
		id: i64,
		author: &str,
		text: &str,
		visibility: &str,
		status: &str,
		parent_id: Option<i64>,
	) -> diesel::QueryResult<usize> {
		diesel::sql_query(
			"INSERT INTO posts (id, author, text, visibility, status, parent_id) \
			 VALUES (?, ?, ?, ?, ?, ?)",
		)
		.bind::<BigInt, _>(id)
		.bind::<Text, _>(author)
		.bind::<Text, _>(text)
		.bind::<Text, _>(visibility)
		.bind::<Text, _>(status)
		.bind::<Nullable<BigInt>, _>(parent_id)
		.execute(connection)
	}

	fn insert_used_post_id(
		connection: &mut SqliteConnection,
		id: i64,
	) -> diesel::QueryResult<usize> {
		diesel::sql_query("INSERT INTO used_post_ids (post_id) VALUES (?)")
			.bind::<BigInt, _>(id)
			.execute(connection)
	}

	fn insert_reply(
		connection: &mut SqliteConnection,
		parent_id: i64,
		child_id: i64,
	) -> diesel::QueryResult<usize> {
		diesel::sql_query("INSERT INTO replies (parent_id, child_id) VALUES (?, ?)")
			.bind::<BigInt, _>(parent_id)
			.bind::<BigInt, _>(child_id)
			.execute(connection)
	}

	fn replies_table_sql(connection: &mut SqliteConnection) -> Option<String> {
		diesel::sql_query("SELECT sql FROM sqlite_master WHERE type = 'table' AND name = 'replies'")
			.load::<SqlTextRow>(connection)
			.expect("read replies table definition")
			.into_iter()
			.next()
			.map(|row| row.sql)
	}

	fn replies_table_columns(connection: &mut SqliteConnection) -> Vec<TableColumn> {
		diesel::sql_query(
			"SELECT name, type AS column_type, \"notnull\" AS not_null, \
			 pk AS primary_key FROM pragma_table_info('replies') ORDER BY cid",
		)
		.load::<TableColumn>(connection)
		.expect("read replies table columns")
	}

	fn replies_foreign_keys(connection: &mut SqliteConnection) -> Vec<ForeignKeyRow> {
		diesel::sql_query(
			"SELECT \"table\" AS target_table, \"from\" AS source_column, \
			 \"to\" AS target_column FROM pragma_foreign_key_list('replies') \
			 ORDER BY id, seq",
		)
		.load::<ForeignKeyRow>(connection)
		.expect("read replies foreign keys")
	}

	fn load_replies(connection: &mut SqliteConnection) -> diesel::QueryResult<Vec<(i64, i64)>> {
		Ok(diesel::sql_query(
			"SELECT parent_id, child_id FROM replies ORDER BY parent_id, child_id",
		)
		.load::<ReplyRow>(connection)?
		.into_iter()
		.map(|row| (row.parent_id, row.child_id))
		.collect())
	}

	fn raw_execute(connection: &mut SqliteConnection, sql: &str) -> diesel::QueryResult<usize> {
		diesel::sql_query(sql).execute(connection)
	}

	fn posts_table_sql(connection: &mut SqliteConnection) -> Option<String> {
		diesel::sql_query("SELECT sql FROM sqlite_master WHERE type = 'table' AND name = 'posts'")
			.load::<SqlTextRow>(connection)
			.expect("read posts table definition")
			.into_iter()
			.next()
			.map(|row| row.sql)
	}

	fn posts_table_columns(connection: &mut SqliteConnection) -> Vec<TableColumn> {
		diesel::sql_query(
			"SELECT name, type AS column_type, \"notnull\" AS not_null, \
			 pk AS primary_key FROM pragma_table_info('posts') ORDER BY cid",
		)
		.load::<TableColumn>(connection)
		.expect("read posts table columns")
	}

	fn posts_foreign_keys(connection: &mut SqliteConnection) -> Vec<ForeignKeyRow> {
		diesel::sql_query(
			"SELECT \"table\" AS target_table, \"from\" AS source_column, \
			 \"to\" AS target_column FROM pragma_foreign_key_list('posts') \
			 ORDER BY id, seq",
		)
		.load::<ForeignKeyRow>(connection)
		.expect("read posts foreign keys")
	}

	fn used_post_ids_table_sql(connection: &mut SqliteConnection) -> Option<String> {
		diesel::sql_query(
			"SELECT sql FROM sqlite_master WHERE type = 'table' AND name = 'used_post_ids'",
		)
		.load::<SqlTextRow>(connection)
		.expect("read used_post_ids table definition")
		.into_iter()
		.next()
		.map(|row| row.sql)
	}

	fn used_post_ids_table_columns(connection: &mut SqliteConnection) -> Vec<TableColumn> {
		diesel::sql_query(
			"SELECT name, type AS column_type, \"notnull\" AS not_null, \
			 pk AS primary_key FROM pragma_table_info('used_post_ids') ORDER BY cid",
		)
		.load::<TableColumn>(connection)
		.expect("read used_post_ids table columns")
	}

	fn used_post_ids_foreign_keys(connection: &mut SqliteConnection) -> Vec<ForeignKeyRow> {
		diesel::sql_query(
			"SELECT \"table\" AS target_table, \"from\" AS source_column, \
			 \"to\" AS target_column FROM pragma_foreign_key_list('used_post_ids') \
			 ORDER BY id, seq",
		)
		.load::<ForeignKeyRow>(connection)
		.expect("read used_post_ids foreign keys")
	}

	fn load_used_post_ids(connection: &mut SqliteConnection) -> Vec<i64> {
		diesel::sql_query("SELECT post_id FROM used_post_ids ORDER BY post_id")
			.load::<UsedPostIdRow>(connection)
			.expect("read used post ids")
			.into_iter()
			.map(|row| row.post_id)
			.collect()
	}

	fn used_post_id_count(connection: &mut SqliteConnection) -> i64 {
		diesel::sql_query("SELECT COUNT(*) AS count FROM used_post_ids")
			.load::<CountRow>(connection)
			.expect("count used_post_ids rows")
			.into_iter()
			.next()
			.expect("count query returns one row")
			.count
	}

	fn post_count(connection: &mut SqliteConnection) -> i64 {
		diesel::sql_query("SELECT COUNT(*) AS count FROM posts")
			.load::<CountRow>(connection)
			.expect("count posts rows")
			.into_iter()
			.next()
			.expect("count query returns one row")
			.count
	}

	fn load_post(
		connection: &mut SqliteConnection,
		id: i64,
	) -> diesel::QueryResult<Option<StoredPostRow>> {
		let mut rows = diesel::sql_query(
			"SELECT author, text, visibility, status, parent_id FROM posts WHERE id = ?",
		)
		.bind::<BigInt, _>(id)
		.load::<StoredPostRow>(connection)?;
		Ok(rows.pop())
	}

	fn migration_ids(connection: &mut SqliteConnection) -> Vec<String> {
		diesel::sql_query("SELECT id FROM schema_migrations ORDER BY id")
			.load::<MigrationIdRow>(connection)
			.expect("read schema migrations")
			.into_iter()
			.map(|row| row.id)
			.collect()
	}

	fn visibility_to_str(visibility: Visibility) -> &'static str {
		match visibility {
			Visibility::Everyone => "everyone",
			Visibility::FollowersOnly => "followers_only",
		}
	}

	fn visibility_from_str(value: &str) -> Option<Visibility> {
		match value {
			"everyone" => Some(Visibility::Everyone),
			"followers_only" => Some(Visibility::FollowersOnly),
			_ => None,
		}
	}

	fn post_status_to_str(status: PostStatus) -> &'static str {
		match status {
			PostStatus::Live => "live",
			PostStatus::Deleted => "deleted",
		}
	}

	fn post_status_from_str(value: &str) -> Option<PostStatus> {
		match value {
			"live" => Some(PostStatus::Live),
			"deleted" => Some(PostStatus::Deleted),
			_ => None,
		}
	}

	fn generated_visibility(g: &mut Gen) -> Visibility {
		if bool::arbitrary(g) {
			Visibility::Everyone
		} else {
			Visibility::FollowersOnly
		}
	}

	fn generated_post_status(g: &mut Gen) -> PostStatus {
		if bool::arbitrary(g) {
			PostStatus::Live
		} else {
			PostStatus::Deleted
		}
	}

	// Mirrors ImplProofs.migration-file-paths-match-expected-listing: the
	// compile-time embedded migration listing contains both SQL scripts for
	// every migration directory, relative to backend/migrations and sorted.
	#[test]
	fn migration_file_paths_lists_every_sql_migration_file() {
		let expected: Vec<String> = [
			"20261226000000_create_accounts/down.sql",
			"20261226000000_create_accounts/up.sql",
			"20261226000001_strict_accounts/down.sql",
			"20261226000001_strict_accounts/up.sql",
			"20261226000002_post_order/down.sql",
			"20261226000002_post_order/up.sql",
			"20261226000003_create_posts/down.sql",
			"20261226000003_create_posts/up.sql",
			"20261226000004_create_used_post_ids/down.sql",
			"20261226000004_create_used_post_ids/up.sql",
			"20261226000005_create_replies/down.sql",
			"20261226000005_create_replies/up.sql",
		]
		.iter()
		.map(|path| (*path).to_owned())
		.collect();
		assert_eq!(super::migration_file_paths(), expected);
	}

	// SQLite schema tests for the posts migration are storage-level; their
	// column constraints reflect the spec's closed Visibility and PostStatus
	// types and the Post record fields from spec/Twitter.agda. The visibility
	// and status acceptance tests align with the encoding classification
	// proofs in ImplProofs.agda.
	#[test]
	fn posts_up_creates_strict_table_with_expected_columns_and_foreign_keys() {
		let mut connection = memory_connection_with_schema();
		let sql = posts_table_sql(&mut connection).expect("posts table must exist");
		let upper = sql.to_uppercase();
		assert!(upper.contains("STRICT"), "posts must be STRICT: {sql}");

		let columns = posts_table_columns(&mut connection);
		let expected = [
			("id", "INTEGER", 1, 1),
			("author", "TEXT", 1, 0),
			("text", "TEXT", 1, 0),
			("visibility", "TEXT", 1, 0),
			("status", "TEXT", 1, 0),
			("parent_id", "INTEGER", 0, 0),
		];
		assert_eq!(columns.len(), expected.len());
		for (column, (name, column_type, not_null, primary_key)) in columns.iter().zip(expected) {
			assert_eq!(column.name, name);
			assert!(
				column.column_type.eq_ignore_ascii_case(column_type),
				"column {} has type {}",
				column.name,
				column.column_type
			);
			assert_eq!(column.not_null, not_null, "{} notnull", column.name);
			assert_eq!(column.primary_key, primary_key, "{} pk", column.name);
		}

		let foreign_keys = posts_foreign_keys(&mut connection);
		assert_eq!(foreign_keys.len(), 2);
		assert!(foreign_keys.iter().any(|key| {
			key.source_column == "author"
				&& key.target_table == "accounts"
				&& key.target_column == "username"
		}));
		assert!(foreign_keys.iter().any(|key| {
			key.source_column == "parent_id"
				&& key.target_table == "posts"
				&& key.target_column == "id"
		}));
	}

	// Storage constraints reflect the spec's closed Visibility and PostStatus
	// types, the Post record's required author/text fields, and the World
	// invariant that a post belongs to an existing account and optional parent.
	#[test]
	fn posts_constraints_accept_valid_rows_and_reject_invalid_rows() {
		let mut connection = memory_connection_with_schema();
		insert_account(&mut connection, "bob").expect("insert bob account");

		insert_post(
			&mut connection,
			1,
			"alice",
			"root",
			"everyone",
			"live",
			None,
		)
		.expect("insert live public root post");
		insert_post(
			&mut connection,
			2,
			"bob",
			"reply",
			"followers_only",
			"deleted",
			Some(1),
		)
		.expect("insert deleted followers-only reply");
		insert_post(&mut connection, 3, "alice", "", "everyone", "deleted", None)
			.expect("insert empty-text deleted post");
		insert_post(
			&mut connection,
			4,
			"bob",
			"line1\nline2 😀",
			"followers_only",
			"live",
			Some(1),
		)
		.expect("insert unicode followers-only reply");

		for (index, visibility) in [
			"",
			"Everyone",
			"FOLLOWERS_ONLY",
			"followers-only",
			" followers_only",
			"followers_only ",
			"everyone\n",
			"followers_only\n",
		]
		.into_iter()
		.enumerate()
		{
			assert!(
				insert_post(
					&mut connection,
					100 + index as i64,
					"alice",
					"text",
					visibility,
					"live",
					None,
				)
				.is_err(),
				"invalid visibility {visibility:?} must be rejected"
			);
		}

		for (index, status) in [
			"",
			"Live",
			"DELETED",
			"delete",
			" live",
			"live ",
			"deleted\n",
			"live\n",
		]
		.into_iter()
		.enumerate()
		{
			assert!(
				insert_post(
					&mut connection,
					200 + index as i64,
					"alice",
					"text",
					"everyone",
					status,
					None,
				)
				.is_err(),
				"invalid status {status:?} must be rejected"
			);
		}

		assert!(
			insert_post(
				&mut connection,
				300,
				"missing-author",
				"text",
				"everyone",
				"live",
				None,
			)
			.is_err(),
			"missing author account must violate the foreign key"
		);
		assert!(
			insert_post(
				&mut connection,
				301,
				"alice",
				"text",
				"everyone",
				"live",
				Some(999),
			)
			.is_err(),
			"missing parent post must violate the foreign key"
		);
		assert!(
			insert_post(
				&mut connection,
				1,
				"alice",
				"duplicate",
				"everyone",
				"live",
				None,
			)
			.is_err(),
			"duplicate post id must violate the primary key"
		);

		for sql in [
			"INSERT INTO posts (id, author, text, visibility, status, parent_id) \
			 VALUES (400, NULL, 'x', 'everyone', 'live', NULL)",
			"INSERT INTO posts (id, author, text, visibility, status, parent_id) \
			 VALUES (401, 'alice', NULL, 'everyone', 'live', NULL)",
			"INSERT INTO posts (id, author, text, visibility, status, parent_id) \
			 VALUES (402, 'alice', 'x', NULL, 'live', NULL)",
			"INSERT INTO posts (id, author, text, visibility, status, parent_id) \
			 VALUES (403, 'alice', 'x', 'everyone', NULL, NULL)",
			"INSERT INTO posts (id, author, visibility, status, parent_id) \
			 VALUES (404, 'alice', 'everyone', 'live', NULL)",
			"INSERT INTO posts (id, author, text, visibility, status, parent_id) \
			 VALUES ('not-an-integer', 'alice', 'x', 'everyone', 'live', NULL)",
			"INSERT INTO posts (id, author, text, visibility, status, parent_id) \
			 VALUES (405, X'00', 'x', 'everyone', 'live', NULL)",
			"INSERT INTO posts (id, author, text, visibility, status, parent_id) \
			 VALUES (406, 'alice', X'00', 'everyone', 'live', NULL)",
		] {
			assert!(
				raw_execute(&mut connection, sql).is_err(),
				"statement must be rejected: {sql}"
			);
		}

		assert_eq!(post_count(&mut connection), 4);
	}

	#[test]
	fn posts_down_removes_table_and_up_can_be_reapplied() {
		let mut connection = memory_connection_with_schema();
		insert_post(
			&mut connection,
			1,
			"alice",
			"root",
			"everyone",
			"live",
			None,
		)
		.expect("insert root post");
		insert_post(
			&mut connection,
			2,
			"alice",
			"child",
			"followers_only",
			"deleted",
			Some(1),
		)
		.expect("insert child post");

		connection
			.batch_execute(POSTS_DOWN)
			.expect("apply posts down migration");
		assert!(
			posts_table_sql(&mut connection).is_none(),
			"down migration must drop the posts table"
		);

		connection
			.batch_execute(POSTS_UP)
			.expect("reapply posts up migration");
		assert!(
			posts_table_sql(&mut connection).is_some(),
			"up migration must recreate the posts table"
		);
		insert_post(
			&mut connection,
			3,
			"alice",
			"again",
			"everyone",
			"live",
			None,
		)
		.expect("insert post after reapplying up migration");
	}

	#[test]
	fn database_open_applies_posts_migration_once_across_reopen() {
		let temp = TempDir::new("posts-runner");
		let database_path = temp.path.join("database.sqlite3");

		{
			let _database = Database::open(&database_path).expect("open database");
		}
		{
			let mut connection = SqliteConnection::establish(&database_path.to_string_lossy())
				.expect("open raw connection");
			assert!(
				posts_table_sql(&mut connection).is_some(),
				"opening the database must apply the posts migration"
			);
			let ids = migration_ids(&mut connection);
			assert_eq!(
				ids.iter()
					.filter(|id| id.as_str() == POSTS_MIGRATION_ID)
					.count(),
				1
			);
		}

		{
			let _database = Database::open(&database_path).expect("reopen database");
		}
		{
			let mut connection = SqliteConnection::establish(&database_path.to_string_lossy())
				.expect("open raw connection after reopen");
			assert!(posts_table_sql(&mut connection).is_some());
			let ids = migration_ids(&mut connection);
			assert_eq!(
				ids.iter()
					.filter(|id| id.as_str() == POSTS_MIGRATION_ID)
					.count(),
				1
			);
		}
	}

	// The used_post_ids migration is storage-level, matching the posts
	// migration tests above. Its single-column primary key mirrors the spec's
	// set-like `used-post-ids : PostId → Set` predicate in spec/Twitter.agda by
	// preventing duplicate stored post identifiers.
	#[test]
	fn used_post_ids_up_creates_strict_table_with_expected_columns_and_no_foreign_keys() {
		let mut connection = memory_connection_with_schema();
		let sql = used_post_ids_table_sql(&mut connection).expect("used_post_ids table must exist");
		let upper = sql.to_uppercase();
		assert!(
			upper.contains("STRICT"),
			"used_post_ids must be STRICT: {sql}"
		);

		let columns = used_post_ids_table_columns(&mut connection);
		assert_eq!(columns.len(), 1);
		let column = &columns[0];
		assert_eq!(column.name, "post_id");
		assert!(
			column.column_type.eq_ignore_ascii_case("INTEGER"),
			"post_id has type {}",
			column.column_type
		);
		assert_eq!(column.not_null, 1, "post_id notnull");
		assert_eq!(column.primary_key, 1, "post_id pk");

		assert!(
			used_post_ids_foreign_keys(&mut connection).is_empty(),
			"used_post_ids must not declare foreign keys"
		);
	}

	// Duplicate rejection mirrors the spec's set semantics for used post IDs;
	// STRICT type checking reflects the PostId domain modeled as INTEGER rows.
	#[test]
	fn used_post_ids_constraints_accept_unique_ids_and_reject_duplicates_and_invalid_types() {
		let mut connection = memory_connection_with_schema();

		insert_used_post_id(&mut connection, 1).expect("insert used post id 1");
		insert_used_post_id(&mut connection, 2).expect("insert used post id 2");
		insert_used_post_id(&mut connection, 0).expect("insert used post id 0");
		insert_used_post_id(&mut connection, -7).expect("insert negative used post id");
		assert_eq!(used_post_id_count(&mut connection), 4);

		let duplicate = insert_used_post_id(&mut connection, 1)
			.expect_err("duplicate used post id must be rejected");
		assert!(
			matches!(
				duplicate,
				diesel::result::Error::DatabaseError(
					diesel::result::DatabaseErrorKind::UniqueViolation,
					_,
				)
			),
			"duplicate used post id must be a uniqueness violation: {duplicate:?}"
		);

		for sql in [
			"INSERT INTO used_post_ids (post_id) VALUES ('not-an-integer')",
			"INSERT INTO used_post_ids (post_id) VALUES (X'00')",
			"INSERT INTO used_post_ids (post_id) VALUES (1.5)",
		] {
			assert!(
				raw_execute(&mut connection, sql).is_err(),
				"statement must be rejected by STRICT typing: {sql}"
			);
		}

		assert_eq!(used_post_id_count(&mut connection), 4);
	}

	#[test]
	fn used_post_ids_down_removes_table_and_up_can_be_reapplied() {
		let mut connection = memory_connection_with_schema();
		insert_used_post_id(&mut connection, 1).expect("insert used post id before down");

		connection
			.batch_execute(USED_POST_IDS_DOWN)
			.expect("apply used_post_ids down migration");
		assert!(
			used_post_ids_table_sql(&mut connection).is_none(),
			"down migration must drop the used_post_ids table"
		);

		connection
			.batch_execute(USED_POST_IDS_UP)
			.expect("reapply used_post_ids up migration");
		assert!(
			used_post_ids_table_sql(&mut connection).is_some(),
			"up migration must recreate the used_post_ids table"
		);
		insert_used_post_id(&mut connection, 1).expect("insert used post id after reapply");
		assert!(
			insert_used_post_id(&mut connection, 1).is_err(),
			"duplicate rejection must still work after reapply"
		);
		assert_eq!(used_post_id_count(&mut connection), 1);
	}

	#[test]
	fn database_open_applies_used_post_ids_migration_to_existing_database_once() {
		let temp = TempDir::new("used-post-ids-runner");
		let database_path = temp.path.join("database.sqlite3");

		{
			let mut connection =
				open_connection(&database_path).expect("open existing raw connection");
			connection
				.batch_execute(super::MIGRATIONS_TABLE)
				.expect("create schema_migrations");
			for (id, sql) in [
				("20261226000000_create_accounts", MIGRATION_ACCOUNTS_UP),
				(
					"20261226000001_strict_accounts",
					MIGRATION_STRICT_ACCOUNTS_UP,
				),
				("20261226000002_post_order", MIGRATION_POST_ORDER_UP),
				("20261226000003_create_posts", MIGRATION_CREATE_POSTS_UP),
			] {
				connection
					.batch_execute(sql)
					.expect("apply pre-existing migration");
				diesel::sql_query("INSERT INTO schema_migrations (id) VALUES (?)")
					.bind::<Text, _>(id)
					.execute(&mut connection)
					.expect("record pre-existing migration");
			}
			insert_account(&mut connection, "alice").expect("seed existing account");
			insert_post(
				&mut connection,
				1,
				"alice",
				"kept",
				"everyone",
				"live",
				None,
			)
			.expect("seed existing post");

			apply_migrations(&mut connection).expect("apply migrations to existing database");
			assert!(
				used_post_ids_table_sql(&mut connection).is_some(),
				"runner must create used_post_ids"
			);
			let stored = load_post(&mut connection, 1)
				.expect("load existing post")
				.expect("existing post must remain intact");
			assert_eq!(stored.author, "alice");
			assert_eq!(stored.text, "kept");
			assert_eq!(stored.visibility, "everyone");
			assert_eq!(stored.status, "live");
			assert_eq!(stored.parent_id, None);
			assert_eq!(
				migration_ids(&mut connection)
					.iter()
					.filter(|id| id.as_str() == USED_POST_IDS_MIGRATION_ID)
					.count(),
				1
			);
			insert_used_post_id(&mut connection, 42).expect("insert used post id");
		}

		{
			let _database = Database::open(&database_path).expect("reopen existing database");
		}
		{
			let mut connection = SqliteConnection::establish(&database_path.to_string_lossy())
				.expect("open raw connection after reopen");
			assert_eq!(load_used_post_ids(&mut connection), vec![42]);
			let stored = load_post(&mut connection, 1)
				.expect("load existing post after reopen")
				.expect("existing post must survive reopen");
			assert_eq!(stored.text, "kept");
			assert_eq!(
				migration_ids(&mut connection)
					.iter()
					.filter(|id| id.as_str() == USED_POST_IDS_MIGRATION_ID)
					.count(),
				1
			);
		}
	}

	// Mirrors ImplProofs.used-post-id-insert-preserves-spec-membership: the
	// used_post_ids primary key stores each spec PostId at most once, so a
	// distinct second identifier inserts and a repeated identifier is rejected.
	#[quickcheck]
	fn prop_used_post_ids_inserts_distinct_ids_once(first: i64, second: i64) -> bool {
		let mut connection = match open_memory_connection() {
			Some(connection) => connection,
			None => return false,
		};
		if insert_used_post_id(&mut connection, first).is_err() {
			return false;
		}
		let second_result = insert_used_post_id(&mut connection, second);
		let stored = load_used_post_ids(&mut connection);
		if first == second {
			second_result.is_err() && stored == vec![first]
		} else {
			let mut expected = vec![first, second];
			expected.sort_unstable();
			second_result.is_ok() && stored == expected
		}
	}

	// Mirrors the duplicate branch of
	// ImplProofs.used-post-id-insert-preserves-spec-membership: reinserting an
	// already-used spec PostId is rejected and leaves the stored set unchanged.
	#[quickcheck]
	fn prop_used_post_ids_rejects_duplicate_identifier(id: i64) -> bool {
		let mut connection = match open_memory_connection() {
			Some(connection) => connection,
			None => return false,
		};
		if insert_used_post_id(&mut connection, id).is_err() {
			return false;
		}
		insert_used_post_id(&mut connection, id).is_err()
			&& load_used_post_ids(&mut connection) == vec![id]
	}

	#[derive(Debug, Clone)]
	struct GeneratedVisibilityCase {
		raw: String,
		left: Visibility,
		right: Visibility,
	}

	impl Arbitrary for GeneratedVisibilityCase {
		fn arbitrary(g: &mut Gen) -> Self {
			Self {
				raw: String::arbitrary(g),
				left: generated_visibility(g),
				right: generated_visibility(g),
			}
		}

		fn shrink(&self) -> Box<dyn Iterator<Item = Self>> {
			empty_shrinker()
		}
	}

	// Mirrors ImplProofs.visibility-encoding-preserves-reflects-and-classifies:
	// the stored posts.visibility CHECK accepts exactly the two spec Visibility
	// spellings and rejects every other string.
	#[quickcheck]
	fn prop_posts_visibility_accepts_exactly_spec_visibility_spellings(
		case: GeneratedVisibilityCase,
	) -> bool {
		let left_encoded = visibility_to_str(case.left);
		let right_encoded = visibility_to_str(case.right);
		let expected_decoded = visibility_from_str(&case.raw);
		let encoding_ok = visibility_from_str(left_encoded) == Some(case.left)
			&& visibility_from_str(&case.raw) == expected_decoded
			&& ((left_encoded == right_encoded) == (case.left == case.right));

		let mut connection = match open_memory_connection() {
			Some(connection) => connection,
			None => return false,
		};
		if insert_account(&mut connection, "alice").is_err() {
			return false;
		}
		let accepted =
			insert_post(&mut connection, 1, "alice", "text", &case.raw, "live", None).is_ok();
		let left_accepted = insert_post(
			&mut connection,
			2,
			"alice",
			"text",
			left_encoded,
			"live",
			None,
		)
		.is_ok();
		let right_accepted = insert_post(
			&mut connection,
			3,
			"alice",
			"text",
			right_encoded,
			"live",
			None,
		)
		.is_ok();
		encoding_ok && accepted == expected_decoded.is_some() && left_accepted && right_accepted
	}

	#[derive(Debug, Clone)]
	struct GeneratedStatusCase {
		raw: String,
		left: PostStatus,
		right: PostStatus,
	}

	impl Arbitrary for GeneratedStatusCase {
		fn arbitrary(g: &mut Gen) -> Self {
			Self {
				raw: String::arbitrary(g),
				left: generated_post_status(g),
				right: generated_post_status(g),
			}
		}

		fn shrink(&self) -> Box<dyn Iterator<Item = Self>> {
			empty_shrinker()
		}
	}

	// Mirrors ImplProofs.post-status-encoding-preserves-reflects-and-classifies:
	// the stored posts.status CHECK accepts exactly the two spec PostStatus
	// spellings and rejects every other string.
	#[quickcheck]
	fn prop_posts_status_accepts_exactly_spec_post_status_spellings(
		case: GeneratedStatusCase,
	) -> bool {
		let left_encoded = post_status_to_str(case.left);
		let right_encoded = post_status_to_str(case.right);
		let expected_decoded = post_status_from_str(&case.raw);
		let encoding_ok = post_status_from_str(left_encoded) == Some(case.left)
			&& post_status_from_str(&case.raw) == expected_decoded
			&& ((left_encoded == right_encoded) == (case.left == case.right));

		let mut connection = match open_memory_connection() {
			Some(connection) => connection,
			None => return false,
		};
		if insert_account(&mut connection, "alice").is_err() {
			return false;
		}
		let accepted = insert_post(
			&mut connection,
			1,
			"alice",
			"text",
			"everyone",
			&case.raw,
			None,
		)
		.is_ok();
		let left_accepted = insert_post(
			&mut connection,
			2,
			"alice",
			"text",
			"everyone",
			left_encoded,
			None,
		)
		.is_ok();
		let right_accepted = insert_post(
			&mut connection,
			3,
			"alice",
			"text",
			"everyone",
			right_encoded,
			None,
		)
		.is_ok();
		encoding_ok && accepted == expected_decoded.is_some() && left_accepted && right_accepted
	}

	#[derive(Debug, Clone)]
	struct GeneratedPostCase {
		author: String,
		text: String,
		visibility: Visibility,
		status: PostStatus,
		has_parent: bool,
	}

	impl Arbitrary for GeneratedPostCase {
		fn arbitrary(g: &mut Gen) -> Self {
			Self {
				author: String::arbitrary(g),
				text: String::arbitrary(g),
				visibility: generated_visibility(g),
				status: generated_post_status(g),
				has_parent: bool::arbitrary(g),
			}
		}

		fn shrink(&self) -> Box<dyn Iterator<Item = Self>> {
			empty_shrinker()
		}
	}

	// Mirrors ImplProofs.post-row-roundtrip-matches-spec: storing a spec Post
	// row's exact author, text, visibility, status, and optional parent and
	// reading it back yields the same Post fields.
	#[quickcheck]
	fn prop_posts_roundtrip_preserves_spec_post_fields(case: GeneratedPostCase) -> bool {
		let mut connection = match open_memory_connection() {
			Some(connection) => connection,
			None => return false,
		};
		if insert_account(&mut connection, &case.author).is_err() {
			return false;
		}
		let parent_id = if case.has_parent {
			if insert_post(
				&mut connection,
				1,
				&case.author,
				"parent",
				"everyone",
				"live",
				None,
			)
			.is_err()
			{
				return false;
			}
			Some(1)
		} else {
			None
		};
		let id = 2;
		if insert_post(
			&mut connection,
			id,
			&case.author,
			&case.text,
			visibility_to_str(case.visibility),
			post_status_to_str(case.status),
			parent_id,
		)
		.is_err()
		{
			return false;
		}
		let stored = match load_post(&mut connection, id) {
			Ok(Some(row)) => row,
			_ => return false,
		};
		let Some(visibility) = visibility_from_str(&stored.visibility) else {
			return false;
		};
		let Some(status) = post_status_from_str(&stored.status) else {
			return false;
		};
		let actual = Post {
			author: stored.author,
			text: stored.text,
			visibility,
			status,
			likes: Vec::new(),
			replies: Vec::new(),
			parent: stored.parent_id.map(|parent| PostId::new(parent as u64)),
		};
		let expected = Post {
			author: case.author,
			text: case.text,
			visibility: case.visibility,
			status: case.status,
			likes: Vec::new(),
			replies: Vec::new(),
			parent: parent_id.map(|parent| PostId::new(parent as u64)),
		};
		actual == expected
	}

	// The replies migration is storage-level, like the posts and used_post_ids
	// migrations above. Its columns and constraints mirror the spec's
	// `Post.replies` and `Post.parent` fields plus `World.only-valid-replies`
	// and `World.no-duplicate-replies` from spec/Twitter.agda:47-107.
	#[test]
	fn replies_up_creates_strict_table_with_expected_columns_foreign_keys_unique_and_check() {
		let mut connection = migrated_memory_connection();
		let sql = replies_table_sql(&mut connection).expect("replies table must exist");
		let upper = sql.to_uppercase();
		assert!(upper.contains("STRICT"), "replies must be STRICT: {sql}");

		let columns = replies_table_columns(&mut connection);
		assert_eq!(columns.len(), 2);
		let expected = [
			("parent_id", "INTEGER", 1, 1),
			("child_id", "INTEGER", 1, 2),
		];
		for (column, (name, column_type, not_null, primary_key)) in columns.iter().zip(expected) {
			assert_eq!(column.name, name);
			assert_eq!(column.column_type, column_type);
			assert_eq!(column.not_null, not_null, "{name} must be NOT NULL");
			assert_eq!(
				column.primary_key, primary_key,
				"{name} primary-key position"
			);
		}

		let mut foreign_keys: Vec<(String, String, String)> = replies_foreign_keys(&mut connection)
			.into_iter()
			.map(|row| (row.target_table, row.source_column, row.target_column))
			.collect();
		foreign_keys.sort();
		assert_eq!(
			foreign_keys,
			vec![
				("posts".to_owned(), "child_id".to_owned(), "id".to_owned()),
				("posts".to_owned(), "parent_id".to_owned(), "id".to_owned()),
			]
		);

		let compact: String = upper.chars().filter(|c| !c.is_whitespace()).collect();
		assert!(
			compact.contains("UNIQUE"),
			"replies.child_id must be UNIQUE: {sql}"
		);
		assert!(
			compact.contains("CHECK(PARENT_ID<>CHILD_ID)"),
			"replies must forbid self-replies with CHECK (parent_id <> child_id): {sql}"
		);
	}

	#[test]
	fn replies_constraints_accept_valid_rows_and_reject_invalid_rows() {
		let mut connection = migrated_memory_connection();
		insert_account(&mut connection, "alice").expect("insert alice account");
		for (id, text, parent_id) in [
			(1, "root", None),
			(2, "reply", Some(1)),
			(3, "other", None),
			(4, "other-reply", Some(3)),
		] {
			insert_post(
				&mut connection,
				id,
				"alice",
				text,
				"everyone",
				"live",
				parent_id,
			)
			.expect("insert post");
		}

		insert_reply(&mut connection, 1, 2).expect("valid reply accepted");
		insert_reply(&mut connection, 3, 4).expect("valid second reply accepted");
		assert!(
			insert_reply(&mut connection, 1, 2).is_err(),
			"duplicate reply pair must be rejected"
		);
		assert!(
			insert_reply(&mut connection, 3, 2).is_err(),
			"a child already named by another parent must be rejected"
		);
		assert!(
			insert_reply(&mut connection, 1, 1).is_err(),
			"self reply must be rejected by CHECK (parent_id <> child_id)"
		);
		assert!(
			insert_reply(&mut connection, 1, 99).is_err(),
			"reply with missing child post must be rejected"
		);
		assert!(
			insert_reply(&mut connection, 99, 2).is_err(),
			"reply with missing parent post must be rejected"
		);
		assert_eq!(
			load_replies(&mut connection).expect("load replies"),
			vec![(1, 2), (3, 4)]
		);
	}

	#[derive(Debug, Clone)]
	struct GeneratedReplySet {
		parent: i64,
		children: Vec<i64>,
	}

	impl Arbitrary for GeneratedReplySet {
		fn arbitrary(g: &mut Gen) -> Self {
			let pool = [1i64, 2, 3, 4, 5];
			let parent = *g.choose(&pool).expect("reply parent pool");
			let children = pool
				.iter()
				.copied()
				.filter(|&child| child != parent && bool::arbitrary(g))
				.collect();
			Self { parent, children }
		}

		fn shrink(&self) -> Box<dyn Iterator<Item = Self>> {
			empty_shrinker()
		}
	}

	#[derive(Debug, Clone)]
	struct GeneratedReplyCase {
		parent_a: i64,
		parent_b: i64,
		child: i64,
	}

	impl Arbitrary for GeneratedReplyCase {
		fn arbitrary(g: &mut Gen) -> Self {
			let pool = [1i64, 2, 3, 4, 5];
			let parent_a = *g.choose(&pool).expect("reply parent a pool");
			let parent_b = loop {
				let candidate = *g.choose(&pool).expect("reply parent b pool");
				if candidate != parent_a {
					break candidate;
				}
			};
			let child = loop {
				let candidate = *g.choose(&pool).expect("reply child pool");
				if candidate != parent_a && candidate != parent_b {
					break candidate;
				}
			};
			Self {
				parent_a,
				parent_b,
				child,
			}
		}

		fn shrink(&self) -> Box<dyn Iterator<Item = Self>> {
			empty_shrinker()
		}
	}

	// Mirrors ImplProofs.reply-rows-satisfy-spec-reply-invariants: the replies
	// table rows reproduce the spec's reply lists such that every child exists,
	// names its row's parent, differs from that parent, and is unique.
	#[quickcheck]
	fn prop_replies_roundtrip_preserves_spec_reply_invariants(case: GeneratedReplySet) -> bool {
		let mut connection = match open_connection(":memory:") {
			Ok(connection) => connection,
			Err(_) => return false,
		};
		if apply_migrations(&mut connection).is_err() {
			return false;
		}
		if insert_account(&mut connection, "alice").is_err() {
			return false;
		}
		if insert_post(
			&mut connection,
			case.parent,
			"alice",
			"parent",
			"everyone",
			"live",
			None,
		)
		.is_err()
		{
			return false;
		}
		for &child in &case.children {
			if insert_post(
				&mut connection,
				child,
				"alice",
				"child",
				"everyone",
				"live",
				Some(case.parent),
			)
			.is_err()
			{
				return false;
			}
		}
		for &child in &case.children {
			if insert_reply(&mut connection, case.parent, child).is_err() {
				return false;
			}
		}

		let rows = match load_replies(&mut connection) {
			Ok(rows) => rows,
			Err(_) => return false,
		};
		let mut expected_children = case.children.clone();
		expected_children.sort_unstable();
		let expected: Vec<(i64, i64)> = expected_children
			.iter()
			.map(|&child| (case.parent, child))
			.collect();
		if rows != expected {
			return false;
		}

		let mut seen_children = Vec::new();
		for &(parent_id, child_id) in &rows {
			if parent_id == child_id || seen_children.contains(&child_id) {
				return false;
			}
			seen_children.push(child_id);
			match load_post(&mut connection, parent_id) {
				Ok(Some(_)) => {}
				_ => return false,
			}
			match load_post(&mut connection, child_id) {
				Ok(Some(child)) if child.parent_id == Some(parent_id) => {}
				_ => return false,
			}
		}
		true
	}

	// Mirrors ImplProofs.reply-constraints-reject-invalid-rows: self-replies,
	// duplicate reply pairs, children reused under another parent, and missing
	// parent or child posts are rejected while the stored rows stay unchanged.
	#[quickcheck]
	fn prop_replies_constraints_reject_invalid_rows(case: GeneratedReplyCase) -> bool {
		let mut connection = match open_connection(":memory:") {
			Ok(connection) => connection,
			Err(_) => return false,
		};
		if apply_migrations(&mut connection).is_err() {
			return false;
		}
		if insert_account(&mut connection, "alice").is_err() {
			return false;
		}
		for (id, parent_id) in [
			(case.parent_a, None),
			(case.parent_b, None),
			(case.child, Some(case.parent_a)),
		] {
			if insert_post(
				&mut connection,
				id,
				"alice",
				"post",
				"everyone",
				"live",
				parent_id,
			)
			.is_err()
			{
				return false;
			}
		}

		if insert_reply(&mut connection, case.parent_a, case.child).is_err() {
			return false;
		}
		if insert_reply(&mut connection, case.parent_a, case.child).is_ok() {
			return false;
		}
		if insert_reply(&mut connection, case.parent_b, case.child).is_ok() {
			return false;
		}
		if insert_reply(&mut connection, case.parent_a, case.parent_a).is_ok() {
			return false;
		}
		if insert_reply(&mut connection, case.child, case.child).is_ok() {
			return false;
		}
		if insert_reply(&mut connection, case.parent_a, 99).is_ok() {
			return false;
		}
		if insert_reply(&mut connection, 99, case.child).is_ok() {
			return false;
		}
		load_replies(&mut connection).is_ok_and(|rows| rows == vec![(case.parent_a, case.child)])
	}
}
