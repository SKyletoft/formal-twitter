//! Persistent newest-first post ordering.
//!
//! `post_order` stores one row per published post ID with a monotonic
//! publication sequence. Loading selects `post_id` ordered by
//! `publication_seq DESC`, which is the storage counterpart of the spec's
//! `World.newest-first` list.

use std::path::Path;
use std::sync::Arc;

use diesel::prelude::*;
use diesel::sqlite::SqliteConnection;

use crate::database::{Database, DatabaseError};
use crate::tweet_summary::TweetId;

/// Storage-level post ordering failures.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PostOrderError {
	/// The post ID already has a publication sequence row.
	DuplicatePostId,
	/// A stored `post_id` is not a canonical decimal `u64`.
	CorruptPostId,
	/// Any other SQLite, connection, or lock failure.
	Internal,
}

impl From<DatabaseError> for PostOrderError {
	fn from(_error: DatabaseError) -> Self {
		Self::Internal
	}
}

/// Persistent post publication ordering operations.
pub trait PostOrderStore {
	/// Inserts a new publication sequence row with a plain insert, never an
	/// upsert. Duplicates return [`PostOrderError::DuplicatePostId`] and leave
	/// the existing order unchanged.
	fn record_publication(&self, pid: TweetId) -> Result<(), PostOrderError>;

	/// Loads post IDs ordered by descending publication sequence.
	fn load_newest_first(&self) -> Result<Vec<TweetId>, PostOrderError>;
}

/// Persistent SQLite-backed post ordering store.
pub struct SqlitePostOrderStore {
	database: Arc<Database>,
}

impl SqlitePostOrderStore {
	/// Opens the persistent SQLite database at `path`, applies idempotent
	/// migrations, and returns the post ordering store.
	pub fn open(path: impl AsRef<Path>) -> Result<Self, PostOrderError> {
		let database = Database::open(path).map_err(PostOrderError::from)?;
		Ok(Self {
			database: Arc::new(database),
		})
	}

	/// Wraps an already opened shared database handle.
	pub fn from_database(database: Arc<Database>) -> Self {
		Self { database }
	}
}

impl PostOrderStore for SqlitePostOrderStore {
	fn record_publication(&self, pid: TweetId) -> Result<(), PostOrderError> {
		let mut connection = self.database.lock_connection()?;
		record_publication_in(&mut connection, pid)
	}

	fn load_newest_first(&self) -> Result<Vec<TweetId>, PostOrderError> {
		let mut connection = self.database.lock_connection()?;
		load_newest_first_from(&mut connection)
	}
}

fn is_post_id_unique_conflict(error: &diesel::result::Error) -> bool {
	matches!(
		error,
		diesel::result::Error::DatabaseError(
			diesel::result::DatabaseErrorKind::UniqueViolation,
			info,
		) if info.message().contains("post_order.post_id")
	)
}

fn parse_canonical_u64(raw: &str) -> Option<u64> {
	if raw.is_empty() || !raw.bytes().all(|byte| byte.is_ascii_digit()) {
		return None;
	}
	if raw.len() > 1 && raw.starts_with('0') {
		return None;
	}
	raw.parse::<u64>().ok()
}

/// Connection-scoped publication insert for use inside a caller's transaction.
pub fn record_publication_in(
	connection: &mut SqliteConnection,
	pid: TweetId,
) -> Result<(), PostOrderError> {
	let post_id = pid.value().to_string();
	let result = diesel::sql_query("INSERT INTO post_order (post_id) VALUES (?)")
		.bind::<diesel::sql_types::Text, _>(post_id)
		.execute(connection);
	match result {
		Ok(_) => Ok(()),
		Err(error) if is_post_id_unique_conflict(&error) => Err(PostOrderError::DuplicatePostId),
		Err(_) => Err(PostOrderError::Internal),
	}
}

#[derive(Debug, diesel::QueryableByName)]
struct PostOrderRow {
	#[diesel(sql_type = diesel::sql_types::Text)]
	post_id: String,
}

/// Connection-scoped newest-first load for use inside a caller's transaction.
pub fn load_newest_first_from(
	connection: &mut SqliteConnection,
) -> Result<Vec<TweetId>, PostOrderError> {
	let rows = diesel::sql_query("SELECT post_id FROM post_order ORDER BY publication_seq DESC")
		.load::<PostOrderRow>(connection)
		.map_err(|_| PostOrderError::Internal)?;
	let mut ids = Vec::with_capacity(rows.len());
	for row in rows {
		let value = parse_canonical_u64(&row.post_id).ok_or(PostOrderError::CorruptPostId)?;
		ids.push(TweetId::new(value));
	}
	Ok(ids)
}

#[cfg(test)]
mod tests {
	use std::collections::HashSet;
	use std::path::{Path, PathBuf};
	use std::sync::atomic::{AtomicU64, Ordering};

	use diesel::Connection;
	use diesel::connection::SimpleConnection;
	use diesel::prelude::*;
	use diesel::sql_types::Text;
	use diesel::sqlite::SqliteConnection;
	use quickcheck::{Arbitrary, Gen, empty_shrinker};
	use quickcheck_macros::quickcheck;

	use super::{
		PostOrderError, PostOrderStore, SqlitePostOrderStore, load_newest_first_from,
		record_publication_in,
	};
	use crate::accounts::{Account, AccountStore, SqliteAccountStore};
	use crate::tweet_summary::TweetId;
	use crate::visibility::Visibility;

	struct TempDir {
		path: PathBuf,
	}

	impl TempDir {
		fn new(label: &str) -> Self {
			static NEXT: AtomicU64 = AtomicU64::new(0);
			let id = NEXT.fetch_add(1, Ordering::Relaxed);
			let path = std::env::temp_dir().join(format!(
				"formal-twitter-post-order-{label}-{}-{id}",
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

	fn open_raw_connection(path: &Path) -> SqliteConnection {
		SqliteConnection::establish(&path.to_string_lossy()).expect("open raw sqlite connection")
	}

	fn open_store(path: &Path) -> SqlitePostOrderStore {
		SqlitePostOrderStore::open(path).expect("open persistent post-order database")
	}

	#[derive(Debug, diesel::QueryableByName)]
	struct MigrationIdRow {
		#[diesel(sql_type = Text)]
		id: String,
	}

	fn migration_ids(path: &Path) -> Vec<String> {
		let mut connection = open_raw_connection(path);
		let mut rows = diesel::sql_query("SELECT id FROM schema_migrations ORDER BY id")
			.load::<MigrationIdRow>(&mut connection)
			.expect("read schema migrations");
		rows.sort_by(|left, right| left.id.cmp(&right.id));
		rows.into_iter().map(|row| row.id).collect()
	}

	const SCHEMA_MIGRATIONS_TABLE: &str = "CREATE TABLE IF NOT EXISTS schema_migrations (
    id TEXT NOT NULL COLLATE BINARY PRIMARY KEY
) STRICT;";

	fn create_account_only_database(path: &Path, username: &str, password: &str, visibility: &str) {
		let mut connection = open_raw_connection(path);
		connection
			.batch_execute(SCHEMA_MIGRATIONS_TABLE)
			.expect("create schema_migrations table");
		connection
			.batch_execute(include_str!(
				"../migrations/20261226000000_create_accounts/up.sql"
			))
			.expect("apply account migration");
		connection
			.batch_execute(include_str!(
				"../migrations/20261226000001_strict_accounts/up.sql"
			))
			.expect("apply strict account migration");
		for id in [
			"20261226000000_create_accounts",
			"20261226000001_strict_accounts",
		] {
			diesel::sql_query("INSERT INTO schema_migrations (id) VALUES (?)")
				.bind::<Text, _>(id)
				.execute(&mut connection)
				.expect("record applied account migration");
		}
		diesel::sql_query(
			"INSERT INTO accounts (username, password, default_visibility) VALUES (?, ?, ?)",
		)
		.bind::<Text, _>(username)
		.bind::<Text, _>(password)
		.bind::<Text, _>(visibility)
		.execute(&mut connection)
		.expect("insert existing account row");
	}

	#[derive(Debug, diesel::QueryableByName)]
	struct AccountRow {
		#[diesel(sql_type = Text)]
		password: String,
		#[diesel(sql_type = Text)]
		default_visibility: String,
	}

	#[derive(Debug, diesel::QueryableByName)]
	struct QueryPlanRow {
		#[diesel(sql_type = Text)]
		detail: String,
	}

	// Mirrors ImplProofs.record-reload-returns-reverse-publication-order:
	// publication sequence, not TweetId magnitude, determines newest-first.
	#[test]
	fn sqlite_store_reopen_returns_descending_publication_order() {
		let temp = TempDir::new("reopen");
		let database_path = temp.path.join("posts.sqlite3");
		let publication = [TweetId::new(30), TweetId::new(10), TweetId::new(20)];
		let expected = vec![TweetId::new(20), TweetId::new(10), TweetId::new(30)];

		{
			let store = open_store(&database_path);
			for id in publication {
				assert_eq!(store.record_publication(id), Ok(()));
			}
			assert_eq!(store.load_newest_first(), Ok(expected.clone()));
		}

		let reopened = open_store(&database_path);
		assert_eq!(reopened.load_newest_first(), Ok(expected));
	}

	// Mirrors ImplProofs.record-reload-returns-reverse-publication-order for
	// IDs outside SQLite's signed INTEGER range: ordering is by publication
	// sequence only, never by numeric value.
	#[test]
	fn boundary_ids_order_independently_of_numeric_value_and_signed_range() {
		let temp = TempDir::new("boundaries");
		let database_path = temp.path.join("posts.sqlite3");
		let publication = [
			TweetId::new(i64::MAX as u64 + 1),
			TweetId::new(0),
			TweetId::new(u64::MAX),
			TweetId::new(i64::MAX as u64),
		];
		let expected = vec![
			TweetId::new(i64::MAX as u64),
			TweetId::new(u64::MAX),
			TweetId::new(0),
			TweetId::new(i64::MAX as u64 + 1),
		];

		{
			let store = open_store(&database_path);
			for id in publication {
				assert_eq!(store.record_publication(id), Ok(()));
			}
		}

		let reopened = open_store(&database_path);
		assert_eq!(reopened.load_newest_first(), Ok(expected));
	}

	// Mirrors ImplProofs.record-reload-returns-reverse-publication-order across
	// repeated restarts; re-running initialization preserves rows and applied
	// migration records.
	#[test]
	fn repeated_reopen_keeps_order_and_migrations_idempotent() {
		let temp = TempDir::new("repeated");
		let database_path = temp.path.join("posts.sqlite3");
		let expected = vec![TweetId::new(3), TweetId::new(2), TweetId::new(1)];

		{
			let store = open_store(&database_path);
			for id in [1, 2, 3] {
				assert_eq!(store.record_publication(TweetId::new(id)), Ok(()));
			}
		}

		let store = open_store(&database_path);
		assert_eq!(store.load_newest_first(), Ok(expected.clone()));
		let applied = migration_ids(&database_path);
		drop(store);

		for _ in 0..3 {
			let store = open_store(&database_path);
			assert_eq!(store.load_newest_first(), Ok(expected.clone()));
			drop(store);
			assert_eq!(migration_ids(&database_path), applied);
		}
	}

	// Mirrors ImplProofs.record-reload-returns-reverse-publication-order for
	// existing account rows: opening an account-only database upgrades in
	// place without losing accounts.
	#[test]
	fn account_only_database_upgrades_preserving_accounts() {
		let temp = TempDir::new("account-upgrade");
		let database_path = temp.path.join("posts.sqlite3");
		create_account_only_database(&database_path, "alice", "secret", "followers_only");

		{
			let store = open_store(&database_path);
			assert_eq!(store.load_newest_first(), Ok(Vec::new()));
			assert_eq!(store.record_publication(TweetId::new(7)), Ok(()));
		}

		{
			let mut connection = open_raw_connection(&database_path);
			let rows = diesel::sql_query(
				"SELECT password, default_visibility FROM accounts WHERE username = ?",
			)
			.bind::<Text, _>("alice")
			.load::<AccountRow>(&mut connection)
			.expect("read preserved account row");
			assert_eq!(rows.len(), 1);
			assert_eq!(rows[0].password, "secret");
			assert_eq!(rows[0].default_visibility, "followers_only");
		}

		let account_store = SqliteAccountStore::open(&database_path).expect("reopen account store");
		assert_eq!(
			account_store.account_at("alice"),
			Ok(Some(Account {
				password: "secret".to_owned(),
				default_visibility: Visibility::FollowersOnly,
			}))
		);
		let reopened = open_store(&database_path);
		assert_eq!(reopened.load_newest_first(), Ok(vec![TweetId::new(7)]));
	}

	// Mirrors ImplProofs.record-reload-returns-reverse-publication-order:
	// duplicates are rejected without changing existing ordering.
	#[test]
	fn duplicate_publication_is_rejected_without_reordering() {
		let temp = TempDir::new("duplicate");
		let database_path = temp.path.join("posts.sqlite3");
		let expected = vec![TweetId::new(4), TweetId::new(1), TweetId::new(5)];

		let store = open_store(&database_path);
		for id in [5, 1, 4] {
			assert_eq!(store.record_publication(TweetId::new(id)), Ok(()));
		}
		assert_eq!(
			store.record_publication(TweetId::new(1)),
			Err(PostOrderError::DuplicatePostId)
		);
		assert_eq!(store.load_newest_first(), Ok(expected.clone()));
		drop(store);

		let reopened = open_store(&database_path);
		assert_eq!(reopened.load_newest_first(), Ok(expected));
		assert_eq!(
			reopened.record_publication(TweetId::new(1)),
			Err(PostOrderError::DuplicatePostId)
		);
	}

	// Mirrors ImplProofs.record-reload-returns-reverse-publication-order:
	// an empty table loads an empty list, while a malformed stored ID is
	// surfaced as a decoding error rather than an empty timeline.
	#[test]
	fn empty_database_loads_empty_and_malformed_stored_ids_error() {
		let temp = TempDir::new("empty");
		let database_path = temp.path.join("posts.sqlite3");
		let store = open_store(&database_path);
		assert_eq!(store.load_newest_first(), Ok(Vec::new()));
		drop(store);

		let malformed_ids = [
			"",
			"abc",
			"-1",
			"+1",
			"01",
			" 1",
			"1 ",
			"18446744073709551616",
		];
		for (index, raw) in malformed_ids.iter().enumerate() {
			let temp = TempDir::new(&format!("malformed-{index}"));
			let database_path = temp.path.join("posts.sqlite3");
			let store = open_store(&database_path);
			{
				let mut connection = open_raw_connection(&database_path);
				diesel::sql_query("INSERT INTO post_order (post_id) VALUES (?)")
					.bind::<Text, _>(*raw)
					.execute(&mut connection)
					.expect("insert malformed stored post id");
			}
			assert_eq!(
				store.load_newest_first(),
				Err(PostOrderError::CorruptPostId),
				"malformed stored post id {raw:?}"
			);
		}
	}

	// Mirrors ImplProofs.record-reload-returns-reverse-publication-order:
	// descending publication sequence is served by a reverse scan of the
	// ordering key rather than a temporary sort.
	#[test]
	fn query_plan_uses_reverse_publication_scan_without_temp_sort() {
		let temp = TempDir::new("plan");
		let database_path = temp.path.join("posts.sqlite3");
		let _store = open_store(&database_path);
		let mut connection = open_raw_connection(&database_path);
		let rows = diesel::sql_query(
			"EXPLAIN QUERY PLAN SELECT post_id FROM post_order ORDER BY publication_seq DESC",
		)
		.load::<QueryPlanRow>(&mut connection)
		.expect("read query plan");
		let plan = rows
			.into_iter()
			.map(|row| row.detail)
			.collect::<Vec<_>>()
			.join("\n");
		let upper = plan.to_uppercase();
		assert!(upper.contains("SCAN POST_ORDER"), "plan: {plan}");
		assert!(!upper.contains("TEMP B-TREE"), "plan: {plan}");
		assert!(!upper.contains("ORDER BY"), "plan: {plan}");
	}

	// Mirrors ImplProofs.record-reload-returns-reverse-publication-order:
	// a failed transaction rolls back the ordering insert, leaving no row.
	#[test]
	fn failed_transaction_leaves_no_ordering_row() {
		let temp = TempDir::new("rollback");
		let database_path = temp.path.join("posts.sqlite3");
		let store = open_store(&database_path);
		let mut connection = open_raw_connection(&database_path);
		let result = connection.transaction::<(), diesel::result::Error, _>(|connection| {
			record_publication_in(connection, TweetId::new(7))
				.map_err(|_| diesel::result::Error::RollbackTransaction)?;
			record_publication_in(connection, TweetId::new(7))
				.map_err(|_| diesel::result::Error::RollbackTransaction)?;
			Ok(())
		});
		assert!(result.is_err());
		assert_eq!(load_newest_first_from(&mut connection), Ok(Vec::new()));
		assert_eq!(store.load_newest_first(), Ok(Vec::new()));
	}

	fn generated_tweet_id(g: &mut Gen) -> TweetId {
		const BOUNDARIES: [u64; 6] = [
			0,
			1,
			i64::MAX as u64,
			i64::MAX as u64 + 1,
			u64::MAX - 1,
			u64::MAX,
		];
		if bool::arbitrary(g) {
			TweetId::new(*g.choose(&BOUNDARIES).expect("boundary table is non-empty"))
		} else {
			TweetId::new(u64::arbitrary(g))
		}
	}

	#[derive(Debug, Clone)]
	struct DistinctIds(Vec<TweetId>);

	impl Arbitrary for DistinctIds {
		fn arbitrary(g: &mut Gen) -> Self {
			const LENGTHS: [usize; 7] = [0, 1, 2, 3, 4, 5, 8];
			let length = *g.choose(&LENGTHS).expect("length table is non-empty");
			let mut seen = HashSet::new();
			let mut ids = Vec::with_capacity(length);
			while ids.len() < length {
				let mut id = generated_tweet_id(g);
				while seen.contains(&id.value()) {
					id = TweetId::new(id.value().wrapping_add(1));
				}
				seen.insert(id.value());
				ids.push(id);
			}
			Self(ids)
		}

		fn shrink(&self) -> Box<dyn Iterator<Item = Self>> {
			empty_shrinker()
		}
	}

	#[derive(Debug, Clone)]
	struct PrependCase {
		existing_newest_first: Vec<TweetId>,
		fresh: TweetId,
	}

	impl Arbitrary for PrependCase {
		fn arbitrary(g: &mut Gen) -> Self {
			let DistinctIds(existing_newest_first) = DistinctIds::arbitrary(g);
			let mut fresh = generated_tweet_id(g);
			while existing_newest_first.contains(&fresh) {
				fresh = TweetId::new(fresh.value().wrapping_add(1));
			}
			Self {
				existing_newest_first,
				fresh,
			}
		}

		fn shrink(&self) -> Box<dyn Iterator<Item = Self>> {
			empty_shrinker()
		}
	}

	// Mirrors ImplProofs.record-reload-returns-reverse-publication-order.
	// For any list of distinct post IDs, recording them in publication order
	// and reloading after reopen returns the reverse publication list.
	#[quickcheck]
	fn prop_record_reload_returns_reverse_publication_order(ids: DistinctIds) -> bool {
		let temp = TempDir::new("prop-roundtrip");
		let database_path = temp.path.join("posts.sqlite3");
		{
			let store = match SqlitePostOrderStore::open(&database_path) {
				Ok(store) => store,
				Err(_) => return false,
			};
			for id in &ids.0 {
				if store.record_publication(*id) != Ok(()) {
					return false;
				}
			}
		}
		let store = match SqlitePostOrderStore::open(&database_path) {
			Ok(store) => store,
			Err(_) => return false,
		};
		let expected: Vec<TweetId> = ids.0.iter().rev().copied().collect();
		store.load_newest_first() == Ok(expected)
	}

	// Mirrors ImplProofs.record-fresh-prepends-newest-first. For any existing
	// newest-first list and a fresh ID, recording the ID yields
	// `[fresh] ++ old`, preserving all existing IDs and their relative order.
	#[quickcheck]
	fn prop_record_fresh_prepends_and_preserves_newest_first(case: PrependCase) -> bool {
		let temp = TempDir::new("prop-prepend");
		let database_path = temp.path.join("posts.sqlite3");
		{
			let store = match SqlitePostOrderStore::open(&database_path) {
				Ok(store) => store,
				Err(_) => return false,
			};
			for id in case.existing_newest_first.iter().rev() {
				if store.record_publication(*id) != Ok(()) {
					return false;
				}
			}
			if store.load_newest_first() != Ok(case.existing_newest_first.clone()) {
				return false;
			}
			if store.record_publication(case.fresh) != Ok(()) {
				return false;
			}
		}
		let store = match SqlitePostOrderStore::open(&database_path) {
			Ok(store) => store,
			Err(_) => return false,
		};
		let mut expected = Vec::with_capacity(case.existing_newest_first.len() + 1);
		expected.push(case.fresh);
		expected.extend(case.existing_newest_first);
		store.load_newest_first() == Ok(expected)
	}
}
