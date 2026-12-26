//! Connection management and embedded migrations.
//!
//! The production database is persistent: [`establish`] opens (creating it if
//! necessary) a SQLite file, enables foreign-key enforcement
//! (`PRAGMA foreign_keys = ON`, a per-connection setting), and applies any
//! pending migrations — embedded in the binary via [`MIGRATIONS`], so the
//! program is reentrant and can start from an existing database without a
//! diesel CLI.
//!
//! See [`crate::schema`] for the entity/table mapping and the
//! spec-invariant → DB mechanism table.

use std::fmt::Display;
use std::path::Path;

use diesel::connection::SimpleConnection;
use diesel::prelude::*;
use diesel::result::DatabaseErrorKind;
use diesel::result::Error as DbError;
use diesel::sqlite::SqliteConnection;
use diesel_migrations::MigrationHarness;

/// Migrations embedded in the binary (read from `backend/migrations` at
/// compile time), so the program self-migrates and needs no diesel CLI.
/// Diesel tracks applied versions in `__diesel_schema_migrations`, so running
/// them on an already-migrated database is a no-op.
pub const MIGRATIONS: diesel_migrations::EmbeddedMigrations =
	diesel_migrations::embed_migrations!("./migrations");

/// Wraps a non-diesel error (connection failure, failed migration) as a
/// diesel error, preserving its message.
fn boxed<E: Display>(e: E) -> DbError {
	DbError::DatabaseError(
		DatabaseErrorKind::UnableToSendCommand,
		Box::new(e.to_string()),
	)
}

/// Opens the SQLite database at `path` (creating it if necessary), turns on
/// foreign-key enforcement and WAL journaling, and runs any pending
/// migrations.
///
/// Reentrant: calling this repeatedly on an existing database succeeds and
/// does not lose data. The migrations are embedded in the binary, so no
/// external CLI state is needed and the program can start from an existing
/// database.
pub fn establish(path: &Path) -> QueryResult<SqliteConnection> {
	let mut conn = SqliteConnection::establish(&path.to_string_lossy()).map_err(boxed)?;
	// Foreign-key enforcement is off by default in SQLite and the pragma is
	// per-connection, so it must be set on every connection.
	conn.batch_execute("PRAGMA foreign_keys = ON")?;
	conn.batch_execute("PRAGMA journal_mode = WAL")?;
	conn.run_pending_migrations(MIGRATIONS).map_err(boxed)?;
	Ok(conn)
}

// Persist-before-serving is structural here rather than a separate call: every
// write in this crate (e.g. `crate::posts::publish`) runs as a single
// autocommitted statement on the persistent connection `establish` opened, so
// the row is committed — and therefore visible to a process that bootstraps the
// same file again — before the request reporting it is served. There is no
// in-memory cache in front of the database.
//
// The property this gives is checked by `bootstrap_persists_published_post`
// (`tests/properties.rs`),
// `posts::tests::published_post_survives_reentrant_startup` and
// `web::tests::published_post_is_served_after_reentrant_bootstrap`; its proof
// is `ImplProofs.published-post-survives-restart`, whose two hypotheses (a
// reentrant startup is the identity on the stored `World`) hold because the
// embedded migrations are idempotent and run no statement on an already
// migrated database.

#[cfg(test)]
mod tests {
	use std::path::Path;

	use diesel::connection::SimpleConnection;
	use diesel::migration::{Migration, MigrationVersion};
	use diesel::prelude::*;
	use diesel::sqlite::SqliteConnection;
	use diesel_migrations::MigrationHarness;

	use super::{MIGRATIONS, establish};
	use crate::schema::{accounts, follows, likes, posts, sessions};

	fn mem() -> SqliteConnection {
		establish(Path::new(":memory:")).expect("establish in-memory database")
	}

	fn temp_db(name: &str) -> std::path::PathBuf {
		let dir = std::env::temp_dir().join(format!("formal-twitter-{name}"));
		std::fs::create_dir_all(&dir).expect("create temp dir");
		dir.join("test.db")
	}

	/// Diesel records only the numeric version prefix in
	/// `__diesel_schema_migrations`: `00000000000000_initial` →
	/// `00000000000000`, and the posts migration `00000000000001_posts` →
	/// `00000000000001`.
	const INITIAL_VERSION: &str = "00000000000000";
	const POSTS_VERSION: &str = "00000000000001";

	fn seed_post(conn: &mut SqliteConnection, id: i64, author: &str) {
		diesel::sql_query(format!(
			"INSERT INTO posts (id, author, text, visibility, status) \
			 VALUES ({id}, '{author}', 't', 'everyone', 'live')"
		))
		.execute(conn)
		.expect("seed post");
	}

	#[derive(QueryableByName)]
	struct Rowid {
		// The explicit `sql_type` keeps the derive from inferring a table name
		// (and a nonexistent `rowids` module) from the struct name.
		#[diesel(sql_type = diesel::sql_types::BigInt)]
		rowid: i64,
	}

	fn last_rowid(conn: &mut SqliteConnection) -> i64 {
		diesel::sql_query("SELECT last_insert_rowid() AS rowid")
			.get_result::<Rowid>(conn)
			.expect("last insert rowid")
			.rowid
	}

	/// The migration versions recorded as applied in `__diesel_schema_migrations`.
	fn applied_versions(conn: &mut SqliteConnection) -> Vec<String> {
		#[derive(QueryableByName)]
		struct Version {
			// The explicit `sql_type` keeps the derive from inferring a table
			// name from the struct name.
			#[diesel(sql_type = diesel::sql_types::Text)]
			version: String,
		}
		diesel::sql_query("SELECT version FROM __diesel_schema_migrations ORDER BY version")
			.get_results::<Version>(conn)
			.expect("query applied migration versions")
			.into_iter()
			.map(|v| v.version)
			.collect()
	}

	/// Simulates a database from before the posts migration existed: opens
	/// `path` and applies only `00000000000000_initial`.
	fn old_schema_conn(path: &Path) -> SqliteConnection {
		let mut conn = SqliteConnection::establish(&path.to_string_lossy()).expect("open database");
		conn.batch_execute("PRAGMA foreign_keys = ON")
			.expect("enable foreign keys");
		let pending = conn
			.pending_migrations(MIGRATIONS)
			.expect("list pending migrations");
		let initial = pending
			.iter()
			.find(|m| m.name().version().as_owned() == MigrationVersion::from(INITIAL_VERSION))
			.expect("initial migration must be embedded");
		conn.run_migration(&**initial)
			.expect("apply the initial migration");
		conn
	}

	/// Applies every migration pending on `conn` (the upgrade path: anything
	/// after the migrations already recorded as applied).
	fn apply_pending(conn: &mut SqliteConnection) {
		let pending = conn
			.pending_migrations(MIGRATIONS)
			.expect("list pending migrations");
		for m in &pending {
			conn.run_migration(&**m).expect("apply pending migration");
		}
	}

	/// The program must be reentrant: starting from an existing database must
	/// succeed and preserve data. Migrations are embedded, so no external
	/// CLI state is required.
	#[test]
	fn migrations_apply_and_are_reentrant() {
		let db = temp_db("reentrant");
		{
			let mut conn = establish(&db).expect("first establish");
			diesel::sql_query("INSERT INTO accounts (username, password) VALUES ('alice', 'pw')")
				.execute(&mut conn)
				.expect("insert account");
		}
		let mut conn =
			establish(&db).expect("second establish on an existing database must succeed");
		let count: i64 = accounts::table
			.count()
			.get_result(&mut conn)
			.expect("count accounts");
		assert_eq!(count, 1, "data must survive re-establishment");
		std::fs::remove_dir_all(db.parent().expect("db has a parent")).ok();
	}

	/// `World.account-at` is a function and `Step.register` fails
	/// (`signup-failed`) when the account already exists: at most one row per
	/// username. TEXT uses BINARY collation, so usernames are case-sensitive,
	/// matching Agda's `String` equality (`≟ₛ`).
	#[test]
	fn duplicate_username_rejected() {
		let mut conn = mem();
		diesel::sql_query("INSERT INTO accounts (username, password) VALUES ('alice', 'pw1')")
			.execute(&mut conn)
			.expect("insert alice");
		let dup =
			diesel::sql_query("INSERT INTO accounts (username, password) VALUES ('alice', 'pw2')")
				.execute(&mut conn);
		assert!(dup.is_err(), "duplicate username must be rejected");
		let case =
			diesel::sql_query("INSERT INTO accounts (username, password) VALUES ('Alice', 'pw3')")
				.execute(&mut conn);
		assert!(case.is_ok(), "usernames are case-sensitive");
	}

	/// `World.no-duplicate-likes` (`uniq (Post.likes post)`) is enforced by
	/// the `likes` composite primary key `(post_id, username)`; likes are
	/// added `INSERT OR IGNORE` (set-style), so re-liking is idempotent and
	/// never duplicates.
	#[test]
	fn duplicate_like_rejected() {
		let mut conn = mem();
		seed_post(&mut conn, 1, "alice");
		diesel::sql_query("INSERT INTO likes (post_id, username) VALUES (1, 'alice')")
			.execute(&mut conn)
			.expect("first like");
		let dup = diesel::sql_query("INSERT INTO likes (post_id, username) VALUES (1, 'alice')")
			.execute(&mut conn);
		assert!(dup.is_err(), "duplicate like must be rejected");
		let other = diesel::sql_query("INSERT INTO likes (post_id, username) VALUES (1, 'bob')")
			.execute(&mut conn);
		assert!(other.is_ok(), "different users may like the same post");
	}

	/// `Visibility`, `PostStatus` and `SessionStatus` are finite enums in the
	/// spec; the schema stores them as TEXT with CHECK constraints so illegal
	/// states are unrepresentable. `unused` is row-absence, not a stored
	/// session status.
	#[test]
	fn invalid_enum_values_rejected() {
		let mut conn = mem();
		let bad_visibility = diesel::sql_query(
			"INSERT INTO posts (author, text, visibility, status) \
			 VALUES ('a', 't', 'secret', 'live')",
		)
		.execute(&mut conn);
		assert!(
			bad_visibility.is_err(),
			"visibility must be everyone/followers-only"
		);

		let bad_status = diesel::sql_query(
			"INSERT INTO posts (author, text, visibility, status) \
			 VALUES ('a', 't', 'everyone', 'archived')",
		)
		.execute(&mut conn);
		assert!(bad_status.is_err(), "status must be live/deleted");

		let bad_default = diesel::sql_query(
			"INSERT INTO accounts (username, password, default_visibility) \
			 VALUES ('a', 'p', 'secret')",
		)
		.execute(&mut conn);
		assert!(
			bad_default.is_err(),
			"default_visibility must be everyone/followers-only"
		);

		let bad_session =
			diesel::sql_query("INSERT INTO sessions (username, status) VALUES ('a', 'unused')")
				.execute(&mut conn);
		assert!(
			bad_session.is_err(),
			"session status must be active/revoked"
		);

		let ok =
			diesel::sql_query("INSERT INTO sessions (username, status) VALUES ('a', 'active')")
				.execute(&mut conn);
		assert!(ok.is_ok(), "active sessions are accepted");
	}

	/// `World.only-valid-replies` requires `child-pid ≢ parent-pid`: a post
	/// cannot be its own parent.
	#[test]
	fn self_parent_rejected() {
		let mut conn = mem();
		seed_post(&mut conn, 1, "alice");
		let self_parent = diesel::sql_query(
			"INSERT INTO posts (id, author, text, visibility, status, parent_id) \
			 VALUES (2, 'bob', 't', 'everyone', 'live', 2)",
		)
		.execute(&mut conn);
		assert!(self_parent.is_err(), "a post cannot be its own parent");
	}

	/// `World.only-valid-replies` requires the parent post to exist; the FK on
	/// `posts.parent_id` enforces it (`establish` must enable
	/// `PRAGMA foreign_keys`).
	#[test]
	fn dangling_parent_rejected() {
		let mut conn = mem();
		let dangling = diesel::sql_query(
			"INSERT INTO posts (author, text, visibility, status, parent_id) \
			 VALUES ('bob', 't', 'everyone', 'live', 999)",
		)
		.execute(&mut conn);
		assert!(
			dangling.is_err(),
			"parent_id must reference an existing post"
		);
	}

	/// Fresh ids back the derived `newest-first` list (`SELECT id FROM posts
	/// ORDER BY id DESC`) and the derived reply list: ids must increase
	/// monotonically and never be reused (`AUTOINCREMENT`), matching the
	/// spec's `CreateNew` freshness requirement (`PostIsNew`, and `login`'s
	/// `unused` session requirement). See `ImplProofs.allocations-distinct`.
	#[test]
	fn ids_are_monotonic_and_fresh() {
		let mut conn = mem();
		let insert_post = |conn: &mut SqliteConnection| {
			diesel::sql_query(
				"INSERT INTO posts (author, text, visibility, status) \
				 VALUES ('a', 't', 'everyone', 'live')",
			)
			.execute(conn)
			.expect("insert post");
			last_rowid(conn)
		};
		let id1 = insert_post(&mut conn);
		// The spec never removes posts, but ids must not be reused even if a
		// row is removed: AUTOINCREMENT guarantees monotonicity.
		diesel::sql_query(format!("DELETE FROM posts WHERE id = {id1}"))
			.execute(&mut conn)
			.expect("delete post");
		let id2 = insert_post(&mut conn);
		assert!(id2 > id1, "post ids must be monotonic and never reused");

		let insert_session = |conn: &mut SqliteConnection| {
			diesel::sql_query("INSERT INTO sessions (username, status) VALUES ('a', 'active')")
				.execute(conn)
				.expect("insert session");
			last_rowid(conn)
		};
		let sid1 = insert_session(&mut conn);
		let sid2 = insert_session(&mut conn);
		assert!(sid2 > sid1, "session ids must be monotonic");
	}

	/// Round-trips a small spec-shaped world and selects it back through the
	/// `crate::schema` table definitions, validating that the Rust schema
	/// agrees with the SQL migrations.
	#[test]
	fn roundtrip_world() {
		let mut conn = mem();
		diesel::sql_query(
			"INSERT INTO accounts (username, password) VALUES ('alice', 'pw'), ('bob', 'pw')",
		)
		.execute(&mut conn)
		.expect("insert accounts");
		seed_post(&mut conn, 1, "alice");
		diesel::sql_query(
			"INSERT INTO posts (id, author, text, visibility, status, parent_id) \
			 VALUES (2, 'bob', 'reply', 'followers-only', 'live', 1)",
		)
		.execute(&mut conn)
		.expect("insert reply");
		diesel::sql_query(
			"INSERT INTO posts (id, author, text, visibility, status) \
			 VALUES (3, 'alice', 'gone', 'everyone', 'deleted')",
		)
		.execute(&mut conn)
		.expect("insert deleted post");
		diesel::sql_query("INSERT INTO likes (post_id, username) VALUES (1, 'alice'), (1, 'bob')")
			.execute(&mut conn)
			.expect("insert likes");
		diesel::sql_query("INSERT INTO follows (follower, followee) VALUES ('alice', 'bob')")
			.execute(&mut conn)
			.expect("insert follow");
		diesel::sql_query(
			"INSERT INTO sessions (id, username, status) VALUES (1, 'alice', 'active'), (2, 'bob', 'revoked')",
		)
		.execute(&mut conn)
		.expect("insert sessions");

		#[derive(Queryable)]
		struct PostRow {
			id: i64,
			author: String,
			text: String,
			visibility: String,
			status: String,
			parent_id: Option<i64>,
		}

		let all_posts: Vec<PostRow> = posts::table
			.order(posts::id.asc())
			.load(&mut conn)
			.expect("load posts");
		assert_eq!(all_posts.len(), 3);
		assert_eq!(
			(
				all_posts[0].id,
				all_posts[0].author.as_str(),
				all_posts[0].text.as_str()
			),
			(1, "alice", "t")
		);
		assert_eq!(
			(
				all_posts[1].id,
				all_posts[1].author.as_str(),
				all_posts[1].text.as_str()
			),
			(2, "bob", "reply")
		);
		assert_eq!(
			(
				all_posts[2].id,
				all_posts[2].author.as_str(),
				all_posts[2].text.as_str()
			),
			(3, "alice", "gone")
		);
		assert_eq!(all_posts[1].visibility, "followers-only");
		assert_eq!(all_posts[1].parent_id, Some(1));
		assert_eq!(all_posts[2].status, "deleted");

		// Derived newest-first: every post is permanently in the list.
		let newest_first: Vec<i64> = posts::table
			.select(posts::id)
			.order(posts::id.desc())
			.load(&mut conn)
			.expect("newest-first");
		assert_eq!(newest_first, vec![3, 2, 1]);

		// Derived replies of post 1, newest-first.
		let replies: Vec<i64> = posts::table
			.select(posts::id)
			.filter(posts::parent_id.eq(Some(1)))
			.order(posts::id.desc())
			.load(&mut conn)
			.expect("replies");
		assert_eq!(replies, vec![2]);

		// `returned-post` carries the like count.
		let like_count: i64 = likes::table
			.filter(likes::post_id.eq(1))
			.count()
			.get_result(&mut conn)
			.expect("like count");
		assert_eq!(like_count, 2);

		// `World.follows` rows; absence means false.
		let follow_count: i64 = follows::table
			.filter(
				follows::follower
					.eq("alice")
					.and(follows::followee.eq("bob")),
			)
			.count()
			.get_result(&mut conn)
			.expect("follow count");
		assert_eq!(follow_count, 1);

		#[derive(Queryable)]
		struct SessionRow {
			id: i64,
			username: String,
			status: String,
		}
		let session_rows: Vec<SessionRow> = sessions::table
			.order(sessions::id.asc())
			.load(&mut conn)
			.expect("load sessions");
		assert_eq!(session_rows.len(), 2);
		assert_eq!(
			(session_rows[0].id, session_rows[0].username.as_str()),
			(1, "alice")
		);
		assert_eq!(session_rows[0].status, "active");
		assert_eq!(
			(session_rows[1].id, session_rows[1].username.as_str()),
			(2, "bob")
		);
		assert_eq!(session_rows[1].status, "revoked");

		#[derive(Queryable)]
		struct AccountRow {
			username: String,
			password: String,
			default_visibility: String,
		}
		let account_rows: Vec<AccountRow> = accounts::table
			.order(accounts::username.asc())
			.load(&mut conn)
			.expect("load accounts");
		assert_eq!(account_rows.len(), 2);
		assert_eq!(account_rows[0].username, "alice");
		assert_eq!(account_rows[0].password, "pw");
		assert_eq!(account_rows[1].username, "bob");
		assert_eq!(account_rows[1].password, "pw");
		assert_eq!(
			account_rows[0].default_visibility, "everyone",
			"Step.create-account always registers with everyone"
		);
	}

	/// The posts/tweets migration (`00000000000001_posts`) must be embedded in
	/// the binary and applied by `establish`: after establishing a fresh
	/// database, `__diesel_schema_migrations` records the posts migration
	/// (version `00000000000001`).
	/// See `ImplProofs.migration-preserves-post-invariants`.
	#[test]
	fn posts_migration_is_embedded_and_applied() {
		let mut conn = mem();
		let versions = applied_versions(&mut conn);
		assert!(
			versions.contains(&POSTS_VERSION.to_string()),
			"the posts migration must be embedded and applied by establish, got {versions:?}"
		);
		assert!(
			versions.contains(&INITIAL_VERSION.to_string()),
			"the initial migration must be applied, got {versions:?}"
		);
	}

	/// Upgrade path (the reentrancy requirement): a database created before
	/// the posts migration existed — only `00000000000000_initial` applied —
	/// must accept the new migration without losing data. The migration's
	/// `up.sql` is idempotent (`CREATE TABLE IF NOT EXISTS`), so applying it
	/// to a database that already holds `posts` must be a no-op on the data:
	/// every stored post, reply and like survives, and re-establishing on the
	/// migrated database succeeds.
	/// See `ImplProofs.migration-preserves-post-invariants`.
	#[test]
	fn posts_migration_upgrade_preserves_existing_world() {
		let db = temp_db("posts-migration-upgrade");
		let mut conn = old_schema_conn(&db);

		// Seed a small world on the old schema.
		diesel::sql_query("INSERT INTO accounts (username, password) VALUES ('alice', 'pw')")
			.execute(&mut conn)
			.expect("insert account");
		seed_post(&mut conn, 1, "alice");
		diesel::sql_query(
			"INSERT INTO posts (id, author, text, visibility, status, parent_id) \
			 VALUES (2, 'alice', 'reply', 'followers-only', 'live', 1)",
		)
		.execute(&mut conn)
		.expect("insert reply");
		diesel::sql_query("INSERT INTO likes (post_id, username) VALUES (1, 'alice')")
			.execute(&mut conn)
			.expect("insert like");

		// Apply the migrations pending on this database (the posts migration,
		// once it exists).
		apply_pending(&mut conn);

		// The migration is recorded …
		let versions = applied_versions(&mut conn);
		assert!(
			versions.contains(&POSTS_VERSION.to_string()),
			"the posts migration must apply to an existing database, got {versions:?}"
		);

		// … and every stored post, reply and like survives: `World.post-at`,
		// the derived `newest-first`, and `Post.likes` are unchanged.
		let newest_first: Vec<i64> = posts::table
			.select(posts::id)
			.order(posts::id.desc())
			.load(&mut conn)
			.expect("newest-first");
		assert_eq!(newest_first, vec![2, 1]);
		let reply_parent: Option<i64> = posts::table
			.filter(posts::id.eq(2))
			.select(posts::parent_id)
			.first(&mut conn)
			.expect("load reply parent");
		assert_eq!(reply_parent, Some(1));
		let like_count: i64 = likes::table
			.count()
			.get_result(&mut conn)
			.expect("count likes");
		assert_eq!(like_count, 1);

		// Reentrant: establishing again on the migrated database succeeds and
		// loses nothing.
		drop(conn);
		let mut conn = establish(&db).expect("re-establish after migration");
		let account_count: i64 = accounts::table
			.count()
			.get_result(&mut conn)
			.expect("count accounts");
		assert_eq!(account_count, 1, "data must survive the migration");
		std::fs::remove_dir_all(db.parent().expect("db has a parent")).ok();
	}
}
