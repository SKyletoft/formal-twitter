//! Tests against the production `migrations/` directory and the production
//! `formal_twitter::db::connect`: the shipped migrations must be
//! byte-identical to the test fixture (`tests/migrations/`), and connecting
//! through them must be reentrant and persistent.
//!
//! Reentrancy and persistence are proven in `backend/ImplProofs.agda`
//! (`boot-fresh`, `boot-db-idem`, `boot-dbⁿ-idem`, `boot-preserves-data`).

use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};

use diesel::QueryableByName;
use diesel::prelude::*;
use diesel::sql_query;
use diesel::sql_types::{BigInt, Integer, Text};

use formal_twitter::db::connect;

const PRODUCTION_UP: &str = include_str!("../migrations/20260101000000_create_core_tables/up.sql");
const FIXTURE_UP: &str =
	include_str!("../tests/migrations/20260101000000_create_core_tables/up.sql");
const PRODUCTION_DOWN: &str =
	include_str!("../migrations/20260101000000_create_core_tables/down.sql");
const FIXTURE_DOWN: &str =
	include_str!("../tests/migrations/20260101000000_create_core_tables/down.sql");
const PRODUCTION_INDEXES_UP: &str =
	include_str!("../migrations/20260101010000_add_lookup_indexes/up.sql");
const FIXTURE_INDEXES_UP: &str =
	include_str!("../tests/migrations/20260101010000_add_lookup_indexes/up.sql");
const PRODUCTION_INDEXES_DOWN: &str =
	include_str!("../migrations/20260101010000_add_lookup_indexes/down.sql");
const FIXTURE_INDEXES_DOWN: &str =
	include_str!("../tests/migrations/20260101010000_add_lookup_indexes/down.sql");
const PRODUCTION_LIKES_UP: &str =
	include_str!("../migrations/20260101020000_create_likes_table/up.sql");
const FIXTURE_LIKES_UP: &str =
	include_str!("../tests/migrations/20260101020000_create_likes_table/up.sql");
const PRODUCTION_LIKES_DOWN: &str =
	include_str!("../migrations/20260101020000_create_likes_table/down.sql");
const FIXTURE_LIKES_DOWN: &str =
	include_str!("../tests/migrations/20260101020000_create_likes_table/down.sql");

/// The production migrations must not drift from the fixture the schema
/// tests pin down.
#[test]
fn production_migrations_are_byte_identical_to_the_fixture() {
	assert_eq!(PRODUCTION_UP, FIXTURE_UP);
	assert_eq!(PRODUCTION_DOWN, FIXTURE_DOWN);
	assert_eq!(PRODUCTION_INDEXES_UP, FIXTURE_INDEXES_UP);
	assert_eq!(PRODUCTION_INDEXES_DOWN, FIXTURE_INDEXES_DOWN);
	assert_eq!(PRODUCTION_LIKES_UP, FIXTURE_LIKES_UP);
	assert_eq!(PRODUCTION_LIKES_DOWN, FIXTURE_LIKES_DOWN);
}

struct TempDb {
	path: PathBuf,
}

impl TempDb {
	fn new(tag: &str) -> Self {
		static COUNTER: AtomicUsize = AtomicUsize::new(0);
		let n = COUNTER.fetch_add(1, Ordering::SeqCst);
		let path = std::env::temp_dir().join(format!(
			"formal-twitter-prod-{tag}-{}-{n}.sqlite3",
			std::process::id()
		));
		let _ = std::fs::remove_file(&path);
		Self { path }
	}
}

impl Drop for TempDb {
	fn drop(&mut self) {
		let _ = std::fs::remove_file(&self.path);
		let _ = std::fs::remove_file(with_suffix(&self.path, "-wal"));
		let _ = std::fs::remove_file(with_suffix(&self.path, "-shm"));
	}
}

fn with_suffix(path: &Path, suffix: &str) -> PathBuf {
	let mut s = path.as_os_str().to_os_string();
	s.push(suffix);
	PathBuf::from(s)
}

#[derive(QueryableByName)]
struct CountRow {
	#[diesel(sql_type = BigInt)]
	count: i64,
}

#[derive(QueryableByName)]
struct NameRow {
	#[diesel(sql_type = Text)]
	name: String,
}

#[derive(Debug, PartialEq, QueryableByName)]
struct AccountRow {
	#[diesel(sql_type = Text)]
	username: String,
	#[diesel(sql_type = Text)]
	password: String,
	#[diesel(sql_type = Integer)]
	default_visibility: i32,
}

fn table_names(conn: &mut SqliteConnection) -> Vec<String> {
	sql_query("SELECT name FROM sqlite_master WHERE type = 'table' ORDER BY name")
		.load::<NameRow>(conn)
		.unwrap()
		.into_iter()
		.map(|row| row.name)
		.collect()
}

fn applied_migration_count(conn: &mut SqliteConnection) -> i64 {
	sql_query("SELECT COUNT(*) AS count FROM __diesel_schema_migrations")
		.get_result::<CountRow>(conn)
		.unwrap()
		.count
}

/// The production `connect` creates every table on a fresh file.
/// Proof: `boot-fresh` in ImplProofs.agda.
#[test]
fn production_connect_creates_all_tables() {
	let db = TempDb::new("fresh");
	let mut conn = connect(&db.path).unwrap();
	let names = table_names(&mut conn);
	for expected in [
		"accounts",
		"posts",
		"sessions",
		"follows",
		"timelines",
		"likes",
	] {
		assert!(
			names.contains(&expected.to_string()),
			"missing table {expected}"
		);
	}
	assert_eq!(applied_migration_count(&mut conn), 3);
	let indexes: Vec<String> = sql_query(
		"SELECT name FROM sqlite_master WHERE type = 'index' AND name IN ('posts_parent', 'timelines_seq') ORDER BY name",
	)
		.load::<NameRow>(&mut conn)
		.unwrap()
		.into_iter()
		.map(|row| row.name)
		.collect();
	assert_eq!(
		indexes,
		vec!["posts_parent".to_string(), "timelines_seq".to_string()]
	);
}

/// Reconnecting through the production `connect` is a no-op on the schema
/// and preserves every row.
/// Proof: `boot-dbⁿ-idem` and `boot-preserves-data` in ImplProofs.agda.
#[test]
fn production_connect_is_reentrant_and_preserves_data() {
	let db = TempDb::new("reentrant");
	{
		let mut conn = connect(&db.path).unwrap();
		sql_query(
			"INSERT INTO accounts (username, password, default_visibility) VALUES ('alice', 'secret', 1)",
		)
		.execute(&mut conn)
		.unwrap();
		sql_query(
			"INSERT INTO posts (author, text, visibility, status, parent) VALUES ('alice', 'hello', 0, 0, NULL)",
		)
		.execute(&mut conn)
		.unwrap();
		sql_query("INSERT INTO sessions (username, revoked) VALUES ('alice', 0)")
			.execute(&mut conn)
			.unwrap();
		sql_query("INSERT INTO follows (follower, followee) VALUES ('alice', 'alice')")
			.execute(&mut conn)
			.unwrap();
		sql_query("INSERT INTO likes (post_id, username) VALUES (1, 'alice')")
			.execute(&mut conn)
			.unwrap();
	}
	let mut conn = connect(&db.path).unwrap();
	assert_eq!(applied_migration_count(&mut conn), 3);
	let names = table_names(&mut conn);
	for expected in [
		"accounts",
		"posts",
		"sessions",
		"follows",
		"timelines",
		"likes",
	] {
		assert!(names.contains(&expected.to_string()));
	}
	let accounts: Vec<AccountRow> =
		sql_query("SELECT username, password, default_visibility FROM accounts ORDER BY username")
			.load(&mut conn)
			.unwrap();
	assert_eq!(
		accounts,
		vec![AccountRow {
			username: "alice".to_string(),
			password: "secret".to_string(),
			default_visibility: 1,
		}]
	);
	let posts: i64 = sql_query("SELECT COUNT(*) AS count FROM posts")
		.get_result::<CountRow>(&mut conn)
		.unwrap()
		.count;
	let sessions: i64 = sql_query("SELECT COUNT(*) AS count FROM sessions")
		.get_result::<CountRow>(&mut conn)
		.unwrap()
		.count;
	let follows: i64 = sql_query("SELECT COUNT(*) AS count FROM follows")
		.get_result::<CountRow>(&mut conn)
		.unwrap()
		.count;
	let likes: i64 = sql_query("SELECT COUNT(*) AS count FROM likes")
		.get_result::<CountRow>(&mut conn)
		.unwrap()
		.count;
	assert_eq!((posts, sessions, follows, likes), (1, 1, 1, 1));
}

/// The production `connect` enforces foreign keys (the pragma runs on every
/// connect) and the enum CHECK constraints.
/// Proofs: `schema-invariants-preserved` and `nat→vis?-decodes-only-0-1` in
/// ImplProofs.agda.
#[test]
fn production_connect_enforces_constraints() {
	let db = TempDb::new("constraints");
	let mut conn = connect(&db.path).unwrap();
	sql_query(
		"INSERT INTO accounts (username, password, default_visibility) VALUES ('alice', 'pw', 0)",
	)
	.execute(&mut conn)
	.unwrap();
	assert!(
		sql_query(
			"INSERT INTO posts (author, text, visibility, status, parent) VALUES ('nobody', 'x', 0, 0, NULL)"
		)
		.execute(&mut conn)
		.is_err(),
		"post with unknown author must be rejected"
	);
	assert!(
		sql_query(
			"INSERT INTO accounts (username, password, default_visibility) VALUES ('bob', 'pw', 2)"
		)
		.execute(&mut conn)
		.is_err(),
		"default_visibility 2 must be rejected"
	);
	sql_query(
		"INSERT INTO posts (author, text, visibility, status, parent) VALUES ('alice', 'x', 1, 1, NULL)",
	)
	.execute(&mut conn)
	.unwrap();
}
