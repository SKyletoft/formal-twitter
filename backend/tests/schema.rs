//! Schema-level tests for the Diesel schema and the migrations that create
//! `accounts`, `posts`, `sessions`, `follows`, `timelines`, and `likes`.
//!
//! The migration SQL under `tests/migrations/` is the fixture the production
//! `backend/migrations/` directory must reproduce; these tests pin down the
//! storage-level behaviour the spec requires:
//!
//! * `spec/Twitter.agda` `World.only-used-pids` / `only-used-sids`
//!   ↔ rows exist exactly for used ids (AUTOINCREMENT never reuses ids),
//! * `World.only-valid-sessions` / `only-valid-replies` / `only-valid-posts`
//!   ↔ foreign keys `sessions.username → accounts`, `posts.parent → posts`,
//!   `timelines.post_id → posts`,
//! * `World.no-duplicate-posts` ↔ `timelines.post_id` primary key,
//! * `World.no-duplicate-likes` ↔ `likes (post_id, username)` primary key,
//!   with both columns foreign keys to `posts` and `accounts`,
//! * `World.create-account` / `failed-create-account` ↔ `accounts.username`
//!   primary key,
//! * `World.logout` (revoked sessions keep their row) ↔ `sessions.revoked`
//!   flag with the row retained,
//! * `Visibility` / `PostStatus` having exactly two constructors ↔
//!   `CHECK (… IN (0, 1))`.
//!
//! Every QuickCheck property below has a matching proof in
//! `backend/ImplProofs.agda`; the proof name is quoted in each property's
//! doc comment.

use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};

use diesel::QueryableByName;
use diesel::connection::SimpleConnection;
use diesel::prelude::*;
use diesel::sql_query;
use diesel::sql_types::{BigInt, Integer, Nullable, Text};
use diesel::sqlite::SqliteConnection;
use diesel_migrations::{EmbeddedMigrations, MigrationHarness, embed_migrations};
use quickcheck::quickcheck;
use quickcheck::{Arbitrary, Gen};

const MIGRATIONS: EmbeddedMigrations = embed_migrations!("tests/migrations");

diesel::table! {
	accounts (username) {
		username -> Text,
		password -> Text,
		default_visibility -> Integer,
	}
}

diesel::table! {
	posts (id) {
		id -> Integer,
		author -> Text,
		text -> Text,
		visibility -> Integer,
		status -> Integer,
		parent -> Nullable<Integer>,
	}
}

diesel::table! {
	sessions (id) {
		id -> Integer,
		username -> Text,
		revoked -> Integer,
	}
}

diesel::table! {
	follows (follower, followee) {
		follower -> Text,
		followee -> Text,
	}
}

diesel::table! {
	timelines (post_id) {
		post_id -> Integer,
		seq -> Integer,
	}
}

diesel::table! {
	likes (post_id, username) {
		post_id -> Integer,
		username -> Text,
	}
}

struct TempDb {
	path: PathBuf,
}

impl TempDb {
	fn new(tag: &str) -> Self {
		static COUNTER: AtomicUsize = AtomicUsize::new(0);
		let n = COUNTER.fetch_add(1, Ordering::SeqCst);
		let path = std::env::temp_dir().join(format!(
			"formal-twitter-{tag}-{}-{n}.sqlite3",
			std::process::id()
		));
		let _ = std::fs::remove_file(&path);
		Self { path }
	}

	/// Open (creating if needed) the database file, set the production
	/// pragmas, and apply any pending migrations. Calling this repeatedly on
	/// the same file is the reentrancy the loop requires.
	fn establish(&self) -> SqliteConnection {
		let mut conn = SqliteConnection::establish(&format!("sqlite://{}", self.path.display()))
			.expect("cannot open database file");
		conn.batch_execute(
			"PRAGMA foreign_keys = ON; PRAGMA journal_mode = WAL; PRAGMA synchronous = NORMAL;",
		)
		.expect("cannot set pragmas");
		conn.run_pending_migrations(MIGRATIONS)
			.expect("migrations must apply cleanly");
		conn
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

fn exec(conn: &mut SqliteConnection, sql: &str) -> QueryResult<usize> {
	sql_query(sql).execute(conn)
}

fn insert_account(conn: &mut SqliteConnection, username: &str, password: &str, vis: i32) {
	sql_query("INSERT INTO accounts (username, password, default_visibility) VALUES (?, ?, ?)")
		.bind::<Text, _>(username)
		.bind::<Text, _>(password)
		.bind::<Integer, _>(vis)
		.execute(conn)
		.unwrap();
}

#[derive(QueryableByName, Debug, PartialEq, Eq)]
struct NameRow {
	#[diesel(sql_type = Text)]
	name: String,
}

#[derive(QueryableByName, Debug, PartialEq, Eq)]
struct CountRow {
	#[diesel(sql_type = BigInt)]
	count: i64,
}

#[derive(QueryableByName, Debug, PartialEq, Eq)]
struct LastIdRow {
	#[diesel(sql_type = BigInt)]
	id: i64,
}

#[derive(QueryableByName, Debug, PartialEq, Eq)]
struct AccountRow {
	#[diesel(sql_type = Text)]
	username: String,
	#[diesel(sql_type = Text)]
	password: String,
	#[diesel(sql_type = Integer)]
	default_visibility: i32,
}

#[derive(QueryableByName, Debug, PartialEq, Eq)]
struct PostRow {
	#[diesel(sql_type = Integer)]
	id: i32,
	#[diesel(sql_type = Text)]
	author: String,
	#[diesel(sql_type = Text)]
	text: String,
	#[diesel(sql_type = Integer)]
	visibility: i32,
	#[diesel(sql_type = Integer)]
	status: i32,
	#[diesel(sql_type = Nullable<Integer>)]
	parent: Option<i32>,
}

#[derive(QueryableByName, Debug, PartialEq, Eq)]
struct SessionRow {
	#[diesel(sql_type = Integer)]
	id: i32,
	#[diesel(sql_type = Text)]
	username: String,
	#[diesel(sql_type = Integer)]
	revoked: i32,
}

#[derive(QueryableByName, Debug, PartialEq, Eq)]
struct SessionStatusRow {
	#[diesel(sql_type = Text)]
	username: String,
	#[diesel(sql_type = Integer)]
	revoked: i32,
}

#[derive(QueryableByName, Debug, PartialEq, Eq)]
struct FollowRow {
	#[diesel(sql_type = Text)]
	follower: String,
	#[diesel(sql_type = Text)]
	followee: String,
}

#[derive(QueryableByName, Debug, PartialEq, Eq)]
struct TimelineRow {
	#[diesel(sql_type = Integer)]
	post_id: i32,
	#[diesel(sql_type = Integer)]
	seq: i32,
}

#[derive(QueryableByName, Debug, PartialEq, Eq)]
struct LikeRow {
	#[diesel(sql_type = Integer)]
	post_id: i32,
	#[diesel(sql_type = Text)]
	username: String,
}

fn last_insert_rowid(conn: &mut SqliteConnection) -> i32 {
	sql_query("SELECT last_insert_rowid() AS id")
		.get_result::<LastIdRow>(conn)
		.unwrap()
		.id as i32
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

#[derive(Debug, PartialEq, Eq)]
struct Dump {
	accounts: Vec<AccountRow>,
	posts: Vec<PostRow>,
	sessions: Vec<SessionRow>,
	follows: Vec<FollowRow>,
	timelines: Vec<TimelineRow>,
	likes: Vec<LikeRow>,
}

fn dump_all(conn: &mut SqliteConnection) -> Dump {
	Dump {
		accounts: sql_query(
			"SELECT username, password, default_visibility FROM accounts ORDER BY username",
		)
		.load::<AccountRow>(conn)
		.unwrap(),
		posts: sql_query(
			"SELECT id, author, text, visibility, status, parent FROM posts ORDER BY id",
		)
		.load::<PostRow>(conn)
		.unwrap(),
		sessions: sql_query("SELECT id, username, revoked FROM sessions ORDER BY id")
			.load::<SessionRow>(conn)
			.unwrap(),
		follows: sql_query("SELECT follower, followee FROM follows ORDER BY follower, followee")
			.load::<FollowRow>(conn)
			.unwrap(),
		timelines: sql_query("SELECT post_id, seq FROM timelines ORDER BY post_id")
			.load::<TimelineRow>(conn)
			.unwrap(),
		likes: sql_query("SELECT post_id, username FROM likes ORDER BY post_id, username")
			.load::<LikeRow>(conn)
			.unwrap(),
	}
}

/// Insert a dataset whose every reference is satisfied (posts only reference
/// earlier posts, follows/timelines/likes use `INSERT OR IGNORE` so duplicate
/// keys collapse instead of failing). Returns the assigned post ids in order.
fn insert_dataset(conn: &mut SqliteConnection, ds: &Dataset) -> Vec<i32> {
	for (username, password, vis) in &ds.accounts {
		sql_query("INSERT INTO accounts (username, password, default_visibility) VALUES (?, ?, ?)")
			.bind::<Text, _>(username)
			.bind::<Text, _>(password)
			.bind::<Integer, _>(*vis as i32)
			.execute(conn)
			.unwrap();
	}
	let mut post_ids: Vec<i32> = Vec::new();
	for p in &ds.posts {
		let parent = p.parent.map(|j| post_ids[j]);
		sql_query(
			"INSERT INTO posts (author, text, visibility, status, parent) VALUES (?, ?, ?, ?, ?)",
		)
		.bind::<Text, _>(&ds.accounts[p.author].0)
		.bind::<Text, _>(&p.text)
		.bind::<Integer, _>(p.visibility as i32)
		.bind::<Integer, _>(p.status as i32)
		.bind::<Nullable<Integer>, _>(parent)
		.execute(conn)
		.unwrap();
		post_ids.push(last_insert_rowid(conn));
	}
	for (account, revoked) in &ds.sessions {
		sql_query("INSERT INTO sessions (username, revoked) VALUES (?, ?)")
			.bind::<Text, _>(&ds.accounts[*account].0)
			.bind::<Integer, _>(*revoked as i32)
			.execute(conn)
			.unwrap();
	}
	for (f, e) in &ds.follows {
		sql_query("INSERT OR IGNORE INTO follows (follower, followee) VALUES (?, ?)")
			.bind::<Text, _>(&ds.accounts[*f].0)
			.bind::<Text, _>(&ds.accounts[*e].0)
			.execute(conn)
			.unwrap();
	}
	for (i, t) in ds.timelines.iter().enumerate() {
		sql_query("INSERT OR IGNORE INTO timelines (post_id, seq) VALUES (?, ?)")
			.bind::<Integer, _>(post_ids[*t])
			.bind::<Integer, _>(i as i32)
			.execute(conn)
			.unwrap();
	}
	for (post, account) in &ds.likes {
		sql_query("INSERT OR IGNORE INTO likes (post_id, username) VALUES (?, ?)")
			.bind::<Integer, _>(post_ids[*post])
			.bind::<Text, _>(&ds.accounts[*account].0)
			.execute(conn)
			.unwrap();
	}
	post_ids
}

/// Assert every stored row satisfies the schema invariants that the spec's
/// `World` invariants require (foreign keys, no self-parenting, timelines and
/// likes referencing existing posts).
fn check_invariants(conn: &mut SqliteConnection) {
	let dump = dump_all(conn);
	let usernames: Vec<&str> = dump.accounts.iter().map(|a| a.username.as_str()).collect();
	let post_ids: Vec<i32> = dump.posts.iter().map(|p| p.id).collect();
	for post in &dump.posts {
		assert!(
			usernames.contains(&post.author.as_str()),
			"post author must reference an existing account"
		);
		if let Some(parent) = post.parent {
			assert!(
				post_ids.contains(&parent),
				"post parent must reference an existing post"
			);
			assert_ne!(parent, post.id, "a post must not be its own parent");
		}
	}
	for session in &dump.sessions {
		assert!(
			usernames.contains(&session.username.as_str()),
			"session user must reference an existing account"
		);
	}
	for follow in &dump.follows {
		assert!(
			usernames.contains(&follow.follower.as_str()),
			"follower must reference an existing account"
		);
		assert!(
			usernames.contains(&follow.followee.as_str()),
			"followee must reference an existing account"
		);
	}
	for timeline in &dump.timelines {
		assert!(
			post_ids.contains(&timeline.post_id),
			"timeline entry must reference an existing post"
		);
	}
	for like in &dump.likes {
		assert!(
			post_ids.contains(&like.post_id),
			"like must reference an existing post"
		);
		assert!(
			usernames.contains(&like.username.as_str()),
			"like must reference an existing account"
		);
	}
}

#[derive(Clone, Debug)]
struct PostSpec {
	author: usize,
	text: String,
	visibility: i64,
	status: i64,
	parent: Option<usize>,
}

#[derive(Clone, Debug)]
struct Dataset {
	accounts: Vec<(String, String, i64)>,
	posts: Vec<PostSpec>,
	sessions: Vec<(usize, i64)>,
	follows: Vec<(usize, usize)>,
	timelines: Vec<usize>,
	likes: Vec<(usize, usize)>,
}

impl Arbitrary for Dataset {
	fn arbitrary(g: &mut Gen) -> Self {
		let n_accounts = 1 + usize::arbitrary(g) % 4;
		let accounts = (0..n_accounts)
			.map(|i| {
				(
					format!("user{i}"),
					format!("pass{i}"),
					i64::arbitrary(g).rem_euclid(2),
				)
			})
			.collect();
		let n_posts = usize::arbitrary(g) % 5;
		let mut posts = Vec::with_capacity(n_posts);
		for i in 0..n_posts {
			let parent = if i > 0 && bool::arbitrary(g) {
				Some(usize::arbitrary(g) % i)
			} else {
				None
			};
			posts.push(PostSpec {
				author: usize::arbitrary(g) % n_accounts,
				text: format!("post-{i}"),
				visibility: i64::arbitrary(g).rem_euclid(2),
				status: i64::arbitrary(g).rem_euclid(2),
				parent,
			});
		}
		let sessions = (0..usize::arbitrary(g) % 4)
			.map(|_| {
				(
					usize::arbitrary(g) % n_accounts,
					i64::arbitrary(g).rem_euclid(2),
				)
			})
			.collect();
		let follows = (0..usize::arbitrary(g) % 5)
			.map(|_| {
				(
					usize::arbitrary(g) % n_accounts,
					usize::arbitrary(g) % n_accounts,
				)
			})
			.collect();
		let n_timelines = if n_posts == 0 {
			0
		} else {
			usize::arbitrary(g) % n_posts
		};
		let timelines = (0..n_timelines)
			.map(|_| usize::arbitrary(g) % n_posts)
			.collect();
		// Likes reference (post position, account position); duplicates are
		// allowed and collapse on the `(post_id, username)` primary key.
		let likes = if n_posts == 0 {
			Vec::new()
		} else {
			(0..usize::arbitrary(g) % (n_posts + 1))
				.map(|_| {
					(
						usize::arbitrary(g) % n_posts,
						usize::arbitrary(g) % n_accounts,
					)
				})
				.collect()
		};
		Dataset {
			accounts,
			posts,
			sessions,
			follows,
			timelines,
			likes,
		}
	}
}

#[derive(Clone, Debug)]
struct SessionCase {
	n_sids: usize,
	used: Vec<bool>,
	revoked: Vec<bool>,
}

impl Arbitrary for SessionCase {
	fn arbitrary(g: &mut Gen) -> Self {
		let n_sids = 1 + usize::arbitrary(g) % 8;
		let used = (0..n_sids).map(|_| bool::arbitrary(g)).collect();
		let revoked = (0..n_sids).map(|_| bool::arbitrary(g)).collect();
		SessionCase {
			n_sids,
			used,
			revoked,
		}
	}
}

#[derive(Clone, Debug)]
struct EnumCase {
	vis: i32,
	status: i32,
}

impl Arbitrary for EnumCase {
	fn arbitrary(g: &mut Gen) -> Self {
		// Deliberately includes values outside {0, 1}: those must be rejected
		// by the CHECK constraints, the valid ones must round-trip.
		let pick = |g: &mut Gen| -> i32 {
			match i64::arbitrary(g).rem_euclid(6) {
				0 => -2,
				1 => -1,
				2 => 0,
				3 => 1,
				4 => 2,
				_ => 3,
			}
		};
		EnumCase {
			vis: pick(g),
			status: pick(g),
		}
	}
}

// ---------------------------------------------------------------------------
// Unit tests
// ---------------------------------------------------------------------------

#[test]
fn migrations_create_expected_tables() {
	let db = TempDb::new("tables");
	let mut conn = db.establish();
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
	assert!(names.contains(&"__diesel_schema_migrations".to_string()));
}

#[test]
fn migrations_are_reentrant() {
	let db = TempDb::new("reentrant");
	let mut conn = db.establish();
	assert_eq!(applied_migration_count(&mut conn), 3);
	// running the migrations again on the same connection is a no-op
	assert!(conn.run_pending_migrations(MIGRATIONS).unwrap().is_empty());
	assert!(!conn.has_pending_migration(MIGRATIONS).unwrap());
	drop(conn);
	// and a fresh connection to the same file starts from the migrated state
	let mut conn2 = db.establish();
	assert_eq!(applied_migration_count(&mut conn2), 3);
	assert!(conn2.run_pending_migrations(MIGRATIONS).unwrap().is_empty());
	for expected in [
		"accounts",
		"posts",
		"sessions",
		"follows",
		"timelines",
		"likes",
	] {
		assert!(table_names(&mut conn2).contains(&expected.to_string()));
	}
}

#[test]
fn restart_preserves_data() {
	let db = TempDb::new("restart");
	let mut conn = db.establish();
	insert_account(&mut conn, "alice", "secret", 0);
	insert_account(&mut conn, "bob", "pw2", 1);
	exec(
		&mut conn,
		"INSERT INTO posts (id, author, text, visibility, status, parent) VALUES (1, 'alice', 'hello', 0, 0, NULL)",
	)
	.unwrap();
	exec(
		&mut conn,
		"INSERT INTO posts (id, author, text, visibility, status, parent) VALUES (2, 'bob', 'reply', 1, 0, 1)",
	)
	.unwrap();
	exec(
		&mut conn,
		"INSERT INTO sessions (id, username, revoked) VALUES (1, 'alice', 0)",
	)
	.unwrap();
	exec(
		&mut conn,
		"INSERT INTO follows (follower, followee) VALUES ('alice', 'bob')",
	)
	.unwrap();
	exec(
		&mut conn,
		"INSERT INTO timelines (post_id, seq) VALUES (2, 1)",
	)
	.unwrap();
	exec(
		&mut conn,
		"INSERT INTO likes (post_id, username) VALUES (2, 'alice')",
	)
	.unwrap();
	let before = dump_all(&mut conn);
	drop(conn);

	let mut conn2 = db.establish();
	let after = dump_all(&mut conn2);
	assert_eq!(before, after);
	assert_eq!(applied_migration_count(&mut conn2), 3);
}

#[test]
fn account_username_is_unique() {
	let db = TempDb::new("uniq-account");
	let mut conn = db.establish();
	insert_account(&mut conn, "alice", "pw", 0);
	let err = exec(
		&mut conn,
		"INSERT INTO accounts (username, password, default_visibility) VALUES ('alice', 'other', 1)",
	);
	assert!(err.is_err(), "duplicate username must be rejected");
	assert_eq!(dump_all(&mut conn).accounts.len(), 1);
}

#[test]
fn foreign_key_violations_are_rejected() {
	let db = TempDb::new("fk");
	let mut conn = db.establish();
	insert_account(&mut conn, "alice", "pw", 0);

	assert!(
		exec(
			&mut conn,
			"INSERT INTO posts (author, text, visibility, status, parent) VALUES ('nobody', 'x', 0, 0, NULL)"
		)
		.is_err(),
		"post with unknown author must be rejected"
	);
	assert!(
		exec(
			&mut conn,
			"INSERT INTO posts (author, text, visibility, status, parent) VALUES ('alice', 'x', 0, 0, 99)"
		)
		.is_err(),
		"post with unknown parent must be rejected"
	);
	assert!(
		exec(
			&mut conn,
			"INSERT INTO sessions (username, revoked) VALUES ('nobody', 0)"
		)
		.is_err(),
		"session with unknown user must be rejected"
	);
	assert!(
		exec(
			&mut conn,
			"INSERT INTO follows (follower, followee) VALUES ('nobody', 'alice')"
		)
		.is_err(),
		"follow with unknown follower must be rejected"
	);
	assert!(
		exec(
			&mut conn,
			"INSERT INTO follows (follower, followee) VALUES ('alice', 'nobody')"
		)
		.is_err(),
		"follow with unknown followee must be rejected"
	);
	assert!(
		exec(
			&mut conn,
			"INSERT INTO timelines (post_id, seq) VALUES (99, 0)"
		)
		.is_err(),
		"timeline with unknown post must be rejected"
	);

	// valid references are accepted
	exec(
		&mut conn,
		"INSERT INTO posts (id, author, text, visibility, status, parent) VALUES (1, 'alice', 'x', 0, 0, NULL)",
	)
	.unwrap();
	exec(
		&mut conn,
		"INSERT INTO posts (id, author, text, visibility, status, parent) VALUES (2, 'alice', 'reply', 0, 0, 1)",
	)
	.unwrap();
	exec(
		&mut conn,
		"INSERT INTO sessions (username, revoked) VALUES ('alice', 0)",
	)
	.unwrap();
	exec(
		&mut conn,
		"INSERT INTO follows (follower, followee) VALUES ('alice', 'alice')",
	)
	.unwrap();
	exec(
		&mut conn,
		"INSERT INTO timelines (post_id, seq) VALUES (1, 0)",
	)
	.unwrap();

	// a like references a stored post and a registered account
	assert!(
		exec(
			&mut conn,
			"INSERT INTO likes (post_id, username) VALUES (99, 'alice')"
		)
		.is_err(),
		"like with unknown post must be rejected"
	);
	assert!(
		exec(
			&mut conn,
			"INSERT INTO likes (post_id, username) VALUES (1, 'nobody')"
		)
		.is_err(),
		"like with unknown user must be rejected"
	);
	exec(
		&mut conn,
		"INSERT INTO likes (post_id, username) VALUES (1, 'alice')",
	)
	.unwrap();
}

#[test]
fn check_constraints_are_enforced() {
	let db = TempDb::new("checks");
	let mut conn = db.establish();
	insert_account(&mut conn, "alice", "pw", 0);

	assert!(
		exec(
			&mut conn,
			"INSERT INTO posts (author, text, visibility, status, parent) VALUES ('alice', 'x', 2, 0, NULL)"
		)
		.is_err(),
		"visibility 2 must be rejected"
	);
	assert!(
		exec(
			&mut conn,
			"INSERT INTO posts (author, text, visibility, status, parent) VALUES ('alice', 'x', -1, 0, NULL)"
		)
		.is_err(),
		"negative visibility must be rejected"
	);
	assert!(
		exec(
			&mut conn,
			"INSERT INTO posts (author, text, visibility, status, parent) VALUES ('alice', 'x', 0, 2, NULL)"
		)
		.is_err(),
		"status 2 must be rejected"
	);
	assert!(
		exec(
			&mut conn,
			"INSERT INTO accounts (username, password, default_visibility) VALUES ('bob', 'pw', 2)"
		)
		.is_err(),
		"default_visibility 2 must be rejected"
	);
	assert!(
		exec(
			&mut conn,
			"INSERT INTO sessions (username, revoked) VALUES ('alice', 2)"
		)
		.is_err(),
		"revoked 2 must be rejected"
	);

	// valid enum values are accepted
	exec(
		&mut conn,
		"INSERT INTO posts (id, author, text, visibility, status, parent) VALUES (1, 'alice', 'x', 1, 1, NULL)",
	)
	.unwrap();
	assert_eq!(dump_all(&mut conn).posts.len(), 1);
}

#[test]
fn follow_primary_key_is_unique() {
	let db = TempDb::new("uniq-follow");
	let mut conn = db.establish();
	insert_account(&mut conn, "alice", "pw", 0);
	insert_account(&mut conn, "bob", "pw2", 0);
	exec(
		&mut conn,
		"INSERT INTO follows (follower, followee) VALUES ('alice', 'bob')",
	)
	.unwrap();
	let err = exec(
		&mut conn,
		"INSERT INTO follows (follower, followee) VALUES ('alice', 'bob')",
	);
	assert!(err.is_err(), "duplicate follow pair must be rejected");
	assert_eq!(dump_all(&mut conn).follows.len(), 1);
}

#[test]
fn likes_primary_key_is_unique() {
	let db = TempDb::new("uniq-likes");
	let mut conn = db.establish();
	insert_account(&mut conn, "alice", "pw", 0);
	exec(
		&mut conn,
		"INSERT INTO posts (id, author, text, visibility, status, parent) VALUES (1, 'alice', 'x', 0, 0, NULL)",
	)
	.unwrap();
	exec(
		&mut conn,
		"INSERT INTO likes (post_id, username) VALUES (1, 'alice')",
	)
	.unwrap();
	let err = exec(
		&mut conn,
		"INSERT INTO likes (post_id, username) VALUES (1, 'alice')",
	);
	assert!(err.is_err(), "duplicate like pair must be rejected");
	assert_eq!(dump_all(&mut conn).likes.len(), 1);
}

#[test]
fn timeline_primary_key_is_unique() {
	let db = TempDb::new("uniq-timeline");
	let mut conn = db.establish();
	insert_account(&mut conn, "alice", "pw", 0);
	exec(
		&mut conn,
		"INSERT INTO posts (id, author, text, visibility, status, parent) VALUES (1, 'alice', 'x', 0, 0, NULL)",
	)
	.unwrap();
	exec(
		&mut conn,
		"INSERT INTO timelines (post_id, seq) VALUES (1, 0)",
	)
	.unwrap();
	let err = exec(
		&mut conn,
		"INSERT INTO timelines (post_id, seq) VALUES (1, 1)",
	);
	assert!(err.is_err(), "duplicate timeline post_id must be rejected");
	assert_eq!(dump_all(&mut conn).timelines.len(), 1);
}

#[test]
fn revoked_session_row_is_kept() {
	let db = TempDb::new("revoked");
	let mut conn = db.establish();
	insert_account(&mut conn, "alice", "pw", 0);
	exec(
		&mut conn,
		"INSERT INTO sessions (id, username, revoked) VALUES (1, 'alice', 0)",
	)
	.unwrap();
	exec(&mut conn, "UPDATE sessions SET revoked = 1 WHERE id = 1").unwrap();
	// the row is retained with the revoked flag set: the session is revoked,
	// not unused (spec `logout` keeps the session id in use)
	assert_eq!(
		dump_all(&mut conn).sessions,
		vec![SessionRow {
			id: 1,
			username: "alice".to_string(),
			revoked: 1,
		}]
	);
}

#[test]
fn fresh_ids_are_never_reused() {
	let db = TempDb::new("fresh-ids");
	let mut conn = db.establish();
	insert_account(&mut conn, "alice", "pw", 0);
	for (id, text) in [(1, "a"), (2, "b"), (3, "c")] {
		exec(
			&mut conn,
			&format!(
				"INSERT INTO posts (id, author, text, visibility, status, parent) VALUES ({id}, 'alice', '{text}', 0, 0, NULL)"
			),
		)
		.unwrap();
	}
	// even after removing the highest id, the next generated id must not reuse
	// it (AUTOINCREMENT), so `new-pid`/`new-sid` can never collide
	exec(&mut conn, "DELETE FROM posts WHERE id = 3").unwrap();
	exec(
		&mut conn,
		"INSERT INTO posts (author, text, visibility, status, parent) VALUES ('alice', 'd', 0, 0, NULL)",
	)
	.unwrap();
	let ids: Vec<i32> = dump_all(&mut conn).posts.iter().map(|p| p.id).collect();
	assert_eq!(ids, vec![1, 2, 4]);

	exec(
		&mut conn,
		"INSERT INTO sessions (id, username, revoked) VALUES (1, 'alice', 0)",
	)
	.unwrap();
	exec(
		&mut conn,
		"INSERT INTO sessions (username, revoked) VALUES ('alice', 0)",
	)
	.unwrap();
	let sids: Vec<i32> = dump_all(&mut conn).sessions.iter().map(|s| s.id).collect();
	assert_eq!(sids, vec![1, 2]);
}

#[test]
fn roundtrip_accounts() {
	let db = TempDb::new("rt-accounts");
	let mut conn = db.establish();
	diesel::insert_into(accounts::table)
		.values((
			accounts::username.eq("alice"),
			accounts::password.eq("secret"),
			accounts::default_visibility.eq(1),
		))
		.execute(&mut conn)
		.unwrap();
	let row: (String, String, i32) = accounts::table
		.select((
			accounts::username,
			accounts::password,
			accounts::default_visibility,
		))
		.first(&mut conn)
		.unwrap();
	assert_eq!(row, ("alice".to_string(), "secret".to_string(), 1));
}

#[test]
fn roundtrip_posts() {
	let db = TempDb::new("rt-posts");
	let mut conn = db.establish();
	diesel::insert_into(accounts::table)
		.values((
			accounts::username.eq("alice"),
			accounts::password.eq("pw"),
			accounts::default_visibility.eq(0),
		))
		.execute(&mut conn)
		.unwrap();
	diesel::insert_into(posts::table)
		.values((
			posts::id.eq(1),
			posts::author.eq("alice"),
			posts::text.eq("hello"),
			posts::visibility.eq(0),
			posts::status.eq(0),
			posts::parent.eq(None::<i32>),
		))
		.execute(&mut conn)
		.unwrap();
	diesel::insert_into(posts::table)
		.values((
			posts::id.eq(2),
			posts::author.eq("alice"),
			posts::text.eq("reply"),
			posts::visibility.eq(1),
			posts::status.eq(0),
			posts::parent.eq(Some(1)),
		))
		.execute(&mut conn)
		.unwrap();
	let rows: Vec<(i32, String, String, i32, i32, Option<i32>)> = posts::table
		.select((
			posts::id,
			posts::author,
			posts::text,
			posts::visibility,
			posts::status,
			posts::parent,
		))
		.order(posts::id.asc())
		.load(&mut conn)
		.unwrap();
	assert_eq!(
		rows,
		vec![
			(1, "alice".to_string(), "hello".to_string(), 0, 0, None),
			(2, "alice".to_string(), "reply".to_string(), 1, 0, Some(1)),
		]
	);
}

#[test]
fn roundtrip_sessions() {
	let db = TempDb::new("rt-sessions");
	let mut conn = db.establish();
	diesel::insert_into(accounts::table)
		.values((
			accounts::username.eq("alice"),
			accounts::password.eq("pw"),
			accounts::default_visibility.eq(0),
		))
		.execute(&mut conn)
		.unwrap();
	diesel::insert_into(sessions::table)
		.values((
			sessions::id.eq(1),
			sessions::username.eq("alice"),
			sessions::revoked.eq(0),
		))
		.execute(&mut conn)
		.unwrap();
	diesel::insert_into(sessions::table)
		.values((
			sessions::id.eq(2),
			sessions::username.eq("alice"),
			sessions::revoked.eq(1),
		))
		.execute(&mut conn)
		.unwrap();
	let rows: Vec<(i32, String, i32)> = sessions::table
		.select((sessions::id, sessions::username, sessions::revoked))
		.order(sessions::id.asc())
		.load(&mut conn)
		.unwrap();
	assert_eq!(
		rows,
		vec![(1, "alice".to_string(), 0), (2, "alice".to_string(), 1),]
	);
}

#[test]
fn roundtrip_follows() {
	let db = TempDb::new("rt-follows");
	let mut conn = db.establish();
	for name in ["alice", "bob"] {
		diesel::insert_into(accounts::table)
			.values((
				accounts::username.eq(name),
				accounts::password.eq("pw"),
				accounts::default_visibility.eq(0),
			))
			.execute(&mut conn)
			.unwrap();
	}
	diesel::insert_into(follows::table)
		.values((follows::follower.eq("alice"), follows::followee.eq("bob")))
		.execute(&mut conn)
		.unwrap();
	let rows: Vec<(String, String)> = follows::table
		.select((follows::follower, follows::followee))
		.load(&mut conn)
		.unwrap();
	assert_eq!(rows, vec![("alice".to_string(), "bob".to_string())]);
}

#[test]
fn roundtrip_timelines() {
	let db = TempDb::new("rt-timelines");
	let mut conn = db.establish();
	diesel::insert_into(accounts::table)
		.values((
			accounts::username.eq("alice"),
			accounts::password.eq("pw"),
			accounts::default_visibility.eq(0),
		))
		.execute(&mut conn)
		.unwrap();
	diesel::insert_into(posts::table)
		.values((
			posts::id.eq(1),
			posts::author.eq("alice"),
			posts::text.eq("hello"),
			posts::visibility.eq(0),
			posts::status.eq(0),
			posts::parent.eq(None::<i32>),
		))
		.execute(&mut conn)
		.unwrap();
	diesel::insert_into(timelines::table)
		.values((timelines::post_id.eq(1), timelines::seq.eq(7)))
		.execute(&mut conn)
		.unwrap();
	let rows: Vec<(i32, i32)> = timelines::table
		.select((timelines::post_id, timelines::seq))
		.load(&mut conn)
		.unwrap();
	assert_eq!(rows, vec![(1, 7)]);
}

#[test]
fn roundtrip_likes() {
	let db = TempDb::new("rt-likes");
	let mut conn = db.establish();
	for name in ["alice", "bob"] {
		diesel::insert_into(accounts::table)
			.values((
				accounts::username.eq(name),
				accounts::password.eq("pw"),
				accounts::default_visibility.eq(0),
			))
			.execute(&mut conn)
			.unwrap();
	}
	diesel::insert_into(posts::table)
		.values((
			posts::id.eq(1),
			posts::author.eq("alice"),
			posts::text.eq("hello"),
			posts::visibility.eq(0),
			posts::status.eq(0),
			posts::parent.eq(None::<i32>),
		))
		.execute(&mut conn)
		.unwrap();
	diesel::insert_into(likes::table)
		.values((likes::post_id.eq(1), likes::username.eq("bob")))
		.execute(&mut conn)
		.unwrap();
	let rows: Vec<(i32, String)> = likes::table
		.select((likes::post_id, likes::username))
		.load(&mut conn)
		.unwrap();
	assert_eq!(rows, vec![(1, "bob".to_string())]);
}

// ---------------------------------------------------------------------------
// QuickCheck properties (each has a matching proof in ImplProofs.agda)
// ---------------------------------------------------------------------------

quickcheck! {
	/// Applying the migrations n times to a fresh database leaves the same
	/// schema and no data behind, for every n ≥ 1.
	/// Proof: `boot-dbⁿ-idem` and `boot-fresh` in ImplProofs.agda.
	fn prop_migrations_reentrant_for_all_n(n: u32) -> bool {
		let n = 1 + (n % 8) as usize;
		let db = TempDb::new("reentrant-qc");
		for _ in 0..n {
			let mut conn = db.establish();
			assert_eq!(applied_migration_count(&mut conn), 3);
		}
		let mut conn = db.establish();
		let names = table_names(&mut conn);
		for expected in ["accounts", "posts", "sessions", "follows", "timelines", "likes"] {
			assert!(names.contains(&expected.to_string()));
		}
		let dump = dump_all(&mut conn);
		dump.accounts.is_empty()
			&& dump.posts.is_empty()
			&& dump.sessions.is_empty()
			&& dump.follows.is_empty()
			&& dump.timelines.is_empty()
			&& dump.likes.is_empty()
	}

	/// Restarting from an existing database preserves every stored row.
	/// Proof: `boot-preserves-data` and `boot-db-idem` in ImplProofs.agda.
	fn prop_restart_preserves_data(ds: Dataset) -> bool {
		let db = TempDb::new("restart-qc");
		let mut conn = db.establish();
		insert_dataset(&mut conn, &ds);
		let before = dump_all(&mut conn);
		drop(conn);
		let mut conn2 = db.establish();
		let after = dump_all(&mut conn2);
		before == after
	}

	/// After inserting a dataset whose references are all satisfied, the
	/// stored state satisfies every schema invariant.
	/// Proof: `schema-invariants-preserved` in ImplProofs.agda.
	fn prop_stored_state_satisfies_invariants(ds: Dataset) -> bool {
		let db = TempDb::new("invariants-qc");
		let mut conn = db.establish();
		insert_dataset(&mut conn, &ds);
		check_invariants(&mut conn);
		true
	}

	/// Duplicate follow pairs, timeline entries, and like rows collapse to
	/// unique keys, with one stored row per distinct key.
	/// Proof: `uniq-dedup-on` in ImplProofs.agda.
	fn prop_duplicate_inserts_are_deduplicated(ds: Dataset) -> bool {
		let db = TempDb::new("dedup-qc");
		let mut conn = db.establish();
		let post_ids = insert_dataset(&mut conn, &ds);
		let dump = dump_all(&mut conn);

		let mut seen_pairs: Vec<(&str, &str)> = Vec::new();
		for follow in &dump.follows {
			let pair = (follow.follower.as_str(), follow.followee.as_str());
			if seen_pairs.contains(&pair) {
				return false;
			}
			seen_pairs.push(pair);
		}
		let mut seen_pids: Vec<i32> = Vec::new();
		for timeline in &dump.timelines {
			if seen_pids.contains(&timeline.post_id) {
				return false;
			}
			seen_pids.push(timeline.post_id);
		}
		let mut seen_likes: Vec<(i32, &str)> = Vec::new();
		for like in &dump.likes {
			let key = (like.post_id, like.username.as_str());
			if seen_likes.contains(&key) {
				return false;
			}
			seen_likes.push(key);
		}

		let distinct_follows: std::collections::BTreeSet<(&str, &str)> = ds
			.follows
			.iter()
			.map(|(f, e)| {
				(
					ds.accounts[*f].0.as_str(),
					ds.accounts[*e].0.as_str(),
				)
			})
			.collect();
		let distinct_timelines: std::collections::BTreeSet<usize> =
			ds.timelines.iter().copied().collect();
		let distinct_likes: std::collections::BTreeSet<(i32, &str)> = ds
			.likes
			.iter()
			.map(|(p, a)| (post_ids[*p], ds.accounts[*a].0.as_str()))
			.collect();
		dump.follows.len() == distinct_follows.len()
			&& dump.timelines.len() == distinct_timelines.len()
			&& dump.likes.len() == distinct_likes.len()
	}

	/// A session id is used exactly when its row is present: used ids have a
	/// row (active or revoked, never unused), unused ids have no row.
	/// Proof: `session-present⇒not-unused`, `session-not-unused⇒present`, and
	/// `session-flag-roundtrip` in ImplProofs.agda.
	fn prop_session_used_iff_present(c: SessionCase) -> bool {
		let db = TempDb::new("sessions-qc");
		let mut conn = db.establish();
		insert_account(&mut conn, "alice", "pw", 0);
		for i in 0..c.n_sids {
			if c.used[i] {
				sql_query("INSERT INTO sessions (id, username, revoked) VALUES (?, 'alice', ?)")
					.bind::<Integer, _>(i as i32 + 1)
					.bind::<Integer, _>(c.revoked[i] as i32)
					.execute(&mut conn)
					.unwrap();
			}
		}
		for i in 1..=c.n_sids {
			let rows: Vec<SessionStatusRow> =
				sql_query("SELECT username, revoked FROM sessions WHERE id = ?")
					.bind::<Integer, _>(i as i32)
					.load(&mut conn)
					.unwrap();
			if c.used[i - 1] {
				if rows.len() != 1 {
					return false;
				}
				if rows[0].revoked != c.revoked[i - 1] as i32 {
					return false;
				}
			} else if !rows.is_empty() {
				return false;
			}
		}
		true
	}

	/// Visibility and status values in {0, 1} round-trip exactly; values
	/// outside {0, 1} are rejected and store nothing.
	/// Proof: `nat→vis?-vis→nat`, `vis→nat-injective`,
	/// `nat→vis?-decodes-only-0-1`, `nat→status?-status→nat`,
	/// `status→nat-injective`, and `nat→status?-decodes-only-0-1`
	/// in ImplProofs.agda.
	fn prop_enum_values_roundtrip_or_reject(c: EnumCase) -> bool {
		let db = TempDb::new("enum-qc");
		let mut conn = db.establish();
		insert_account(&mut conn, "alice", "pw", 0);
		let valid = (0..=1).contains(&c.vis) && (0..=1).contains(&c.status);
		let result = sql_query(
			"INSERT INTO posts (id, author, text, visibility, status, parent) VALUES (1, 'alice', 'x', ?, ?, NULL)",
		)
		.bind::<Integer, _>(c.vis)
		.bind::<Integer, _>(c.status)
		.execute(&mut conn);
		if valid {
			result.unwrap();
			let dump = dump_all(&mut conn);
			dump.posts.len() == 1
				&& dump.posts[0].visibility == c.vis
				&& dump.posts[0].status == c.status
		} else {
			result.is_err() && dump_all(&mut conn).posts.is_empty()
		}
	}
}
