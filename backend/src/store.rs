//! SQLite persistence for the world, so the program is reentrant: it starts
//! from an existing database when there is one and creates a fresh one
//! otherwise.
//!
//! The schema keeps one row per account, session, post, like and follow
//! edge.  Derived structures (`newest-first`, a post's `replies`) are not
//! stored; they are recomputed from the post table on load, which is sound
//! because post ids are assigned monotonically (see `crate::model`).
//!
//! The world held in RAM is the cache of this database: [`load`] reads it at
//! startup and [`save_delta`] writes only the rows a mutation actually
//! changed, so a request never rewrites the whole database.  The invariant
//! "database ≡ world" is kept by writing the delta of every committed
//! mutation before its response is served (see `crate::api`), and by leaving
//! both untouched when a write fails.
use std::fmt;

use diesel::connection::SimpleConnection;
use diesel::prelude::*;
use diesel::sql_types::{BigInt, Nullable, Text};
use diesel::sqlite::SqliteConnection;

use crate::model::{
	Account, Post, PostId, PostStatus, SessionId, SessionStatus, Visibility, World,
};

const SCHEMA: &str = "
CREATE TABLE IF NOT EXISTS accounts (
	username TEXT PRIMARY KEY NOT NULL,
	password TEXT NOT NULL,
	default_visibility TEXT NOT NULL
);
CREATE TABLE IF NOT EXISTS sessions (
	id INTEGER PRIMARY KEY NOT NULL,
	status TEXT NOT NULL,
	username TEXT
);
CREATE TABLE IF NOT EXISTS posts (
	id INTEGER PRIMARY KEY NOT NULL,
	author TEXT NOT NULL,
	text TEXT NOT NULL,
	visibility TEXT NOT NULL,
	status TEXT NOT NULL,
	parent INTEGER
);
CREATE TABLE IF NOT EXISTS likes (
	post_id INTEGER NOT NULL,
	username TEXT NOT NULL
);
CREATE TABLE IF NOT EXISTS follows (
	follower TEXT NOT NULL,
	followee TEXT NOT NULL,
	PRIMARY KEY (follower, followee)
);
CREATE TABLE IF NOT EXISTS meta (
	key TEXT PRIMARY KEY NOT NULL,
	value INTEGER NOT NULL
);
";

#[derive(Debug)]
pub enum StoreError {
	Db(diesel::result::Error),
	Connect(String),
	Corrupt(String),
}

impl fmt::Display for StoreError {
	fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
		match self {
			StoreError::Db(e) => write!(f, "database error: {e}"),
			StoreError::Connect(e) => write!(f, "cannot connect: {e}"),
			StoreError::Corrupt(what) => write!(f, "corrupt database: {what}"),
		}
	}
}

impl std::error::Error for StoreError {}

impl From<diesel::result::Error> for StoreError {
	fn from(e: diesel::result::Error) -> Self {
		StoreError::Db(e)
	}
}

pub type StoreResult<T> = Result<T, StoreError>;

fn visibility_to_str(v: Visibility) -> &'static str {
	match v {
		Visibility::Everyone => "everyone",
		Visibility::FollowersOnly => "followers-only",
	}
}

fn visibility_from_str(s: &str) -> StoreResult<Visibility> {
	match s {
		"everyone" => Ok(Visibility::Everyone),
		"followers-only" => Ok(Visibility::FollowersOnly),
		other => Err(StoreError::Corrupt(format!("unknown visibility {other:?}"))),
	}
}

fn status_to_str(s: PostStatus) -> &'static str {
	match s {
		PostStatus::Live => "live",
		PostStatus::Deleted => "deleted",
	}
}

fn status_from_str(s: &str) -> StoreResult<PostStatus> {
	match s {
		"live" => Ok(PostStatus::Live),
		"deleted" => Ok(PostStatus::Deleted),
		other => Err(StoreError::Corrupt(format!("unknown status {other:?}"))),
	}
}

/// Open (creating the file if needed) the database at `path` and make sure
/// the schema exists.
pub fn open(path: &std::path::Path) -> StoreResult<SqliteConnection> {
	// Diesel rewrites a leading `sqlite://` into a `file:` URI, which SQLite
	// accepts for both absolute (`sqlite:///tmp/db`) and relative (`sqlite:db`)
	// paths; a bare `sqlite:/tmp/db` is parsed as an unknown URI scheme and fails.
	let url = format!("sqlite://{}", path.display());
	let mut conn =
		SqliteConnection::establish(&url).map_err(|e| StoreError::Connect(e.to_string()))?;
	conn.batch_execute(SCHEMA)?;
	Ok(conn)
}

/// Write only the changes between `before` and `after` to the database, in
/// one transaction.  This is the write path of every mutation: the world in
/// RAM is the cache of the database, so a mutation persists just the rows
/// that actually changed (and nothing at all when nothing changed).
pub fn save_delta(before: &World, after: &World, conn: &mut SqliteConnection) -> StoreResult<()> {
	conn.transaction(|conn| {
		// Accounts: insert or replace changed rows, delete removed ones.
		for (username, account) in &after.accounts {
			match before.accounts.get(username) {
				Some(old) if old == account => {}
				_ => {
					delete_account(conn, username)?;
					insert_account(conn, username, account)?;
				}
			}
		}
		for username in before.accounts.keys() {
			if !after.accounts.contains_key(username) {
				delete_account(conn, username)?;
			}
		}

		// Sessions: insert or replace changed rows, delete removed ones.
		for (sid, status) in &after.sessions {
			match before.sessions.get(sid) {
				Some(old) if old == status => {}
				_ => {
					delete_session(conn, *sid)?;
					insert_session(conn, *sid, status)?;
				}
			}
		}
		for sid in before.sessions.keys() {
			if !after.sessions.contains_key(sid) {
				delete_session(conn, *sid)?;
			}
		}

		// Posts: the row is rewritten only when a field other than the like
		// list changed; the like rows are rewritten separately below.
		for (pid, post) in &after.posts {
			match before.posts.get(pid) {
				Some(old) if post_core_eq(old, post) => {}
				_ => {
					delete_post(conn, *pid)?;
					insert_post(conn, *pid, post)?;
				}
			}
		}
		for pid in before.posts.keys() {
			if !after.posts.contains_key(pid) {
				delete_post(conn, *pid)?;
				delete_likes(conn, *pid)?;
			}
		}

		// Likes: rewrite the like rows of every post whose like list changed.
		for (pid, post) in &after.posts {
			let old_likes = before.posts.get(pid).map(|old| &old.likes);
			if old_likes != Some(&post.likes) {
				delete_likes(conn, *pid)?;
				for user in &post.likes {
					insert_like(conn, *pid, user)?;
				}
			}
		}

		// Follows: insert added edges, delete removed ones.
		for (follower, followee) in &after.follows {
			if !before
				.follows
				.contains(&(follower.clone(), followee.clone()))
			{
				diesel::sql_query("INSERT INTO follows (follower, followee) VALUES (?, ?)")
					.bind::<Text, _>(follower.as_str())
					.bind::<Text, _>(followee.as_str())
					.execute(conn)?;
			}
		}
		for (follower, followee) in &before.follows {
			if !after
				.follows
				.contains(&(follower.clone(), followee.clone()))
			{
				diesel::sql_query("DELETE FROM follows WHERE follower = ? AND followee = ?")
					.bind::<Text, _>(follower.as_str())
					.bind::<Text, _>(followee.as_str())
					.execute(conn)?;
			}
		}

		// Meta: the id counters.
		if before.next_post_id != after.next_post_id {
			set_meta(conn, "next_post_id", after.next_post_id)?;
		}
		if before.next_session_id != after.next_session_id {
			set_meta(conn, "next_session_id", after.next_session_id)?;
		}
		Ok(())
	})
}

/// Whether two posts differ only in their like list — the only field that
/// `like`/`unlike` change, so the post row itself need not be rewritten.
fn post_core_eq(a: &Post, b: &Post) -> bool {
	a.author == b.author
		&& a.text == b.text
		&& a.visibility == b.visibility
		&& a.status == b.status
		&& a.parent == b.parent
}

fn delete_account(conn: &mut SqliteConnection, username: &str) -> StoreResult<()> {
	diesel::sql_query("DELETE FROM accounts WHERE username = ?")
		.bind::<Text, _>(username)
		.execute(conn)?;
	Ok(())
}

fn insert_account(
	conn: &mut SqliteConnection,
	username: &str,
	account: &Account,
) -> StoreResult<()> {
	diesel::sql_query(
		"INSERT INTO accounts (username, password, default_visibility) VALUES (?, ?, ?)",
	)
	.bind::<Text, _>(username)
	.bind::<Text, _>(account.password.as_str())
	.bind::<Text, _>(visibility_to_str(account.default_visibility))
	.execute(conn)?;
	Ok(())
}

fn delete_session(conn: &mut SqliteConnection, sid: SessionId) -> StoreResult<()> {
	diesel::sql_query("DELETE FROM sessions WHERE id = ?")
		.bind::<BigInt, _>(sid as i64)
		.execute(conn)?;
	Ok(())
}

fn insert_session(
	conn: &mut SqliteConnection,
	sid: SessionId,
	status: &SessionStatus,
) -> StoreResult<()> {
	match status {
		SessionStatus::Active(user) => {
			diesel::sql_query("INSERT INTO sessions (id, status, username) VALUES (?, ?, ?)")
				.bind::<BigInt, _>(sid as i64)
				.bind::<Text, _>("active")
				.bind::<Text, _>(user.as_str())
				.execute(conn)?
		}
		SessionStatus::Revoked => {
			diesel::sql_query("INSERT INTO sessions (id, status, username) VALUES (?, ?, NULL)")
				.bind::<BigInt, _>(sid as i64)
				.bind::<Text, _>("revoked")
				.execute(conn)?
		}
	};
	Ok(())
}

fn delete_post(conn: &mut SqliteConnection, pid: PostId) -> StoreResult<()> {
	diesel::sql_query("DELETE FROM posts WHERE id = ?")
		.bind::<BigInt, _>(pid as i64)
		.execute(conn)?;
	Ok(())
}

fn insert_post(conn: &mut SqliteConnection, pid: PostId, post: &Post) -> StoreResult<()> {
	diesel::sql_query(
		"INSERT INTO posts (id, author, text, visibility, status, parent) \
 		 VALUES (?, ?, ?, ?, ?, ?)",
	)
	.bind::<BigInt, _>(pid as i64)
	.bind::<Text, _>(post.author.as_str())
	.bind::<Text, _>(post.text.as_str())
	.bind::<Text, _>(visibility_to_str(post.visibility))
	.bind::<Text, _>(status_to_str(post.status))
	.bind::<Nullable<BigInt>, _>(post.parent.map(|p| p as i64))
	.execute(conn)?;
	Ok(())
}

fn delete_likes(conn: &mut SqliteConnection, pid: PostId) -> StoreResult<()> {
	diesel::sql_query("DELETE FROM likes WHERE post_id = ?")
		.bind::<BigInt, _>(pid as i64)
		.execute(conn)?;
	Ok(())
}

fn insert_like(conn: &mut SqliteConnection, pid: PostId, user: &str) -> StoreResult<()> {
	diesel::sql_query("INSERT INTO likes (post_id, username) VALUES (?, ?)")
		.bind::<BigInt, _>(pid as i64)
		.bind::<Text, _>(user)
		.execute(conn)?;
	Ok(())
}

fn set_meta(conn: &mut SqliteConnection, key: &str, value: u64) -> StoreResult<()> {
	diesel::sql_query("INSERT OR REPLACE INTO meta (key, value) VALUES (?, ?)")
		.bind::<Text, _>(key)
		.bind::<BigInt, _>(value as i64)
		.execute(conn)?;
	Ok(())
}

// Row types for `QueryableByName` loading of raw SQL queries.
#[derive(diesel_derives::QueryableByName)]
struct AccountRow {
	#[diesel(sql_type = diesel::sql_types::VarChar)]
	#[diesel(column_name = "username")]
	username: String,
	#[diesel(sql_type = diesel::sql_types::VarChar)]
	#[diesel(column_name = "password")]
	password: String,
	#[diesel(sql_type = diesel::sql_types::VarChar)]
	#[diesel(column_name = "default_visibility")]
	default_visibility: String,
}

#[derive(diesel_derives::QueryableByName)]
struct SessionRow {
	#[diesel(sql_type = diesel::sql_types::BigInt)]
	#[diesel(column_name = "id")]
	id: i64,
	#[diesel(sql_type = diesel::sql_types::VarChar)]
	#[diesel(column_name = "status")]
	status: String,
	#[diesel(sql_type = diesel::sql_types::Nullable<diesel::sql_types::VarChar>)]
	#[diesel(column_name = "username")]
	username: Option<String>,
}

#[derive(diesel_derives::QueryableByName)]
struct PostRow {
	#[diesel(sql_type = diesel::sql_types::BigInt)]
	#[diesel(column_name = "id")]
	id: i64,
	#[diesel(sql_type = diesel::sql_types::VarChar)]
	#[diesel(column_name = "author")]
	author: String,
	#[diesel(sql_type = diesel::sql_types::VarChar)]
	#[diesel(column_name = "text")]
	text: String,
	#[diesel(sql_type = diesel::sql_types::VarChar)]
	#[diesel(column_name = "visibility")]
	visibility: String,
	#[diesel(sql_type = diesel::sql_types::VarChar)]
	#[diesel(column_name = "status")]
	status: String,
	#[diesel(sql_type = diesel::sql_types::Nullable<diesel::sql_types::BigInt>)]
	#[diesel(column_name = "parent")]
	parent: Option<i64>,
}

#[derive(diesel_derives::QueryableByName)]
struct LikeRow {
	#[diesel(sql_type = diesel::sql_types::BigInt)]
	#[diesel(column_name = "post_id")]
	post_id: i64,
	#[diesel(sql_type = diesel::sql_types::VarChar)]
	#[diesel(column_name = "username")]
	username: String,
}

#[derive(diesel_derives::QueryableByName)]
struct FollowRow {
	#[diesel(sql_type = diesel::sql_types::VarChar)]
	#[diesel(column_name = "follower")]
	follower: String,
	#[diesel(sql_type = diesel::sql_types::VarChar)]
	#[diesel(column_name = "followee")]
	followee: String,
}

#[derive(diesel_derives::QueryableByName)]
struct MetaRow {
	#[diesel(sql_type = diesel::sql_types::VarChar)]
	#[diesel(column_name = "key")]
	key: String,
	#[diesel(sql_type = diesel::sql_types::BigInt)]
	#[diesel(column_name = "value")]
	value: i64,
}

/// Load the world from the database.  Id counters come from the `meta` table,
/// falling back to one past the largest id present.
pub fn load(conn: &mut SqliteConnection) -> StoreResult<World> {
	let accounts: Vec<AccountRow> =
		diesel::sql_query("SELECT username, password, default_visibility FROM accounts")
			.load(conn)?;
	let sessions: Vec<SessionRow> =
		diesel::sql_query("SELECT id, status, username FROM sessions").load(conn)?;
	let posts: Vec<PostRow> =
		diesel::sql_query("SELECT id, author, text, visibility, status, parent FROM posts")
			.load(conn)?;
	let likes: Vec<LikeRow> =
		diesel::sql_query("SELECT post_id, username FROM likes").load(conn)?;
	let follows: Vec<FollowRow> =
		diesel::sql_query("SELECT follower, followee FROM follows").load(conn)?;
	let meta: Vec<MetaRow> = diesel::sql_query("SELECT key, value FROM meta").load(conn)?;

	let mut world = World::default();

	for row in accounts {
		world.accounts.insert(
			row.username,
			Account {
				password: row.password,
				default_visibility: visibility_from_str(&row.default_visibility)?,
			},
		);
	}

	for row in sessions {
		let status = match row.status.as_str() {
			"active" => SessionStatus::Active(
				row.username
					.ok_or_else(|| StoreError::Corrupt("active session without a user".into()))?,
			),
			"revoked" => SessionStatus::Revoked,
			other => {
				return Err(StoreError::Corrupt(format!(
					"unknown session status {other:?}"
				)));
			}
		};
		world.sessions.insert(row.id as u64, status);
	}

	for row in posts {
		world.posts.insert(
			row.id as u64,
			Post {
				author: row.author,
				text: row.text,
				visibility: visibility_from_str(&row.visibility)?,
				status: status_from_str(&row.status)?,
				likes: Vec::new(),
				parent: row.parent.map(|p| p as u64),
			},
		);
	}

	for row in likes {
		if let Some(post) = world.posts.get_mut(&(row.post_id as u64)) {
			post.likes.push(row.username);
		}
	}

	for row in follows {
		world.follows.insert((row.follower, row.followee));
	}

	let mut next_post_id: i64 = 1;
	let mut next_session_id: i64 = 1;
	for row in &meta {
		match row.key.as_str() {
			"next_post_id" => next_post_id = row.value,
			"next_session_id" => next_session_id = row.value,
			_ => {}
		}
	}
	if let Some(largest) = world.posts.keys().max() {
		next_post_id = next_post_id.max(*largest as i64 + 1);
	}
	if let Some(largest) = world.sessions.keys().max() {
		next_session_id = next_session_id.max(*largest as i64 + 1);
	}
	world.next_post_id = next_post_id.max(1) as u64;
	world.next_session_id = next_session_id.max(1) as u64;

	Ok(world)
}
