//! SQLite persistence for [`World`].
//!
//! The schema already exists in databases written by earlier versions of the
//! program, so startup only uses `CREATE TABLE IF NOT EXISTS` and never drops
//! or rewrites tables up front.  Every mutation is saved in one transaction.

use diesel::connection::SimpleConnection;
use diesel::prelude::*;
use diesel::sql_types::{BigInt, Nullable, Text};
use diesel::sqlite::SqliteConnection;
use diesel::{QueryableByName, RunQueryDsl};

use crate::model::{
	Account, Command, CommandResult, Post, PostStatus, SessionStatus, Visibility, World,
};

pub struct Store {
	conn: SqliteConnection,
	world: World,
}

#[derive(QueryableByName)]
struct AccountRow {
	#[diesel(sql_type = Text)]
	username: String,
	#[diesel(sql_type = Text)]
	password: String,
	#[diesel(sql_type = Text)]
	default_visibility: String,
}

#[derive(QueryableByName)]
struct SessionRow {
	#[diesel(sql_type = BigInt)]
	id: i64,
	#[diesel(sql_type = Text)]
	username: String,
	#[diesel(sql_type = Text)]
	status: String,
}

#[derive(QueryableByName)]
struct PostRow {
	#[diesel(sql_type = BigInt)]
	id: i64,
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

#[derive(QueryableByName)]
struct LikeRow {
	#[diesel(sql_type = BigInt)]
	post_id: i64,
	#[diesel(sql_type = Text)]
	username: String,
}

#[derive(QueryableByName)]
struct FollowRow {
	#[diesel(sql_type = Text)]
	follower: String,
	#[diesel(sql_type = Text)]
	followee: String,
}

fn schema_sql() -> &'static str {
	r#"
	CREATE TABLE IF NOT EXISTS accounts (
		username           TEXT NOT NULL PRIMARY KEY,
		password           TEXT NOT NULL,
		default_visibility TEXT NOT NULL DEFAULT 'everyone'
		                           CHECK (default_visibility IN ('everyone', 'followers-only'))
	);
	CREATE TABLE IF NOT EXISTS posts (
		id         INTEGER PRIMARY KEY AUTOINCREMENT,
		author     TEXT NOT NULL,
		text       TEXT NOT NULL,
		visibility TEXT NOT NULL CHECK (visibility IN ('everyone', 'followers-only')),
		status     TEXT NOT NULL CHECK (status IN ('live', 'deleted')),
		parent_id  INTEGER REFERENCES posts(id),
		CHECK (parent_id IS NULL OR parent_id <> id)
	);
	CREATE TABLE IF NOT EXISTS likes (
		post_id  INTEGER NOT NULL REFERENCES posts(id),
		username TEXT NOT NULL,
		PRIMARY KEY (post_id, username)
	);
	CREATE TABLE IF NOT EXISTS follows (
		follower TEXT NOT NULL,
		followee TEXT NOT NULL,
		PRIMARY KEY (follower, followee)
	);
	CREATE TABLE IF NOT EXISTS sessions (
		id       INTEGER PRIMARY KEY AUTOINCREMENT,
		username TEXT NOT NULL,
		status   TEXT NOT NULL CHECK (status IN ('active', 'revoked'))
	);
	CREATE INDEX IF NOT EXISTS idx_posts_author ON posts(author);
	CREATE INDEX IF NOT EXISTS idx_posts_parent ON posts(parent_id);
	CREATE INDEX IF NOT EXISTS idx_posts_status ON posts(status, visibility);
	CREATE INDEX IF NOT EXISTS idx_likes_username ON likes(username);
	CREATE INDEX IF NOT EXISTS idx_sessions_status ON sessions(status);
	"#
}

fn visibility_from_str(value: &str) -> Result<Visibility, String> {
	match value {
		"everyone" => Ok(Visibility::Everyone),
		"followers-only" => Ok(Visibility::FollowersOnly),
		other => Err(format!("unknown visibility in database: {other}")),
	}
}

fn visibility_to_str(value: Visibility) -> &'static str {
	match value {
		Visibility::Everyone => "everyone",
		Visibility::FollowersOnly => "followers-only",
	}
}

fn status_from_str(value: &str) -> Result<PostStatus, String> {
	match value {
		"live" => Ok(PostStatus::Live),
		"deleted" => Ok(PostStatus::Deleted),
		other => Err(format!("unknown post status in database: {other}")),
	}
}

fn status_to_str(value: PostStatus) -> &'static str {
	match value {
		PostStatus::Live => "live",
		PostStatus::Deleted => "deleted",
	}
}

fn id_from_i64(id: i64) -> Result<u64, String> {
	u64::try_from(id).map_err(|_| format!("negative id in database: {id}"))
}

fn id_to_i64(id: u64) -> Result<i64, String> {
	i64::try_from(id).map_err(|_| format!("id is too large: {id}"))
}

impl Store {
	pub fn open(path: &str) -> Result<Self, String> {
		let mut conn = SqliteConnection::establish(path)
			.map_err(|error| format!("could not open database {path}: {error}"))?;
		conn.batch_execute(schema_sql())
			.map_err(|error| format!("could not initialize schema: {error}"))?;
		let world = load_world(&mut conn)?;
		Ok(Self { conn, world })
	}

	pub fn world(&self) -> &World {
		&self.world
	}

	pub fn apply(&mut self, command: Command) -> Result<CommandResult, String> {
		let mut candidate = self.world.clone();
		let result = candidate.apply(command);
		if candidate != self.world {
			save_world(&mut self.conn, &candidate)?;
			self.world = candidate;
		}
		Ok(result)
	}
}

fn load_world(conn: &mut SqliteConnection) -> Result<World, String> {
	let mut world = World::default();

	let accounts: Vec<AccountRow> =
		diesel::sql_query("SELECT username, password, default_visibility FROM accounts")
			.load(conn)
			.map_err(|error| format!("could not load accounts: {error}"))?;
	for row in accounts {
		world.accounts.insert(
			row.username,
			Account {
				password: row.password,
				default_visibility: visibility_from_str(&row.default_visibility)?,
			},
		);
	}

	let sessions: Vec<SessionRow> = diesel::sql_query("SELECT id, username, status FROM sessions")
		.load(conn)
		.map_err(|error| format!("could not load sessions: {error}"))?;
	for row in sessions {
		let id = id_from_i64(row.id)?;
		let status = match row.status.as_str() {
			"active" => SessionStatus::Active(row.username),
			"revoked" => SessionStatus::Revoked,
			other => return Err(format!("unknown session status in database: {other}")),
		};
		world.sessions.insert(id, status);
	}

	let posts: Vec<PostRow> = diesel::sql_query(
		"SELECT id, author, text, visibility, status, parent_id FROM posts ORDER BY id",
	)
	.load(conn)
	.map_err(|error| format!("could not load posts: {error}"))?;
	let mut parent_links: Vec<(u64, u64)> = Vec::new();
	for row in posts {
		let id = id_from_i64(row.id)?;
		let parent = row.parent_id.map(id_from_i64).transpose()?;
		if let Some(parent_id) = parent {
			parent_links.push((id, parent_id));
		}
		world.posts.insert(
			id,
			Post {
				author: row.author,
				text: row.text,
				visibility: visibility_from_str(&row.visibility)?,
				status: status_from_str(&row.status)?,
				likes: Vec::new(),
				replies: Vec::new(),
				parent,
			},
		);
	}
	// Newer replies are prepended to `Post.replies`; ids are monotonically
	// increasing, so iterating upwards and inserting at the front reproduces
	// the newest-first list.
	for (child, parent) in parent_links {
		if let Some(parent_post) = world.posts.get_mut(&parent) {
			parent_post.replies.insert(0, child);
		}
	}

	let likes: Vec<LikeRow> =
		diesel::sql_query("SELECT post_id, username FROM likes ORDER BY post_id, username")
			.load(conn)
			.map_err(|error| format!("could not load likes: {error}"))?;
	for row in likes {
		let post_id = id_from_i64(row.post_id)?;
		if let Some(post) = world.posts.get_mut(&post_id) {
			post.likes.push(row.username);
		}
	}

	let follows: Vec<FollowRow> = diesel::sql_query("SELECT follower, followee FROM follows")
		.load(conn)
		.map_err(|error| format!("could not load follows: {error}"))?;
	for row in follows {
		world.follows.insert((row.follower, row.followee));
	}

	world.newest_first = world.posts.keys().rev().copied().collect();
	Ok(world)
}

fn save_world(conn: &mut SqliteConnection, world: &World) -> Result<(), String> {
	conn.transaction::<(), diesel::result::Error, _>(|conn| {
		diesel::sql_query("DELETE FROM likes").execute(conn)?;
		diesel::sql_query("DELETE FROM posts").execute(conn)?;
		diesel::sql_query("DELETE FROM follows").execute(conn)?;
		diesel::sql_query("DELETE FROM sessions").execute(conn)?;
		diesel::sql_query("DELETE FROM accounts").execute(conn)?;

		for (username, account) in &world.accounts {
			diesel::sql_query(
				"INSERT INTO accounts (username, password, default_visibility) VALUES (?, ?, ?)",
			)
			.bind::<Text, _>(username)
			.bind::<Text, _>(&account.password)
			.bind::<Text, _>(visibility_to_str(account.default_visibility))
			.execute(conn)?;
		}

		for (id, status) in &world.sessions {
			let (username, status_text) = match status {
				SessionStatus::Active(username) => (username.as_str(), "active"),
				SessionStatus::Revoked => ("", "revoked"),
				SessionStatus::Unused => continue,
			};
			diesel::sql_query("INSERT INTO sessions (id, username, status) VALUES (?, ?, ?)")
				.bind::<BigInt, _>(
					id_to_i64(*id).map_err(|_| diesel::result::Error::RollbackTransaction)?,
				)
				.bind::<Text, _>(username)
				.bind::<Text, _>(status_text)
				.execute(conn)?;
		}

		for (id, post) in &world.posts {
			let post_id = id_to_i64(*id).map_err(|_| diesel::result::Error::RollbackTransaction)?;
			let parent_id = post
				.parent
				.map(id_to_i64)
				.transpose()
				.map_err(|_| diesel::result::Error::RollbackTransaction)?;
			diesel::sql_query(
				"INSERT INTO posts (id, author, text, visibility, status, parent_id) \
				 VALUES (?, ?, ?, ?, ?, ?)",
			)
			.bind::<BigInt, _>(post_id)
			.bind::<Text, _>(&post.author)
			.bind::<Text, _>(&post.text)
			.bind::<Text, _>(visibility_to_str(post.visibility))
			.bind::<Text, _>(status_to_str(post.status))
			.bind::<Nullable<BigInt>, _>(parent_id)
			.execute(conn)?;

			for username in &post.likes {
				diesel::sql_query("INSERT INTO likes (post_id, username) VALUES (?, ?)")
					.bind::<BigInt, _>(post_id)
					.bind::<Text, _>(username)
					.execute(conn)?;
			}
		}

		for (follower, followee) in &world.follows {
			diesel::sql_query("INSERT INTO follows (follower, followee) VALUES (?, ?)")
				.bind::<Text, _>(follower)
				.bind::<Text, _>(followee)
				.execute(conn)?;
		}
		Ok(())
	})
	.map_err(|error| format!("could not save database: {error}"))
}
