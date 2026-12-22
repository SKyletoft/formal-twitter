//! The `World` record of `spec/Twitter.agda` (`World : Set₁`, the state type
//! of the `Step` relation) as read accessors over the stored tables.
//!
//! | spec field          | accessor                      | table(s)      |
//! | ------------------- | ----------------------------- | ------------- |
//! | `account-at`        | [`World::account_at`]         | `accounts`    |
//! | `session-at`        | [`World::session_at`]         | `sessions`    |
//! | `post-at`           | [`World::post_at`]            | `posts`       |
//! | `follows`           | [`World::follows`]            | `follows`     |
//! | `Post.likes`        | [`World::likes`]              | `likes`       |
//! | `newest-first`      | [`World::newest_first`]       | `timelines`   |
//! | `used-post-ids`     | [`World::used_post_ids`]      | `posts`       |
//! | `used-session-ids`  | [`World::used_session_ids`]   | `sessions`    |
//!
//! Design notes, each tied to a spec field:
//!
//! * `post-at` returns the tombstone of a deleted post. `delete-post` keeps
//!   the row and only flips `status` to `deleted`, and `only-used-pids`
//!   requires `post-at pid ≢ nothing` for every used id, so a deleted post is
//!   still `some`. Whether the reader may *see* it is `can-read-post`'s job.
//! * `session-at` answers `unused` for an id without a row: a row exists
//!   exactly for a used id (`only-used-sids`), and `logout` keeps the row with
//!   `revoked` set, so a revoked session is used, never unused again.
//! * `post-at` derives `replies` from `posts.parent`, newest first
//!   (`successful-reply` prepends `pid ∷ preplies`, and ids are handed out in
//!   publication order, so descending id is the spec's order). A child can
//!   only reference an already existing post (foreign key), so a child is
//!   never its own parent; `no-duplicate-replies` is proved as
//!   `s-replies-desc-uniq` in `ImplProofs.agda` and checked by
//!   `prop_post_at_lists_its_replies`.
//! * `Post.likes` lists the likers of a post ascending by username, a
//!   deterministic total order (the spec's `no-duplicate-likes` is order-free;
//!   `return-post` only counts them). The `(post_id, username)` primary key
//!   gives `no-duplicate-likes`, and `like-post` has no `user ∉ likes`
//!   precondition, so a repeated like collapses idempotently.
//! * `follows` is total (`Bool`), mirroring `World.follows` as a relation
//!   updated by `add-follower`/`remove-follower`; the `(follower, followee)`
//!   primary key makes it a set, so duplicate `follow` commands collapse.
//! * `newest-first` is `timelines` ordered by `seq` descending, ties broken
//!   by ascending `post_id` so the order is total; the `post_id` primary key
//!   gives `no-duplicate-posts`.
//! * `used-post-ids`/`used-session-ids` list the stored ids in ascending id
//!   order. Ids come from `AUTOINCREMENT` (`new-pid`/`new-sid`), so the row
//!   order is the id order and no id is ever reused.
//!
//! Every accessor is a pure read: nothing is written, so calling them cannot
//! disturb the reentrancy [`crate::db`] guarantees.

use diesel::{
	backend::Backend, deserialize, deserialize::FromSql, prelude::*, sql_types::Integer,
	sqlite::SqliteConnection,
};

use crate::schema::{accounts, follows, likes, posts, sessions, timelines};

/// `spec/Twitter.agda` `Visibility`: `everyone` or `followers-only`.
/// Stored as `0`/`1` with `CHECK (… IN (0, 1))`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Visibility {
	Everyone = 0,
	FollowersOnly = 1,
}

/// `spec/Twitter.agda` `PostStatus`: `live` or `deleted`. Stored as `0`/`1`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PostStatus {
	Live = 0,
	Deleted = 1,
}

/// `spec/Twitter.agda` `Account`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Account {
	pub password: String,
	pub default_visibility: Visibility,
}

/// `spec/Twitter.agda` `Post`. `likes` lists the likers ascending by
/// username; `replies` is derived from `posts.parent`, newest first
/// (descending id), the order `successful-reply` builds them in.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Post {
	pub author: String,
	pub text: String,
	pub visibility: Visibility,
	pub status: PostStatus,
	pub likes: Vec<String>,
	pub replies: Vec<i32>,
	pub parent: Option<i32>,
}

/// `spec/Twitter.agda` `SessionStatus`: `unused`, `active username`, or
/// `revoked`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum SessionStatus {
	Unused,
	Active(String),
	Revoked,
}

/// A stored flag (`CHECK (… IN (0, 1))`) is only ever 0 or 1. Anything else
/// means the database was corrupted behind our back, which must fail loudly
/// instead of silently mistyping the state.
fn unstored_flag(n: i32) -> Box<dyn std::error::Error + Send + Sync> {
	format!("stored flag {n} is outside {{0, 1}}, which the schema CHECK constraints forbid").into()
}

/// The `revoked` flag of a session row: `false` is an active session, `true`
/// is a revoked one.
fn decode_flag(n: i32) -> deserialize::Result<bool> {
	match n {
		0 => Ok(false),
		1 => Ok(true),
		_ => Err(unstored_flag(n)),
	}
}

impl<DB> FromSql<Integer, DB> for Visibility
where
	DB: Backend,
	i32: FromSql<Integer, DB>,
{
	fn from_sql(bytes: DB::RawValue<'_>) -> deserialize::Result<Self> {
		match i32::from_sql(bytes)? {
			0 => Ok(Self::Everyone),
			1 => Ok(Self::FollowersOnly),
			n => Err(unstored_flag(n)),
		}
	}
}

impl<DB> FromSql<Integer, DB> for PostStatus
where
	DB: Backend,
	i32: FromSql<Integer, DB>,
{
	fn from_sql(bytes: DB::RawValue<'_>) -> deserialize::Result<Self> {
		match i32::from_sql(bytes)? {
			0 => Ok(Self::Live),
			1 => Ok(Self::Deleted),
			n => Err(unstored_flag(n)),
		}
	}
}

/// The stored integer *is* the value: no row reconstruction needed.
impl<DB> Queryable<Integer, DB> for Visibility
where
	DB: Backend,
	Self: FromSql<Integer, DB>,
{
	type Row = Self;

	fn build(row: Self) -> deserialize::Result<Self> {
		Ok(row)
	}
}

impl<DB> Queryable<Integer, DB> for PostStatus
where
	DB: Backend,
	Self: FromSql<Integer, DB>,
{
	type Row = Self;

	fn build(row: Self) -> deserialize::Result<Self> {
		Ok(row)
	}
}

/// Read-only view of the stored `World`.
///
/// The connection is borrowed, not owned, so the same [`SqliteConnection`]
/// stays available to the rest of the program (Rocket manages it behind a
/// mutex); the accessors take `&mut self` because Diesel queries need a
/// mutable connection.
pub struct World<'c> {
	conn: &'c mut SqliteConnection,
}

impl<'c> World<'c> {
	pub fn new(conn: &'c mut SqliteConnection) -> Self {
		Self { conn }
	}

	/// `account-at username`: the registered account, if any.
	pub fn account_at(&mut self, username: &str) -> Option<Account> {
		let row = accounts::table
			.filter(accounts::username.eq(username))
			.select((accounts::password, accounts::default_visibility))
			.first::<(String, Visibility)>(self.conn)
			.optional()
			.expect("the accounts table satisfies its schema constraints");
		row.map(|(password, default_visibility)| Account {
			password,
			default_visibility,
		})
	}

	/// `session-at sid`: `unused` when the id has no row, otherwise the
	/// stored session's owner (`active`) or its revoked state.
	pub fn session_at(&mut self, sid: i32) -> SessionStatus {
		let row = sessions::table
			.filter(sessions::id.eq(sid))
			.select((sessions::username, sessions::revoked))
			.first::<(String, i32)>(self.conn)
			.optional()
			.expect("the sessions table satisfies its schema constraints");
		let Some((username, revoked)) = row else {
			return SessionStatus::Unused;
		};
		let revoked =
			decode_flag(revoked).expect("the sessions table satisfies its schema constraints");
		if revoked {
			SessionStatus::Revoked
		} else {
			SessionStatus::Active(username)
		}
	}

	/// `post-at pid`: the post, deleted tombstones included (`None` only for
	/// an id that was never used).
	pub fn post_at(&mut self, pid: i32) -> Option<Post> {
		let row = posts::table
			.filter(posts::id.eq(pid))
			.select((
				posts::author,
				posts::text,
				posts::visibility,
				posts::status,
				posts::parent,
			))
			.first::<(String, String, Visibility, PostStatus, Option<i32>)>(self.conn)
			.optional()
			.expect("the posts table satisfies its schema constraints")?;
		let (author, text, visibility, status, parent) = row;
		Some(Post {
			author,
			text,
			visibility,
			status,
			likes: self.likes_of(pid),
			replies: self.replies_of(pid),
			parent,
		})
	}

	/// `Post.replies`: the ids of the posts that answer to `pid`, newest
	/// first — `successful-reply` prepends each new reply (`pid ∷ preplies`),
	/// and ids are handed out in publication order, so descending id is the
	/// spec's order. Derived from `posts.parent`, so every child is a stored
	/// post and no child is listed twice.
	fn replies_of(&mut self, pid: i32) -> Vec<i32> {
		posts::table
			.filter(posts::parent.eq(pid))
			.order(posts::id.desc())
			.select(posts::id)
			.load(self.conn)
			.expect("the posts table satisfies its schema constraints")
	}

	/// `Post.likes`: the usernames that liked `pid`, ascending. The
	/// `(post_id, username)` primary key makes the list duplicate-free
	/// (`no-duplicate-likes`); a post nobody liked has none, and a deleted
	/// post keeps its likes (`delete-post` keeps the row).
	pub fn likes(&mut self, pid: i32) -> Vec<String> {
		self.likes_of(pid)
	}

	/// The stored likers of `pid` in ascending username order — a total order,
	/// the same tie-break pattern `newest_first` uses for its `seq` ties.
	fn likes_of(&mut self, pid: i32) -> Vec<String> {
		likes::table
			.filter(likes::post_id.eq(pid))
			.order(likes::username.asc())
			.select(likes::username)
			.load(self.conn)
			.expect("the likes table satisfies its schema constraints")
	}

	/// `follows follower followee`: whether the stored follow relation holds.
	/// Total by construction — the relation is a set, so it answers `false`
	/// for every pair without an edge.
	pub fn follows(&mut self, follower: &str, followee: &str) -> bool {
		follows::table
			.filter(follows::follower.eq(follower))
			.filter(follows::followee.eq(followee))
			.select(follows::follower)
			.first::<String>(self.conn)
			.optional()
			.expect("the follows table satisfies its schema constraints")
			.is_some()
	}

	/// `newest-first`: every post on the timeline, newest first. Ties in
	/// `seq` (the schema does not forbid them) are broken by ascending
	/// `post_id`, so the order is total and stable across calls.
	pub fn newest_first(&mut self) -> Vec<i32> {
		timelines::table
			.order(timelines::seq.desc())
			.then_order_by(timelines::post_id.asc())
			.select(timelines::post_id)
			.load(self.conn)
			.expect("the timelines table satisfies its schema constraints")
	}

	/// `used-post-ids`: every post id the store knows, ascending. Deleted
	/// posts are still used ids.
	pub fn used_post_ids(&mut self) -> Vec<i32> {
		posts::table
			.order(posts::id.asc())
			.select(posts::id)
			.load(self.conn)
			.expect("the posts table satisfies its schema constraints")
	}

	/// `used-session-ids`: every session id the store knows, ascending.
	/// Revoked sessions are still used ids.
	pub fn used_session_ids(&mut self) -> Vec<i32> {
		sessions::table
			.order(sessions::id.asc())
			.select(sessions::id)
			.load(self.conn)
			.expect("the sessions table satisfies its schema constraints")
	}
}
#[cfg(test)]
mod tests {
	use diesel::prelude::*;
	use diesel::sql_query;
	use diesel::sql_types::{Integer, Text};
	use diesel::sqlite::SqliteConnection;

	use super::{Account, Post, PostStatus, SessionStatus, Visibility, World};
	use crate::db::connect;
	use crate::schema::{accounts, posts, sessions, timelines};
	use crate::testutil::TempDb;

	fn register(
		conn: &mut SqliteConnection,
		username: &str,
		password: &str,
		visibility: Visibility,
	) {
		diesel::insert_into(accounts::table)
			.values((
				accounts::username.eq(username),
				accounts::password.eq(password),
				accounts::default_visibility.eq(visibility as i32),
			))
			.execute(conn)
			.expect("registering an account satisfies the schema");
	}

	fn highest_post_id(conn: &mut SqliteConnection) -> i32 {
		posts::table
			.select(diesel::dsl::max(posts::id))
			.first::<Option<i32>>(conn)
			.unwrap()
			.expect("at least one post was inserted")
	}

	/// Publish a post with a generated id (`new-pid`) and return it.
	fn publish(
		conn: &mut SqliteConnection,
		author: &str,
		text: &str,
		visibility: Visibility,
		status: PostStatus,
		parent: Option<i32>,
	) -> i32 {
		diesel::insert_into(posts::table)
			.values((
				posts::author.eq(author),
				posts::text.eq(text),
				posts::visibility.eq(visibility as i32),
				posts::status.eq(status as i32),
				posts::parent.eq(parent),
			))
			.execute(conn)
			.expect("publishing a post satisfies the schema");
		highest_post_id(conn)
	}

	/// Publish a post under an explicit id, as a later migration or a
	/// re-import would.
	fn publish_as(
		conn: &mut SqliteConnection,
		id: i32,
		author: &str,
		text: &str,
		visibility: Visibility,
		status: PostStatus,
		parent: Option<i32>,
	) -> i32 {
		diesel::insert_into(posts::table)
			.values((
				posts::id.eq(id),
				posts::author.eq(author),
				posts::text.eq(text),
				posts::visibility.eq(visibility as i32),
				posts::status.eq(status as i32),
				posts::parent.eq(parent),
			))
			.execute(conn)
			.expect("publishing a post satisfies the schema");
		id
	}

	/// Issue a session for `username` and return its id (`new-sid`).
	fn login(conn: &mut SqliteConnection, username: &str, revoked: bool) -> i32 {
		diesel::insert_into(sessions::table)
			.values((
				sessions::username.eq(username),
				sessions::revoked.eq(revoked as i32),
			))
			.execute(conn)
			.expect("issuing a session satisfies the schema");
		sessions::table
			.select(diesel::dsl::max(sessions::id))
			.first::<Option<i32>>(conn)
			.unwrap()
			.expect("at least one session was inserted")
	}

	/// `add-follower` is idempotent: a repeated edge collapses, so the
	/// helper ignores a duplicate key just like the primary key does.
	fn follow(conn: &mut SqliteConnection, follower: &str, followee: &str) {
		sql_query("INSERT OR IGNORE INTO follows (follower, followee) VALUES (?, ?)")
			.bind::<Text, _>(follower)
			.bind::<Text, _>(followee)
			.execute(conn)
			.expect("following satisfies the schema");
	}

	/// `like-post` is idempotent (`Post.likes` is a set, so a repeated like
	/// collapses), hence the helper ignores a duplicate key just like the
	/// `(post_id, username)` primary key does.
	fn like(conn: &mut SqliteConnection, post_id: i32, username: &str) {
		sql_query("INSERT OR IGNORE INTO likes (post_id, username) VALUES (?, ?)")
			.bind::<Integer, _>(post_id)
			.bind::<Text, _>(username)
			.execute(conn)
			.expect("liking a post satisfies the schema");
	}

	fn add_to_timeline(conn: &mut SqliteConnection, post_id: i32, seq: i32) {
		diesel::insert_into(timelines::table)
			.values((timelines::post_id.eq(post_id), timelines::seq.eq(seq)))
			.execute(conn)
			.expect("a timeline entry satisfies the schema");
	}

	/// An unregistered name has no account; a registered one reads back
	/// exactly what was stored.
	/// Proof: `s-account-at-iff-row` in ImplProofs.agda.
	#[test]
	fn account_at_is_nothing_until_registered() {
		let db = TempDb::new("account-absent");
		let mut conn = connect(&db.path).unwrap();
		{
			let mut world = World::new(&mut conn);
			assert_eq!(world.account_at("alice"), None);
		}

		register(&mut conn, "alice", "secret", Visibility::FollowersOnly);
		let mut world = World::new(&mut conn);
		assert_eq!(
			world.account_at("alice"),
			Some(Account {
				password: "secret".to_string(),
				default_visibility: Visibility::FollowersOnly,
			})
		);
		assert_eq!(world.account_at("bob"), None);
	}

	/// Both `Visibility` constructors round-trip through the stored integer.
	/// Proof: `s-account-at-iff-row` in ImplProofs.agda.
	#[test]
	fn account_at_roundtrips_both_visibilities() {
		let db = TempDb::new("account-vis");
		let mut conn = connect(&db.path).unwrap();
		register(&mut conn, "alice", "pw", Visibility::Everyone);
		register(&mut conn, "bob", "pw", Visibility::FollowersOnly);
		let mut world = World::new(&mut conn);
		assert_eq!(
			world.account_at("alice").map(|a| a.default_visibility),
			Some(Visibility::Everyone)
		);
		assert_eq!(
			world.account_at("bob").map(|a| a.default_visibility),
			Some(Visibility::FollowersOnly)
		);
	}

	/// A session id that was never issued is `unused`.
	/// Proof: `s-session-at-unused-iff-no-row` in ImplProofs.agda.
	#[test]
	fn session_at_is_unused_for_an_unknown_id() {
		let db = TempDb::new("session-unused");
		let mut conn = connect(&db.path).unwrap();
		register(&mut conn, "alice", "pw", Visibility::Everyone);
		let sid = login(&mut conn, "alice", false);
		let mut world = World::new(&mut conn);
		assert_eq!(
			world.session_at(sid),
			SessionStatus::Active("alice".to_string())
		);
		assert_eq!(world.session_at(sid + 1), SessionStatus::Unused);
		assert_eq!(world.session_at(0), SessionStatus::Unused);
	}

	/// A logged-in session reads back `active user` and a revoked one
	/// `revoked` — `logout` keeps the id used.
	/// Proof: `s-session-at-unused-iff-no-row` in ImplProofs.agda.
	#[test]
	fn session_at_reports_active_and_revoked_sessions() {
		let db = TempDb::new("session-status");
		let mut conn = connect(&db.path).unwrap();
		register(&mut conn, "alice", "pw", Visibility::Everyone);
		register(&mut conn, "bob", "pw", Visibility::Everyone);
		let active = login(&mut conn, "alice", false);
		let revoked = login(&mut conn, "bob", true);
		let mut world = World::new(&mut conn);
		assert_eq!(
			world.session_at(active),
			SessionStatus::Active("alice".to_string())
		);
		assert_eq!(world.session_at(revoked), SessionStatus::Revoked);
	}

	/// An id that was never used has no post.
	/// Proof: `s-post-at-iff-row` in ImplProofs.agda.
	#[test]
	fn post_at_is_nothing_for_an_unused_id() {
		let db = TempDb::new("post-absent");
		let mut conn = connect(&db.path).unwrap();
		register(&mut conn, "alice", "pw", Visibility::Everyone);
		let pid = publish(
			&mut conn,
			"alice",
			"hello",
			Visibility::Everyone,
			PostStatus::Live,
			None,
		);
		let mut world = World::new(&mut conn);
		assert!(world.post_at(pid).is_some());
		assert_eq!(world.post_at(pid + 1), None);
		assert_eq!(world.post_at(0), None);
	}

	/// A post reads back with its stored fields, and a deleted post stays
	/// present as a tombstone (`delete-post` keeps the row).
	/// Proof: `s-post-at-iff-row` in ImplProofs.agda.
	#[test]
	fn post_at_returns_deleted_tombstones() {
		let db = TempDb::new("post-tombstone");
		let mut conn = connect(&db.path).unwrap();
		register(&mut conn, "alice", "pw", Visibility::FollowersOnly);
		let live = publish(
			&mut conn,
			"alice",
			"hello",
			Visibility::Everyone,
			PostStatus::Live,
			None,
		);
		let deleted = publish(
			&mut conn,
			"alice",
			"gone",
			Visibility::FollowersOnly,
			PostStatus::Deleted,
			None,
		);
		diesel::update(posts::table.filter(posts::id.eq(deleted)))
			.set(posts::status.eq(PostStatus::Deleted as i32))
			.execute(&mut conn)
			.unwrap();
		let mut world = World::new(&mut conn);
		assert_eq!(
			world.post_at(live),
			Some(Post {
				author: "alice".to_string(),
				text: "hello".to_string(),
				visibility: Visibility::Everyone,
				status: PostStatus::Live,
				likes: Vec::new(),
				replies: Vec::new(),
				parent: None,
			})
		);
		assert_eq!(
			world.post_at(deleted).map(|p| p.status),
			Some(PostStatus::Deleted)
		);
		assert!(world.used_post_ids().contains(&deleted));
	}

	/// `replies` lists the children of a post newest first (descending id,
	/// the order `successful-reply` builds them in), and is empty for a post
	/// nobody answered.
	/// Proof: `s-replies-desc-valid`, `s-replies-desc-complete` and
	/// `s-replies-desc-ordered` in ImplProofs.agda.
	#[test]
	fn post_at_lists_replies_newest_first() {
		let db = TempDb::new("post-replies");
		let mut conn = connect(&db.path).unwrap();
		register(&mut conn, "alice", "pw", Visibility::Everyone);
		register(&mut conn, "bob", "pw", Visibility::Everyone);
		let root = publish_as(
			&mut conn,
			1,
			"alice",
			"root",
			Visibility::Everyone,
			PostStatus::Live,
			None,
		);
		let _unrelated = publish_as(
			&mut conn,
			2,
			"bob",
			"other",
			Visibility::Everyone,
			PostStatus::Live,
			None,
		);
		publish_as(
			&mut conn,
			4,
			"bob",
			"answer",
			Visibility::Everyone,
			PostStatus::Live,
			Some(root),
		);
		publish_as(
			&mut conn,
			3,
			"alice",
			"answer",
			Visibility::FollowersOnly,
			PostStatus::Live,
			Some(root),
		);
		let mut world = World::new(&mut conn);
		assert_eq!(world.post_at(root).map(|p| p.replies), Some(vec![4, 3]));
		assert_eq!(world.post_at(2).map(|p| p.replies), Some(Vec::new()));
		assert_eq!(world.post_at(4).map(|p| p.parent), Some(Some(root)));
	}

	/// `follows` is true exactly for the stored edges; the primary key makes
	/// the relation a set, so a repeated follow collapses.
	/// Proof: `s-follows-iff-edge` in ImplProofs.agda.
	#[test]
	fn follows_holds_exactly_for_stored_edges() {
		let db = TempDb::new("follows");
		let mut conn = connect(&db.path).unwrap();
		for name in ["alice", "bob", "carol"] {
			register(&mut conn, name, "pw", Visibility::Everyone);
		}
		follow(&mut conn, "alice", "bob");
		follow(&mut conn, "bob", "alice");
		{
			let mut world = World::new(&mut conn);
			assert!(world.follows("alice", "bob"));
			assert!(world.follows("bob", "alice"));
			assert!(!world.follows("bob", "carol"));
			assert!(!world.follows("carol", "alice"));
			assert!(!world.follows("nobody", "alice"));
		}
		// A repeated follow collapses: the relation is a set.
		follow(&mut conn, "alice", "bob");
		let mut world = World::new(&mut conn);
		assert!(world.follows("alice", "bob"));
	}

	/// `post-at` reports the stored likes ascending by username; a repeated
	/// like collapses (the primary key is `(post_id, username)`), a post
	/// nobody liked has none, and a deleted tombstone keeps its likes.
	/// Proof: `s-likes-∈-iff-row` and `s-no-duplicate-likes` in
	/// ImplProofs.agda.
	#[test]
	fn post_at_reports_stored_likes() {
		let db = TempDb::new("likes");
		let mut conn = connect(&db.path).unwrap();
		for name in ["carol", "alice", "bob"] {
			register(&mut conn, name, "pw", Visibility::Everyone);
		}
		let liked = publish(
			&mut conn,
			"alice",
			"hello",
			Visibility::Everyone,
			PostStatus::Live,
			None,
		);
		let tombstone = publish(
			&mut conn,
			"alice",
			"gone",
			Visibility::Everyone,
			PostStatus::Deleted,
			None,
		);
		let unliked = publish(
			&mut conn,
			"alice",
			"quiet",
			Visibility::Everyone,
			PostStatus::Live,
			None,
		);
		// Stored in an order that differs from the read-back order.
		like(&mut conn, liked, "carol");
		like(&mut conn, liked, "alice");
		like(&mut conn, liked, "bob");
		// A repeated like collapses: the likers are a set.
		like(&mut conn, liked, "carol");
		like(&mut conn, tombstone, "bob");
		let mut world = World::new(&mut conn);
		assert_eq!(
			world.likes(liked),
			vec!["alice".to_string(), "bob".to_string(), "carol".to_string(),]
		);
		assert_eq!(
			world.post_at(liked).map(|p| p.likes),
			Some(vec![
				"alice".to_string(),
				"bob".to_string(),
				"carol".to_string(),
			])
		);
		// No duplicates (`no-duplicate-likes`), and ascending by username.
		let likes = world.likes(liked);
		let mut sorted = likes.clone();
		sorted.sort_unstable();
		sorted.dedup();
		assert_eq!(sorted, likes);
		// A post nobody liked has no likes.
		assert!(world.likes(unliked).is_empty());
		// A deleted post keeps its likes.
		assert_eq!(world.likes(tombstone), vec!["bob".to_string()]);
		// An id that was never used has no post, and no likes either.
		assert_eq!(world.post_at(unliked + 1), None);
		assert!(world.likes(unliked + 1).is_empty());
		assert!(world.likes(0).is_empty());
	}

	/// `newest-first` returns the timeline ordered by `seq` descending, with
	/// no post twice; equal `seq` values are broken by ascending `post_id`,
	/// so the order is total.
	/// Proof: `s-newest-first-uniq` in ImplProofs.agda.
	#[test]
	fn newest_first_is_newest_first_and_unique() {
		let db = TempDb::new("newest-first");
		let mut conn = connect(&db.path).unwrap();
		register(&mut conn, "alice", "pw", Visibility::Everyone);
		for id in 1..=4 {
			publish_as(
				&mut conn,
				id,
				"alice",
				"post",
				Visibility::Everyone,
				PostStatus::Live,
				None,
			);
		}
		add_to_timeline(&mut conn, 1, 10);
		add_to_timeline(&mut conn, 3, 30);
		add_to_timeline(&mut conn, 2, 20);
		// Equal `seq`: the tie-break decides, ascending post_id.
		add_to_timeline(&mut conn, 4, 30);
		let mut world = World::new(&mut conn);
		assert_eq!(world.newest_first(), vec![3, 4, 2, 1]);
		let newest = world.newest_first();
		let mut sorted = newest.clone();
		sorted.sort_unstable();
		sorted.dedup();
		assert_eq!(sorted.len(), newest.len());
	}

	/// `used-post-ids` and `used-session-ids` list every stored row, and ids
	/// are never reused (`new-pid`, `new-sid`).
	/// Proof: `s-used-ids-are-the-rows` in ImplProofs.agda.
	#[test]
	fn used_ids_list_every_stored_row() {
		let db = TempDb::new("used-ids");
		let mut conn = connect(&db.path).unwrap();
		register(&mut conn, "alice", "pw", Visibility::Everyone);
		let first = publish(
			&mut conn,
			"alice",
			"a",
			Visibility::Everyone,
			PostStatus::Live,
			None,
		);
		let second = publish(
			&mut conn,
			"alice",
			"b",
			Visibility::Everyone,
			PostStatus::Live,
			None,
		);
		let sid = login(&mut conn, "alice", false);
		diesel::update(posts::table.filter(posts::id.eq(second)))
			.set(posts::status.eq(PostStatus::Deleted as i32))
			.execute(&mut conn)
			.unwrap();
		let mut world = World::new(&mut conn);
		assert_eq!(world.used_post_ids(), vec![first, second]);
		assert_eq!(world.used_session_ids(), vec![sid]);

		// Deleting a post does not free its id: the next one is fresh.
		diesel::delete(posts::table.filter(posts::id.eq(second)))
			.execute(&mut conn)
			.unwrap();
		let third = publish(
			&mut conn,
			"alice",
			"c",
			Visibility::Everyone,
			PostStatus::Live,
			None,
		);
		assert_eq!(third, second + 1);
		let mut world = World::new(&mut conn);
		assert_eq!(world.used_post_ids(), vec![first, third]);
	}

	/// `only-used-pids` and `only-used-sids`: an id is used exactly when its
	/// accessor answers something other than `nothing`/`unused`.
	/// Proof: `s-only-used-pids` and `s-only-used-sids` in ImplProofs.agda.
	#[test]
	fn accessors_agree_with_used_ids() {
		let db = TempDb::new("only-used");
		let mut conn = connect(&db.path).unwrap();
		register(&mut conn, "alice", "pw", Visibility::Everyone);
		register(&mut conn, "bob", "pw", Visibility::Everyone);
		let p1 = publish_as(
			&mut conn,
			1,
			"alice",
			"a",
			Visibility::Everyone,
			PostStatus::Live,
			None,
		);
		let p2 = publish_as(
			&mut conn,
			2,
			"bob",
			"b",
			Visibility::Everyone,
			PostStatus::Deleted,
			Some(p1),
		);
		let s1 = login(&mut conn, "alice", false);
		let s2 = login(&mut conn, "bob", true);
		let mut world = World::new(&mut conn);
		let used_pids = world.used_post_ids();
		let used_sids = world.used_session_ids();
		for id in 0..6 {
			assert_eq!(
				world.post_at(id).is_some(),
				used_pids.contains(&id),
				"post {id} must be present exactly when its id is used"
			);
			assert_eq!(
				world.session_at(id) != SessionStatus::Unused,
				used_sids.contains(&id),
				"session {id} must be used exactly when its id is used"
			);
		}
		assert_eq!(used_pids, vec![p1, p2]);
		assert_eq!(used_sids, vec![s1, s2]);
	}
}
