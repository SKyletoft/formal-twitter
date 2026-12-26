//! Publishing tweets: `publish sid txt nothing` creates a new post.
//!
//! Spec anchors (`spec/Twitter.agda`):
//!
//! - `Step.successful-post` (line 385): a `publish` with a [`ValidSession`]
//!   witness and no parent stores `new-post username txt user` —
//!   `post username txt (Account.default-visibility user) live [] [] nothing`
//!   (`new-post`, line 207) — at a fresh pid, prepends the pid to
//!   `World.newest-first`, leaves everything else unchanged, and returns
//!   `created-post pid`. The implementation maps this to
//!   [`PublishOutcome::Created`].
//! - `Step.failed-access` (line 462): a `publish` whose sid has no valid
//!   session steps `before → before` with result `expired`, which
//!   `spec/Interface.agda` maps to HTTP 401 `{"error": "session_expired"}`
//!   (`expired` → `outdated-login-token`). The implementation maps this to
//!   [`PublishOutcome::Expired`] and must write nothing.
//! - `PostIsNew` (line 156): `World.post-at before pid ≡ nothing` and
//!   `World.post-at after pid ≡ just new-post` — the `posts.id`
//!   `AUTOINCREMENT` allocator supplies the fresh pid, and monotonic ids make
//!   the derived `newest-first` (`ORDER BY id DESC`) equal the spec's
//!   prepend-ordered list (`World.no-duplicate-posts` is preserved:
//!   `ImplProofs.publish-preserves-no-duplicate-posts`).
//! - `spec/Interface.agda` (line 341): `post-tweet tk txt` maps to
//!   `publish tk txt nothing`, and `created-post x` maps to `tweet-id x`
//!   (the HTTP wiring is a later task).
//!
//! The reply rules (`Step.successful-reply` / `Step.failed-reply`, `Maybe`
//! parent) are a separate task; this module implements the tweet path only.
//!
//! Proofs: `ImplProofs.published-tweet-fields`,
//! `ImplProofs.published-tweet-inherits-default-visibility`,
//! `ImplProofs.published-tweet-visibility-determined-by-account`,
//! `ImplProofs.published-tweet-has-fresh-pid`,
//! `ImplProofs.successive-publishes-allocate-distinct-pids`,
//! `ImplProofs.expired-publish-preserves-world`, and (already existing)
//! `ImplProofs.publish-preserves-no-duplicate-posts`.

use diesel::prelude::*;
use diesel::sql_types::Text;

use crate::schema::posts;
use crate::users::Visibility;

/// The spec's `PostStatus` (`spec/Twitter.agda`), stored as TEXT with the
/// schema's CHECK constraint (`posts.status`). `deleted` is unused here (the
/// delete rule is a later task), but the enum carries exactly the spec's two
/// constructors, just as the CHECK constraint allows exactly those values
/// (`ImplProofs.poststatus-is-exhaustive`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, diesel::types::Enum)]
#[diesel(sql_type = Text)]
pub enum PostStatus {
	#[diesel(rename = "live")]
	Live,
	#[diesel(rename = "deleted")]
	Deleted,
}

/// A row of the `posts` table: `World.post-at` for a used id. `likes` and
/// `replies` are derived (the `likes` table and `posts.parent_id`), not
/// stored columns; `id` is allocated by `AUTOINCREMENT` and never reused
/// (`ImplProofs.allocations-distinct`).
#[derive(Queryable, Clone, Debug, PartialEq, Eq)]
pub struct Post {
	pub id: i64,
	pub author: String,
	pub text: String,
	pub visibility: Visibility,
	pub status: PostStatus,
	pub parent_id: Option<i64>,
}

/// The outcome of [`publish`], mirroring the two parentless `publish`
/// transitions: `Created { pid }` is `created-post pid`
/// (`Step.successful-post`), `Expired` is `expired` (`Step.failed-access`,
/// which leaves the world unchanged). A dedicated enum (rather than reusing
/// `SessionOutcome`) so the later reply task can add the `denied` outcome
/// (`Step.failed-reply`) without touching session validation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PublishOutcome {
	Created { pid: i64 },
	Expired,
}

/// Implements `publish sid txt nothing`: resolves the session (via
/// [`crate::sessions::resolve_session`]) and, on the `ValidSession` witness,
/// inserts one `posts` row with the session's username as author, the given
/// text, the session account's `Account.default-visibility`, status `live`,
/// and no parent (`Step.successful-post` + `new-post`), then returns the
/// `AUTOINCREMENT`-allocated id as [`PublishOutcome::Created`]. With no valid
/// session it returns [`PublishOutcome::Expired`] without writing anything
/// (`Step.failed-access` steps the world from `before` to `before`).
///
pub fn publish(conn: &mut SqliteConnection, sid: i64, text: &str) -> QueryResult<PublishOutcome> {
	use crate::sessions::{SessionOutcome, resolve_session};

	// `Step.failed-access`: no valid session ⇒ result `expired`, world
	// unchanged (`before → before`). Return before touching any table, so the
	// Expired path writes nothing.
	let SessionOutcome::Active { username, account } = resolve_session(conn, sid)? else {
		return Ok(PublishOutcome::Expired);
	};

	// `Step.successful-post` + `new-post`: one atomic INSERT of
	// `post username txt (Account.default-visibility user) live [] [] nothing`.
	// The author is the session witness's username (never input-controlled),
	// the visibility is the account's `default_visibility`, status is `live`,
	// and `parent_id` is `NULL` (no parent). `likes`/`replies` are derived
	// tables that no row references yet, so they are empty automatically. The
	// single statement commits atomically: the post is persisted before
	// `publish` returns (no in-memory cache), so no explicit transaction is
	// needed.
	diesel::insert_into(posts::table)
		.values((
			posts::author.eq(username),
			posts::text.eq(text),
			posts::visibility.eq(account.default_visibility),
			posts::status.eq(PostStatus::Live),
			posts::parent_id.eq(None::<i64>),
		))
		.execute(conn)?;

	// `PostIsNew`: the `AUTOINCREMENT` allocator supplies the fresh pid, and
	// `last_insert_rowid` is the rowid of this connection's most recent
	// statement — the INSERT just executed. A successful SQLite INSERT always
	// records a rowid, so the `Option` is `Some` here.
	let pid = conn
		.last_insert_rowid()
		.expect("a successful INSERT always records a rowid")
		.get();
	Ok(PublishOutcome::Created { pid })
}

#[cfg(test)]
mod tests {
	use std::path::Path;

	use diesel::prelude::*;
	use diesel::sqlite::SqliteConnection;

	use super::{Post, PostStatus, PublishOutcome, publish};
	use crate::db::establish;
	use crate::schema::{accounts, likes, posts, sessions};
	use crate::sessions::SessionStatus;
	use crate::users::{Visibility, register};

	fn mem() -> SqliteConnection {
		establish(Path::new(":memory:")).expect("establish in-memory database")
	}

	fn temp_db(name: &str) -> std::path::PathBuf {
		let dir = std::env::temp_dir().join(format!("formal-twitter-{name}"));
		std::fs::create_dir_all(&dir).expect("create temp dir");
		dir.join("test.db")
	}

	fn seed_session(conn: &mut SqliteConnection, sid: i64, username: &str, status: SessionStatus) {
		diesel::insert_into(sessions::table)
			.values((
				sessions::id.eq(sid),
				sessions::username.eq(username),
				sessions::status.eq(status),
			))
			.execute(conn)
			.expect("seed session");
	}

	fn seed_account(conn: &mut SqliteConnection, username: &str, password: &str, vis: Visibility) {
		diesel::insert_into(accounts::table)
			.values((
				accounts::username.eq(username),
				accounts::password.eq(password),
				accounts::default_visibility.eq(vis),
			))
			.execute(conn)
			.expect("seed account");
	}

	fn all_posts(conn: &mut SqliteConnection) -> Vec<Post> {
		posts::table
			.order(posts::id.asc())
			.load::<Post>(conn)
			.expect("load posts")
	}

	fn post_at(conn: &mut SqliteConnection, pid: i64) -> Option<Post> {
		posts::table
			.filter(posts::id.eq(pid))
			.first::<Post>(conn)
			.optional()
			.expect("load post")
	}

	/// The derived `World.newest-first`: `SELECT id FROM posts ORDER BY id DESC`.
	fn newest_first(conn: &mut SqliteConnection) -> Vec<i64> {
		posts::table
			.select(posts::id)
			.order(posts::id.desc())
			.load::<i64>(conn)
			.expect("newest-first")
	}

	/// The derived `Post.likes`: the usernames that like `pid` (empty for a
	/// freshly published post, `new-post`'s `likes ≡ []`).
	fn likes_of(conn: &mut SqliteConnection, pid: i64) -> Vec<String> {
		likes::table
			.filter(likes::post_id.eq(pid))
			.select(likes::username)
			.load::<String>(conn)
			.expect("load likes")
	}

	/// The derived `Post.replies`: the ids of posts whose parent is `pid`
	/// (empty for a freshly published post, `new-post`'s `replies ≡ []`).
	fn replies_of(conn: &mut SqliteConnection, pid: i64) -> Vec<i64> {
		posts::table
			.filter(posts::parent_id.eq(pid))
			.select(posts::id)
			.order(posts::id.desc())
			.load::<i64>(conn)
			.expect("load replies")
	}

	/// Mirrors `ImplProofs.published-tweet-fields` (inversion of
	/// `Step.successful-post` + `new-post`): publishing with an active session
	/// returns `created-post pid`, and the stored post is
	/// `new-post username txt user` — author = the session's username, status
	/// `live`, no parent, and derived `likes`/`replies` empty.
	#[test]
	fn active_session_publishes_post() {
		let mut conn = mem();
		register(&mut conn, "alice", "secret").expect("register alice");
		seed_session(&mut conn, 1, "alice", SessionStatus::Active);

		let outcome = publish(&mut conn, 1, "hello world").expect("publish with a valid session");
		let PublishOutcome::Created { pid } = outcome else {
			panic!("a valid session must create a post (Step.successful-post)")
		};
		let post = post_at(&mut conn, pid)
			.expect("the created post must be stored (PostIsNew.is-present)");
		assert_eq!(post.author, "alice", "the author is the session's username");
		assert_eq!(post.text, "hello world");
		assert_eq!(post.status, PostStatus::Live, "new-post's status is live");
		assert_eq!(post.parent_id, None, "new-post's parent is nothing");
		assert!(
			likes_of(&mut conn, pid).is_empty(),
			"new-post's likes are []"
		);
		assert!(
			replies_of(&mut conn, pid).is_empty(),
			"new-post's replies are []"
		);
	}

	/// Mirrors `ImplProofs.published-tweet-inherits-default-visibility`: the
	/// post inherits the session account's default visibility — `register`
	/// always uses `everyone`, so both accounts are seeded with an explicit
	/// visibility.
	#[test]
	fn default_visibility_is_inherited() {
		let mut conn = mem();
		seed_account(&mut conn, "alice", "pw1", Visibility::Everyone);
		seed_account(&mut conn, "bob", "pw2", Visibility::FollowersOnly);
		seed_session(&mut conn, 1, "alice", SessionStatus::Active);
		seed_session(&mut conn, 2, "bob", SessionStatus::Active);

		let PublishOutcome::Created { pid: pid_a } =
			publish(&mut conn, 1, "for everyone").expect("publish as alice")
		else {
			panic!("alice's session must create a post")
		};
		let PublishOutcome::Created { pid: pid_b } =
			publish(&mut conn, 2, "for followers").expect("publish as bob")
		else {
			panic!("bob's session must create a post")
		};
		assert_eq!(
			post_at(&mut conn, pid_a).expect("alice's post").visibility,
			Visibility::Everyone,
			"alice's account defaults to everyone"
		);
		assert_eq!(
			post_at(&mut conn, pid_b).expect("bob's post").visibility,
			Visibility::FollowersOnly,
			"the post inherits Account.default-visibility of the session's account"
		);
	}

	/// Mirrors `ImplProofs.published-tweet-visibility-determined-by-account`:
	/// the visibility is a function of the publishing account, so with three
	/// accounts and interleaved sessions every post inherits *its own*
	/// publisher's default — the default is neither fixed nor taken from another
	/// account or from the text.
	#[test]
	fn default_visibility_follows_the_publishing_session() {
		let mut conn = mem();
		seed_account(&mut conn, "alice", "pw1", Visibility::Everyone);
		seed_account(&mut conn, "bob", "pw2", Visibility::FollowersOnly);
		seed_account(&mut conn, "carol", "pw3", Visibility::FollowersOnly);
		seed_session(&mut conn, 1, "alice", SessionStatus::Active);
		seed_session(&mut conn, 2, "bob", SessionStatus::Active);
		seed_session(&mut conn, 3, "carol", SessionStatus::Active);

		// (sid, username, text, that account's default) interleaved across the
		// three accounts, so a post can never inherit a neighbour's default.
		let attempts = [
			(1, "alice", "alice first", Visibility::Everyone),
			(2, "bob", "bob first", Visibility::FollowersOnly),
			(1, "alice", "alice second", Visibility::Everyone),
			(3, "carol", "carol first", Visibility::FollowersOnly),
			(2, "bob", "bob second", Visibility::FollowersOnly),
		];
		for (sid, username, text, expected) in attempts {
			let PublishOutcome::Created { pid } = publish(&mut conn, sid, text)
				.expect("publishing with a valid session must not error")
			else {
				panic!("sid {sid} has a valid session and must create a post")
			};
			let post = post_at(&mut conn, pid).expect("the post must be stored");
			assert_eq!(post.author, username, "the author is the session's account");
			assert_eq!(
				post.visibility, expected,
				"the post inherits the publishing account's default visibility"
			);
		}
	}

	/// Mirrors `ImplProofs.expired-publish-preserves-world` (inversion of
	/// `Step.failed-access`): with no valid session — an unused sid, a revoked
	/// sid, or the degenerate active session without an account — `publish`
	/// returns `Expired` and writes nothing: the `posts` table is
	/// byte-identical before and after (`before → before`).
	#[test]
	fn expired_session_publishes_nothing() {
		let mut conn = mem();
		register(&mut conn, "alice", "secret").expect("register alice");
		seed_session(&mut conn, 1, "alice", SessionStatus::Active);
		seed_session(&mut conn, 2, "alice", SessionStatus::Revoked);
		seed_session(&mut conn, 3, "ghost", SessionStatus::Active);
		// One pre-existing post, so "writes nothing" is a real check.
		let PublishOutcome::Created { pid: _ } =
			publish(&mut conn, 1, "existing").expect("publish with a valid session")
		else {
			panic!("valid session must create a post")
		};
		let posts_before = all_posts(&mut conn);
		let newest_before = newest_first(&mut conn);

		for sid in [42, 2, 3] {
			assert_eq!(
				publish(&mut conn, sid, "must not be stored").expect("publishing must not error"),
				PublishOutcome::Expired,
				"sid {sid} has no valid session"
			);
		}
		assert_eq!(
			all_posts(&mut conn),
			posts_before,
			"the world must be unchanged"
		);
		assert_eq!(newest_first(&mut conn), newest_before);
	}

	/// Mirrors `ImplProofs.published-tweet-fields`'s author conjunct: the
	/// author is the session's username (the `ValidSession` witness), never
	/// attacker-controlled input — the text is irrelevant to the author, and
	/// another account's existence does not change it.
	#[test]
	fn author_comes_from_session() {
		let mut conn = mem();
		seed_account(&mut conn, "alice", "pw1", Visibility::Everyone);
		seed_account(&mut conn, "bob", "pw2", Visibility::Everyone);
		seed_session(&mut conn, 7, "alice", SessionStatus::Active);

		let PublishOutcome::Created { pid } =
			publish(&mut conn, 7, "bob wrote this").expect("publish as alice")
		else {
			panic!("alice's session must create a post")
		};
		assert_eq!(
			post_at(&mut conn, pid).expect("the post").author,
			"alice",
			"the author is the session's username, not the text or another account"
		);
	}

	/// Mirrors `ImplProofs.published-tweet-has-fresh-pid` and
	/// `ImplProofs.successive-publishes-allocate-distinct-pids` (and, for the
	/// duplicate-free final list, the existing
	/// `ImplProofs.publish-preserves-no-duplicate-posts`): successive publishes
	/// get distinct, increasing pids, each post is stored (`PostIsNew`), and
	/// the derived `newest-first` (`ORDER BY id DESC`) reproduces the spec's
	/// prepend order.
	#[test]
	fn successive_publishes_get_fresh_ids() {
		let mut conn = mem();
		register(&mut conn, "alice", "secret").expect("register alice");
		seed_session(&mut conn, 1, "alice", SessionStatus::Active);

		let mut pids = Vec::new();
		for text in ["first", "second", "third"] {
			let PublishOutcome::Created { pid } = publish(&mut conn, 1, text).expect("publish")
			else {
				panic!("a valid session must create a post")
			};
			assert!(!pids.contains(&pid), "pids must be distinct");
			pids.push(pid);
		}
		let expected_newest_first: Vec<i64> = pids.iter().rev().cloned().collect();
		assert_eq!(
			newest_first(&mut conn),
			expected_newest_first,
			"ORDER BY id DESC must reproduce the prepend order"
		);
		for pid in &pids {
			assert!(
				post_at(&mut conn, *pid).is_some(),
				"every pid must have a stored post"
			);
		}
	}

	/// The program must be reentrant: a post published on a persistent
	/// database must still be there after re-establishing the connection
	/// (`World.post-at` is persistent state, and the spec's `after` world
	/// survives across runs).
	#[test]
	fn post_survives_reestablish() {
		let db = temp_db("posts-reentrant");
		let pid;
		{
			let mut conn = establish(&db).expect("first establish");
			register(&mut conn, "alice", "secret").expect("register");
			seed_session(&mut conn, 1, "alice", SessionStatus::Active);
			let PublishOutcome::Created { pid: created } =
				publish(&mut conn, 1, "persisted").expect("publish")
			else {
				panic!("a valid session must create a post")
			};
			pid = created;
		}
		let mut conn =
			establish(&db).expect("second establish on an existing database must succeed");
		let post = post_at(&mut conn, pid).expect("the post must survive re-establishment");
		assert_eq!(post.author, "alice");
		assert_eq!(post.text, "persisted");
		assert_eq!(post.status, PostStatus::Live);
		assert_eq!(post.parent_id, None);
		std::fs::remove_dir_all(db.parent().expect("db has a parent")).ok();
	}
}
