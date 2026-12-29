//! Publishing tweets: `publish sid txt nothing` creates a new post.
//!
//! Spec anchors (`spec/Twitter.agda`):
//!
//! - `Step.successful-post` (line 385): a `publish` with a `ValidSession`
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
//! The reply rules (`publish sid txt (just ppid)`) are [`reply`]: the parent
//! must be `CanReadPost` (`Step.failed-reply` otherwise denies with the world
//! unchanged), and the child's visibility follows `new-reply`
//! (`spec/Twitter.agda:211-215`).
//!
//! The personal timeline (`Step.get-personal-timeline`, line 555, and
//! `Step.failed-access`) is [`read_personal_timeline`], the read-only query
//! behind `POST /api/private-timeline` (`spec/Interface.agda:347`).
//!
//! Proofs: `ImplProofs.published-tweet-fields`,
//! `ImplProofs.published-tweet-inherits-default-visibility`,
//! `ImplProofs.published-tweet-visibility-determined-by-account`,
//! `ImplProofs.published-tweet-has-fresh-pid`,
//! `ImplProofs.successive-publishes-allocate-distinct-pids`,
//! `ImplProofs.expired-publish-preserves-world`,
//! `ImplProofs.publish-preserves-no-duplicate-posts`, and — for an arbitrary
//! publish sequence — `ImplProofs.chain-pids-distinct` (every pid is fresh),
//! `ImplProofs.chain-newest-first` (the derived `ORDER BY id DESC` list is the
//! fold of the spec's prepend clause), and
//! `ImplProofs.chain-newest-first-unique` (`World.no-duplicate-posts` survives
//! the whole sequence).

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

/// The outcome of [`reply`], mirroring the three `publish` rules with a
/// `just ppid` parent (`Step.successful-reply`, `Step.failed-reply`, and
/// `Step.failed-access`, `spec/Twitter.agda:399-426,462-466`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ReplyOutcome {
	Created { pid: i64 },
	Denied,
	Expired,
}

/// Implements `publish sid txt (just ppid)` (reply creation): resolves the
/// session and, on the `ValidSession` witness, requires the parent post to be
/// `CanReadPost` (`spec/Twitter.agda:166-185`, decided by `can-read-post`,
/// lines 283-338): it must exist, be `live`, and be either `everyone`-visible
/// or `followers-only` with the session user following its author. A parent
/// failing any of these gives [`ReplyOutcome::Denied`] with nothing stored
/// (`Step.failed-reply`, lines 422-426, steps `before → before`). With no
/// valid session the outcome is [`ReplyOutcome::Expired`] (`Step.failed-access`,
/// lines 462-466). On success (`Step.successful-reply`, lines 399-420, with
/// `new-reply`, lines 211-215) one atomic INSERT stores the child — author =
/// the session's username, the given text, status `live`, `parent_id` = the
/// parent — with the visibility `new-reply` prescribes: an `everyone` parent
/// yields the replying account's `Account.default-visibility`, a
/// `followers-only` parent yields `followers-only` (a reply is never public to
/// a private parent), and the derived `likes`/`replies` are empty (the fresh
/// pid comes from the `AUTOINCREMENT` allocator, `PostIsNew`-style freshness).
///
/// Matching proofs: `ImplProofs.reply-prepends-to-parent-replies`,
/// `ImplProofs.reply-preserves-rest-of-world`,
/// `ImplProofs.reply-prepends-newest-first`, `ImplProofs.reply-has-fresh-pid`.
pub fn reply(
	conn: &mut SqliteConnection,
	sid: i64,
	text: &str,
	parent_pid: i64,
) -> QueryResult<ReplyOutcome> {
	use crate::schema::follows;
	use crate::sessions::{SessionOutcome, resolve_session};

	// `Step.failed-access`: no valid session ⇒ result `expired`, world
	// unchanged (`before → before`). Return before touching any table, so the
	// Expired path writes nothing.
	let SessionOutcome::Active { username, account } = resolve_session(conn, sid)? else {
		return Ok(ReplyOutcome::Expired);
	};

	// `Step.failed-reply`: the parent must be `CanReadPost`. Absent
	// (`World.post-at before ppid ≡ nothing`) or `deleted` ⇒ unreadable
	// (`ImplProofs.not-can-read-post-missing` / `not-can-read-post-deleted`).
	let parent: Option<Post> = posts::table
		.filter(posts::id.eq(parent_pid))
		.first::<Post>(conn)
		.optional()?;
	let Some(parent) = parent else {
		return Ok(ReplyOutcome::Denied);
	};
	if parent.status != PostStatus::Live {
		return Ok(ReplyOutcome::Denied);
	}

	// `post-is-private` (`spec/Twitter.agda:171-178`): a `followers-only`
	// parent is readable only when the session user follows its author
	// (`World.follows user author ≡ true`); `post-is-public` needs no follow
	// check.
	if parent.visibility == Visibility::FollowersOnly {
		let followed: i64 = follows::table
			.filter(follows::follower.eq(&username))
			.filter(follows::followee.eq(&parent.author))
			.count()
			.get_result(conn)?;
		if followed == 0 {
			return Ok(ReplyOutcome::Denied);
		}
	}

	// `Step.successful-reply` + `new-reply` (lines 211-215): one atomic INSERT
	// of the child. `new-reply` takes the visibility from the parent: an
	// `everyone` parent yields `Account.default-visibility` of the replying
	// account, a `followers-only` parent yields `followers-only` — so a reply
	// is never public to a private parent. `likes`/`replies` are derived
	// tables that no row references yet, so they are empty automatically, and
	// `parent_id = just parent_pid` puts the fresh pid at the head of the
	// parent's derived reply list (read back with `ORDER BY id DESC`).
	let visibility = match parent.visibility {
		Visibility::Everyone => account.default_visibility,
		Visibility::FollowersOnly => Visibility::FollowersOnly,
	};
	diesel::insert_into(posts::table)
		.values((
			posts::author.eq(username),
			posts::text.eq(text),
			posts::visibility.eq(visibility),
			posts::status.eq(PostStatus::Live),
			posts::parent_id.eq(Some(parent_pid)),
		))
		.execute(conn)?;

	// The `AUTOINCREMENT` allocator supplies the fresh pid (`PostIsNew`: the
	// pid was absent before and is present after).
	let pid = conn
		.last_insert_rowid()
		.expect("a successful INSERT always records a rowid")
		.get();
	Ok(ReplyOutcome::Created { pid })
}

/// The outcome of [`read_personal_timeline`], mirroring the only two
/// `Step` rules that conclude with `read-personal-timeline`
/// (`ImplProofs.private-timeline-never-denied`):
/// `Returned { pids }` is `returned-timeline pids`
/// (`Step.get-personal-timeline`), `Expired` is `expired`
/// (`Step.failed-access`, which leaves the world unchanged). There is no
/// `denied` outcome: every `denied` rule in the spec presupposes
/// `ValidSession` and mentions other commands.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TimelineOutcome {
	Returned { pids: Vec<i64> },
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

/// Implements `read-personal-timeline sid n` (`spec/Twitter.agda`): resolves
/// the session (via [`crate::sessions::resolve_session`]) and, on the
/// `ValidSession` witness, returns the poster's personal timeline —
///
/// - `Step.get-personal-timeline` (line 555): result
///   `returned-timeline (take n ∘ filterᵇ (follows-post-author before user)
///   ∘ filter (can-read-post before sid) ∘ World.newest-first $ before)`,
///   world **unchanged** (`before → before`).
/// - `Step.failed-access` (line 462): no valid session ⇒ result `expired`,
///   world unchanged — [`TimelineOutcome::Expired`], reading nothing else.
///
/// Derivation of the pipeline over the Diesel schema (read-only — no row is
/// mutated):
///
/// - `World.newest-first` is derived as `ORDER BY id DESC`
///   (`schema.rs:14-18`);
/// - `filter (can-read-post before sid)` (line 283) requires a valid session
///   (already resolved), an existing post, status `live`, and
///   (`everyone` ∨ (`followers-only` ∧ `follows user author`));
/// - `filterᵇ (follows-post-author before user)` (line 364) requires
///   `follows user author`.
///
/// Composition: live posts whose author the session user follows — the
/// `follows` join supplies the follows clause for both visibilities, so the
/// visibility clause is implied. The `follows` PK `(follower, followee)`
/// (`schema.rs:79-83`) guarantees no duplicate ids; `LIMIT n` is `take n`.
///
/// `n` must be non-negative (the spec's `n : Nat`; the route's parser rejects
/// a negative length), so `LIMIT n` never degenerates into SQLite's
/// "no limit" sentinel.
pub fn read_personal_timeline(
	conn: &mut SqliteConnection,
	sid: i64,
	n: i64,
) -> QueryResult<TimelineOutcome> {
	use crate::schema::follows;
	use crate::sessions::{SessionOutcome, resolve_session};

	// `Step.failed-access`: no valid session ⇒ result `expired`, world
	// unchanged (`before → before`). Return before querying anything else, so
	// the Expired path reads nothing but the session.
	let SessionOutcome::Active { username, .. } = resolve_session(conn, sid)? else {
		return Ok(TimelineOutcome::Expired);
	};

	// `Step.get-personal-timeline`'s pipeline, as one read-only query:
	//
	// - `World.newest-first` → `ORDER BY posts.id DESC`;
	// - `filter (can-read-post before sid)` → the session is valid (resolved
	//   above), the post exists (the join's left side), status `live`
	//   (`posts.status = 'live'`), and (`everyone` ∨ (`followers-only` ∧
	//   `follows user author`));
	// - `filterᵇ (follows-post-author before user)` → `follows user author`,
	//   i.e. the inner join `posts.author = follows.followee` restricted to
	//   `follows.follower = username` — which also supplies the followers-only
	//   clause, so the visibility filter is implied and need not be repeated;
	// - `take n` → `LIMIT n`.
	//
	// The `follows` PK `(follower, followee)` makes the join duplicate-free
	// for a fixed follower, so `posts.id` stays unique (`World.no-duplicate-posts`).
	let pids = posts::table
		.inner_join(follows::table.on(posts::author.eq(follows::followee)))
		.filter(follows::follower.eq(username))
		.filter(posts::status.eq(PostStatus::Live))
		.select(posts::id)
		.order(posts::id.desc())
		.limit(n)
		.load::<i64>(conn)?;

	Ok(TimelineOutcome::Returned { pids })
}

/// Implements `read-global-timeline msid n` (`spec/Twitter.agda:566-581`), the
/// read-only query behind the global timeline. All three rules that conclude
/// with `read-global-timeline` step `before → before`, so nothing is written:
///
/// - `Step.get-private-global-timeline` (line 566), for `Some sid` with a
///   `ValidSession` witness: result
///   `returned-timeline (take n ∘ filter (can-read-post before sid) ∘
///   World.newest-first $ before)` — note there is **no**
///   `follows-post-author` filter, unlike the personal timeline.
/// - `Step.get-public-global-timeline` (line 576), for `nothing`: result
///   `returned-timeline (take n ∘ filter (is-post-public before) ∘
///   World.newest-first $ before)`.
/// - `Step.failed-access` (line 462), for `Some sid` with no valid session:
///   [`TimelineOutcome::Expired`], reading nothing else.
///
/// `can-read-post` (`spec/Twitter.agda:166-185`) holds for a post that exists,
/// is `live`, and is either `everyone`-visible or `followers-only` with
/// `follows user author`; `is-post-public` (`spec/Twitter.agda:340-348`) is the
/// `everyone ∧ live` case alone. `World.newest-first` is derived as
/// `ORDER BY id DESC` and `take n` as `LIMIT n`, exactly as in
/// [`read_personal_timeline`].
pub fn read_global_timeline(
	conn: &mut SqliteConnection,
	sid: Option<i64>,
	n: i64,
) -> QueryResult<TimelineOutcome> {
	use crate::schema::follows;
	use crate::sessions::{SessionOutcome, resolve_session};

	// `Step.get-public-global-timeline` (`msid = nothing`): `is-post-public`
	// selects live, `everyone`-visible posts, newest-first, truncated to `n`.
	let Some(sid) = sid else {
		let pids = posts::table
			.filter(posts::status.eq(PostStatus::Live))
			.filter(posts::visibility.eq(Visibility::Everyone))
			.select(posts::id)
			.order(posts::id.desc())
			.limit(n)
			.load::<i64>(conn)?;
		return Ok(TimelineOutcome::Returned { pids });
	};

	// `Step.failed-access`: no valid session ⇒ result `expired`, world
	// unchanged (`before → before`).
	let SessionOutcome::Active { username, .. } = resolve_session(conn, sid)? else {
		return Ok(TimelineOutcome::Expired);
	};

	// `Step.get-private-global-timeline`'s pipeline, as one read-only query:
	// `World.newest-first` → `ORDER BY posts.id DESC`;
	// `filter (can-read-post before sid)` → status `live` and (`everyone` ∨
	// (`followers-only` ∧ `follows user author`)); `take n` → `LIMIT n`.
	// The `EXISTS` subquery keeps the join out of the projection, so each post
	// id appears at most once (`World.no-duplicate-posts`).
	let pids = posts::table
		.filter(posts::status.eq(PostStatus::Live))
		.filter(
			posts::visibility
				.eq(Visibility::Everyone)
				.or(posts::visibility
					.eq(Visibility::FollowersOnly)
					.and(diesel::dsl::exists(
						follows::table
							.filter(follows::follower.eq(username))
							.filter(follows::followee.eq(posts::author)),
					))),
		)
		.select(posts::id)
		.order(posts::id.desc())
		.limit(n)
		.load::<i64>(conn)?;

	Ok(TimelineOutcome::Returned { pids })
}

/// The outcome of a single-post read, `Step.read-post`
/// (`spec/Twitter.agda:516-553`). The spec's two success results collapse:
/// `return-post p = returned-post author txt (length likes) replies`
/// (`spec/Twitter.agda:360-362`), so both are `Returned`; `denied` and
/// `expired` are `Denied` and `Expired`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PostReadOutcome {
	/// `returned-post author txt likes replies` — the post exists and is
	/// readable by the reader (`CanReadPost`, `read-post-logged-in`), or the
	/// anonymous read of a live `everyone`-visible post (`return-post`,
	/// `read-post-anonymously`).
	Returned {
		author: String,
		text: String,
		likes: usize,
		replies: usize,
	},
	/// `denied` — the post is absent (`cant-read-post-public`), `followers-only`
	/// and the reader does not follow its author (`cant-read-post-private`), or
	/// the post is `deleted` (`cant-read-post-private-deleted`).
	Denied,
	/// `expired` — a session was supplied but is not valid (`failed-access`).
	Expired,
}

/// Implements `Step.read-post` (`spec/Twitter.agda:516-553`): read one post by
/// id, the step behind `get-tweet` (`spec/Interface.agda:343-344`). Read-only —
/// every `read-post` rule steps `before → before`, so nothing is written:
///
/// - `Step.failed-access` (line 462): `Some sid` with no `ValidSession`
///   witness ⇒ [`PostReadOutcome::Expired`] (`extract-sid (read-post …) ≡
///   just sid`, line 194), reading nothing but the session.
/// - `Step.cant-read-post-public` (line 516): the post is absent
///   (`World.post-at before pid ≡ nothing`) ⇒ [`PostReadOutcome::Denied`].
/// - `Step.cant-read-post-private-deleted` (line 531): `Post.status post ≡
///   deleted` ⇒ [`PostReadOutcome::Denied`], whatever the visibility (`ImplProofs.followers-only≢everyone`
///   rules out the public branch of the readability decision).
/// - `Step.cant-read-post-private` (line 522): the post is `followers-only`
///   and the session user does not follow its author ⇒ [`PostReadOutcome::Denied`]
///   (`ImplProofs.not-can-read-post-unfollowed-followers-only`).
/// - `Step.read-post-logged-in` (line 538): the post is readable —
///   `CanReadPost`, decided by `can-read-post` (lines 283-338): it exists, is
///   `live`, and is either `everyone`-visible (`post-is-public`) or
///   `followers-only` with `World.follows user author ≡ true`
///   (`post-is-private`) — ⇒ [`PostReadOutcome::Returned`] with the author,
///   text, like count (`length (Post.likes post)`) and reply count
///   (`Post.replies`). The decision's soundness and completeness are
///   `ImplProofs.can-read-post-sound` / `ImplProofs.can-read-post-complete`.
/// - `Step.read-post-anonymously` (line 548): `nothing` sid with a post that
///   exists, is `everyone`-visible and `live` ⇒ [`PostReadOutcome::Returned`] (`return-post`
///   collapses to `returned-post`, lines 360-362). No other anonymous rule
///   concludes, so every other anonymous read has no `Step` transition and is
///   mapped to [`PostReadOutcome::Denied`].
pub fn read_post(
	conn: &mut SqliteConnection,
	msid: Option<i64>,
	pid: i64,
) -> QueryResult<PostReadOutcome> {
	use crate::schema::follows;
	use crate::sessions::{SessionOutcome, resolve_session};

	// `Step.read-post-anonymously` (`msid = nothing`): the only anonymous
	// rule, firing exactly when the post exists, is `everyone`-visible and
	// `live` — the `is-post-public` decision (lines 340-352) — and returning
	// `return-post p = returned-post author txt (length likes) replies`.
	let Some(sid) = msid else {
		let post = posts::table
			.filter(posts::id.eq(pid))
			.filter(posts::visibility.eq(Visibility::Everyone))
			.filter(posts::status.eq(PostStatus::Live))
			.first::<Post>(conn)
			.optional()?;
		let Some(post) = post else {
			return Ok(PostReadOutcome::Denied);
		};
		return Ok(PostReadOutcome::Returned {
			author: post.author,
			text: post.text,
			likes: like_count(conn, pid)?,
			replies: reply_count(conn, pid)?,
		});
	};

	// `Step.failed-access`: no valid session ⇒ result `expired`, world
	// unchanged. Return before touching any post table, so the Expired path
	// reads nothing but the session.
	let SessionOutcome::Active { username, .. } = resolve_session(conn, sid)? else {
		return Ok(PostReadOutcome::Expired);
	};

	// `World.post-at` lookup for `pid`; `Step.cant-read-post-public`: absent
	// ⇒ `denied`.
	let Some(post) = posts::table
		.filter(posts::id.eq(pid))
		.first::<Post>(conn)
		.optional()?
	else {
		return Ok(PostReadOutcome::Denied);
	};

	// `Step.cant-read-post-private-deleted`: `deleted` ⇒ `denied`, whatever
	// the visibility.
	if post.status == PostStatus::Deleted {
		return Ok(PostReadOutcome::Denied);
	}

	// The post is `live`. `can-read-post`'s followers-only branch
	// (`post-is-private`, lines 316-338): readable exactly when the session
	// user follows the author; otherwise `Step.cant-read-post-private`. The
	// `everyone` branch (`post-is-public`) needs no follow check.
	if post.visibility == Visibility::FollowersOnly {
		let followed: i64 = follows::table
			.filter(follows::follower.eq(&username))
			.filter(follows::followee.eq(&post.author))
			.count()
			.get_result(conn)?;
		if followed == 0 {
			return Ok(PostReadOutcome::Denied);
		}
	}

	// `Step.read-post-logged-in`: `CanReadPost` holds ⇒ `returned-post author
	// txt (length likes) replies`. `Post.likes` is the derived `likes` table
	// and `Post.replies` the derived `posts.parent_id` list.
	Ok(PostReadOutcome::Returned {
		author: post.author,
		text: post.text,
		likes: like_count(conn, pid)?,
		replies: reply_count(conn, pid)?,
	})
}

/// `length (Post.likes post)`: the rows of the derived `likes` table for
/// `pid`. The composite PK `(post_id, username)` enforces
/// `World.no-duplicate-likes`, so the row count is the list length.
fn like_count(conn: &mut SqliteConnection, pid: i64) -> QueryResult<usize> {
	use crate::schema::likes;
	likes::table
		.filter(likes::post_id.eq(pid))
		.count()
		.get_result::<i64>(conn)
		.map(|n| n as usize)
}

/// The length of `Post.replies post`: the derived list of posts whose
/// `parent_id` is `pid` (the self-referencing FK and the `parent_id <> id`
/// CHECK enforce `World.only-valid-replies`).
fn reply_count(conn: &mut SqliteConnection, pid: i64) -> QueryResult<usize> {
	posts::table
		.filter(posts::parent_id.eq(pid))
		.count()
		.get_result::<i64>(conn)
		.map(|n| n as usize)
}

#[cfg(test)]
mod tests {
	use std::path::Path;

	use diesel::prelude::*;
	use diesel::sqlite::SqliteConnection;

	use super::{Post, PostStatus, PublishOutcome, ReplyOutcome, publish, reply};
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

	/// Seed one post under an explicit id: a post that is already in
	/// `World.post-at` (and hence in `World.newest-first`) before any publish.
	fn seed_post(conn: &mut SqliteConnection, id: i64) {
		diesel::insert_into(posts::table)
			.values((
				posts::id.eq(id),
				posts::author.eq("bob"),
				posts::text.eq("pre-existing"),
				posts::visibility.eq(Visibility::Everyone),
				posts::status.eq(PostStatus::Live),
				posts::parent_id.eq(None::<i64>),
			))
			.execute(conn)
			.expect("seed post");
	}

	/// `World.no-duplicate-posts` on an id list: no id occurs twice.
	fn unique(xs: &[i64]) -> bool {
		let mut seen = std::collections::BTreeSet::new();
		xs.iter().all(|x| seen.insert(*x))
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

	/// The derived `World.newest-first` of `spec/Twitter.agda`: the ids of all
	/// stored posts, newest first — `SELECT id FROM posts ORDER BY id DESC`.
	///
	/// `World.newest-first` is a component of the spec's `World` record, mutated
	/// by `Step.successful-post` (`pid ∷ World.newest-first before ≡
	/// World.newest-first after`) and read by the timeline rules. Reading it
	/// back in id-descending order is what reproduces the spec's prepend order
	/// over a sequence: `ImplProofs.chain-newest-first` states the fold,
	/// `ImplProofs.chain-newest-first-unique` that the list stays
	/// duplicate-free. Posts are never removed (`reap-tombstones` is commented
	/// out in the spec and `delete` only flips `status`), so no filter belongs
	/// here.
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

	/// Mirrors `ImplProofs.reply-prepends-to-parent-replies`,
	/// `ImplProofs.reply-preserves-rest-of-world`,
	/// `ImplProofs.reply-prepends-newest-first`, and
	/// `ImplProofs.reply-has-fresh-pid`: replying to a post prepends the fresh
	/// pid to the parent's derived `Post.replies` list, prepends the pid to
	/// `World.newest-first`, and leaves every other post row unchanged.
	#[test]
	fn reply_prepends_pid_to_parent_replies_and_preserves_other_posts() {
		let mut conn = mem();
		seed_account(&mut conn, "alice", "pw1", Visibility::Everyone);
		seed_session(&mut conn, 1, "alice", SessionStatus::Active);
		seed_post(&mut conn, 1);
		diesel::insert_into(posts::table)
			.values((
				posts::id.eq(2),
				posts::author.eq("bob"),
				posts::text.eq("old reply"),
				posts::visibility.eq(Visibility::Everyone),
				posts::status.eq(PostStatus::Live),
				posts::parent_id.eq(Some(1)),
			))
			.execute(&mut conn)
			.expect("seed existing reply");
		seed_post(&mut conn, 3);
		let posts_before = all_posts(&mut conn);
		let newest_before = newest_first(&mut conn);
		assert_eq!(replies_of(&mut conn, 1), vec![2]);

		let outcome = reply(&mut conn, 1, "new reply", 1)
			.expect("replying with a valid session must not error");
		let ReplyOutcome::Created { pid } = outcome else {
			panic!("a valid reply must create a post (Step.successful-reply)")
		};
		assert_eq!(
			replies_of(&mut conn, 1),
			vec![pid, 2],
			"the fresh pid is prepended to the parent's derived replies"
		);
		let mut expected_newest_first = vec![pid];
		expected_newest_first.extend_from_slice(&newest_before);
		assert_eq!(newest_first(&mut conn), expected_newest_first);
		let posts_after = all_posts(&mut conn);
		assert!(
			posts_after
				.iter()
				.filter(|p| p.id != pid)
				.eq(posts_before.iter()),
			"every other post row is unchanged"
		);
	}

	/// Mirrors `ImplProofs.published-tweet-has-fresh-pid`,
	/// `ImplProofs.successive-publishes-allocate-distinct-pids`, and the
	/// sequence lemmas `ImplProofs.chain-pids-distinct` /
	/// `ImplProofs.chain-newest-first`: successive publishes get fresh,
	/// strictly ascending pids, each post is stored (`PostIsNew`), and the
	/// derived `newest-first` (`ORDER BY id DESC`) reproduces the spec's
	/// prepend order (`pidₙ₋₁ ∷ … ∷ pid₀`), read back with
	/// `SELECT id FROM posts ORDER BY id DESC`.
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
			if let Some(previous) = pids.last() {
				assert!(
					pid > *previous,
					"the AUTOINCREMENT allocator hands out ascending ids \
					 (newest-first is ORDER BY id DESC)"
				);
			}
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

	/// The sequence version of the ordering, on a non-empty world: publishing
	/// onto a `newest-first` that already holds posts folds the spec's prepend
	/// clause over the whole sequence
	/// (`ImplProofs.chain-newest-first`:
	/// `newest-first after ≡ prepend-all pids (newest-first before)`), and the
	/// list stays duplicate-free (`ImplProofs.chain-newest-first-unique`, i.e.
	/// `World.no-duplicate-posts` survives n prepends). The pre-existing posts
	/// have older (smaller) ids, so `ORDER BY id DESC` lists them after the
	/// freshly published ones, in descending id order.
	#[test]
	fn successive_publishes_prepend_onto_existing_world() {
		let mut conn = mem();
		register(&mut conn, "alice", "secret").expect("register alice");
		seed_session(&mut conn, 1, "alice", SessionStatus::Active);

		// A pre-existing world: three posts with explicit (older) ids.
		for id in [4, 2, 9] {
			seed_post(&mut conn, id);
		}
		let seeded = newest_first(&mut conn);
		assert_eq!(seeded, vec![9, 4, 2], "ORDER BY id DESC over the seed");

		let mut pids = Vec::new();
		for text in ["a", "b", "c", "d"] {
			let PublishOutcome::Created { pid } = publish(&mut conn, 1, text).expect("publish")
			else {
				panic!("a valid session must create a post")
			};
			assert!(
				!seeded.contains(&pid) && !pids.contains(&pid),
				"every pid must be fresh (PostIsNew.was-absent)"
			);
			assert!(
				pid > *seeded.iter().max().expect("seeded world is non-empty"),
				"the allocator never reuses or reorders an existing id"
			);
			if let Some(previous) = pids.last() {
				assert!(pid > *previous, "pids ascend with each publish");
			}
			pids.push(pid);
		}

		// `prepend-all pids (newest-first before)`.
		let mut expected = pids.iter().rev().cloned().collect::<Vec<i64>>();
		expected.extend_from_slice(&seeded);
		let newest = newest_first(&mut conn);
		assert_eq!(newest, expected, "the spec's prepend fold");
		assert!(
			unique(&newest),
			"newest-first stays duplicate-free over the whole sequence"
		);
	}

	/// The program must be reentrant: a post published on a persistent database
	/// must still be there after re-establishing the connection — stored at its
	/// pid with the `new-post` fields, and its pid still a member of the derived
	/// `World.newest-first` (`Step.successful-post`'s prepend clause).
	///
	/// Spec content: `ImplProofs.published-post-survives-restart` — a post
	/// written before serving survives database re-establishment; the property
	/// test is `bootstrap_persists_published_post`.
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
		let newest = newest_first(&mut conn);
		assert!(
			newest.contains(&pid),
			"the post must still be in newest-first after re-establishment"
		);
		std::fs::remove_dir_all(db.parent().expect("db has a parent")).ok();
	}

	/// Persist-before-serving across two restarts, with a pre-existing world:
	/// a post published *before* the server starts serving is committed by
	/// `publish` itself (one autocommitted INSERT, no in-memory cache), so both
	/// the earlier post and the published one are still there when a fresh
	/// connection re-establishes the file — `World.post-at after' pid ≢ nothing`
	/// and `pid ∈ World.newest-first after'` for each, and the published pid
	/// heads the derived `newest-first` in front of the pre-existing world.
	///
	/// Spec content: `ImplProofs.published-post-survives-restart` (the created
	/// post) and `ImplProofs.migration-preserves-post-invariants` (the
	/// pre-existing world, unchanged by the reentrant startup); the property
	/// test over arbitrary stored worlds is
	/// `bootstrap_persists_published_post`.
	#[test]
	fn published_post_survives_reentrant_startup() {
		let db = temp_db("posts-persist-before-serving");
		let pid;
		{
			let mut conn = establish(&db).expect("first establish");
			register(&mut conn, "alice", "secret").expect("register");
			seed_session(&mut conn, 1, "alice", SessionStatus::Active);
			seed_post(&mut conn, 1);
			let PublishOutcome::Created { pid: created } =
				publish(&mut conn, 1, "served").expect("publish")
			else {
				panic!("a valid session must create a post")
			};
			pid = created;
		}

		// Two restarts: each re-establishment must be the identity on the
		// stored world.
		for _ in 0..2 {
			let mut conn = establish(&db).expect("reentrant establish");
			let served = post_at(&mut conn, pid).expect("the served post must be stored");
			assert_eq!(served.author, "alice");
			assert_eq!(served.text, "served");
			assert_eq!(served.status, PostStatus::Live);
			assert!(
				post_at(&mut conn, 1).is_some(),
				"the pre-existing post must survive too"
			);
			let newest = newest_first(&mut conn);
			assert_eq!(
				newest.first(),
				Some(&pid),
				"the served post heads newest-first"
			);
			assert_eq!(newest, vec![pid, 1], "prepend across the restart");
		}
		std::fs::remove_dir_all(db.parent().expect("db has a parent")).ok();
	}
}
