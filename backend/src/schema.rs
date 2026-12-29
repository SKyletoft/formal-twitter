//! Diesel schema for the entities of `spec/Twitter.agda`.
//!
//! Entity → table mapping (the spec's `World` record, instantiated with
//! `LoginToken`/`TweetId` from `spec/Interface.agda`):
//!
//! | Spec entity                       | Table                                          |
//! |-----------------------------------|------------------------------------------------|
//! | `Account` (`account-at`)          | `accounts(username PK, password, default_visibility)` |
//! | `Post` (`post-at`)                | `posts(id PK AUTOINCREMENT, author, text, visibility, status, parent_id)` |
//! | `Post.likes`                      | `likes(post_id, username)`, PK `(post_id, username)` |
//! | `World.follows`                   | `follows(follower, followee)`, PK `(follower, followee)` |
//! | `SessionStatus` (`session-at`)    | `sessions(id PK AUTOINCREMENT, username, status)` |
//!
//! `World.newest-first` is derived, not stored: `SELECT id FROM posts ORDER BY
//! id DESC`. Since posts are never removed (`reap-tombstones` is commented out
//! in the spec; `delete` only flips `status`), every post row is permanently
//! in `newest-first`, and monotonic `AUTOINCREMENT` ids make the derived order
//! equal the spec's prepend order.
//!
//! Spec invariant → DB mechanism (proved in `ImplProofs.agda`):
//!
//! - `no-duplicate-posts` (`uniq newest-first`): `posts.id` PK + fresh ids
//!   (`publish-preserves-no-duplicate-posts`).
//! - `no-duplicate-likes`: `likes` composite PK (`like-preserves-no-duplicate-likes`).
//! - `no-duplicate-replies` / `only-valid-replies`: `posts.parent_id` FK +
//!   row CHECK `parent_id <> id`; uniqueness is automatic because ids are unique.
//! - enum-like `Visibility` / `PostStatus` / `SessionStatus`: TEXT + CHECK;
//!   `unused` is row-absence in `sessions`, not a stored value.
//! - fresh-id requirements (`PostIsNew`, `CreateNew`, login's `unused`):
//!   `AUTOINCREMENT` never reuses ids (see `ImplProofs.post-is-new-≢-absent`).
//!
//! Deliberate omissions: no FK from `follows.followee` (the spec's
//! `follow`/`unfollow` rules require no existence check on the followee), and
//! no FKs from `posts.author` / `likes.username` / `sessions.username`
//! (account existence is guaranteed behaviorally by `ValidSession` and
//! `only-valid-sessions`; accounts are never deleted). The schema must never
//! reject a legal spec state.

diesel::table! {
	/// `World.account-at : String → Maybe Account`; `Step.create-account`
	/// always registers with `everyone` (the column default).
	accounts (username) {
		username -> Text,
		password -> Text,
		default_visibility -> Text,
	}
}

diesel::table! {
	/// `World.post-at : PostId → Maybe Post`. `id` is allocated by
	/// `AUTOINCREMENT` (never reused), so `ORDER BY id DESC` reproduces the
	/// spec's prepend-ordered `newest-first`. `parent_id` implements
	/// `Post.parent`; a row CHECK forbids `parent_id = id`
	/// (`World.only-valid-replies`: `child-pid ≢ parent-pid`).
	posts (id) {
		id -> BigInt,
		author -> Text,
		text -> Text,
		visibility -> Text,
		status -> Text,
		parent_id -> Nullable<BigInt>,
	}
}

diesel::table! {
	/// `Post.likes` as a set; the composite PK enforces
	/// `World.no-duplicate-likes` (`uniq (Post.likes post)`). Only the like
	/// count is exposed by `returned-post`, so order is irrelevant.
	likes (post_id, username) {
		post_id -> BigInt,
		username -> Text,
	}
}

diesel::table! {
	/// `World.follows : String → String → Bool`; absence of a row means
	/// `false`. No FK on `followee`: the spec permits following nonexistent
	/// users (`Step.follow-user` has no existence check).
	follows (follower, followee) {
		follower -> Text,
		followee -> Text,
	}
}

diesel::table! {
	/// `World.session-at : SessionId → SessionStatus`. A row with status
	/// `active`/`revoked` means the session is used; an absent row means
	/// `unused` (`World.only-used-sids`). `Step.session-timeout` revokes all
	/// active sessions in one sweep, so no expiry timestamps are stored.
	/// Ids are `AUTOINCREMENT`: a revoked id is never reused, matching
	/// `login`'s requirement `session-at sid ≡ unused`.
	sessions (id) {
		id -> BigInt,
		username -> Text,
		status -> Text,
	}
}

diesel::joinable!(likes -> posts (post_id));

// The personal-timeline query (`Step.get-personal-timeline`,
// `posts.rs::read_personal_timeline`) joins `posts` to `follows` on
// `posts.author = follows.followee` (`follows-post-author` / `can-read-post`'s
// follows clause). There is deliberately no FK here (the spec permits following
// nonexistent users, and `follows` has no FK on either side), so the join is
// declared with an explicit `.on()` condition instead of `joinable!`, and this
// `allow_tables_to_appear_in_same_query!` is the query-level permission Diesel
// needs — it changes no schema or migration.
diesel::allow_tables_to_appear_in_same_query!(posts, follows);

// The `posts.parent_id → posts.id` self-reference is a foreign key in SQL but
// has no `joinable!` declaration: diesel cannot generate a self-join
// relationship for a table with itself, and no query needs to join `posts`
// with itself (replies are derived by filtering `parent_id`).
