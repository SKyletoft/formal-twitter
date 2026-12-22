//! Diesel schema, mirroring the `migrations/` directory one-for-one. Each
//! table encodes a piece of `spec/Twitter.agda`:
//!
//! * `accounts` — one row per registered account. `username` is the primary
//!   key, so `World.create-account` can only succeed for a name that is not
//!   used yet (`failed-create-account` otherwise). `default_visibility`
//!   stores a `Visibility` as 0 (everyone) or 1 (followers-only);
//!   `CHECK (default_visibility IN (0, 1))` enforces that `Visibility` has
//!   exactly two constructors.
//! * `posts` — one row per post. `id` is `INTEGER PRIMARY KEY AUTOINCREMENT`,
//!   mirroring `new-pid : CreateNew PostId`: ids are never reused, which is
//!   what `World.only-used-pids` relies on. `author` and `parent` are foreign
//!   keys (`only-valid-posts`, `only-valid-replies`); a post's id does not
//!   exist before its insert, so `parent` can never be the post itself.
//!   `status` stores a `PostStatus` (0 live, 1 deleted): `delete-post` keeps
//!   the row as a tombstone. `visibility` stores a `Visibility`. Replies are
//!   derived from `parent`, newest first; `no-duplicate-replies` is proved as
//!   `s-replies-desc-uniq` in `ImplProofs.agda` and checked by
//!   `prop_post_at_lists_its_replies`.
//! * `sessions` — one row per used session id. A row exists exactly when the
//!   session id is used (`World.only-used-sids`): `id` is `AUTOINCREMENT`
//!   (`new-sid`), and `World.logout` keeps the row and sets `revoked` — a
//!   revoked session is still used, its id is never freed. `username` is a
//!   foreign key (`only-valid-sessions`).
//! * `follows` — primary key `(follower, followee)`: `World.follows` is a
//!   set, and duplicate `follow` commands collapse idempotently like
//!   `add-follower`. Both columns are foreign keys to `accounts`.
//! * `timelines` — primary key `post_id`: each post appears at most once
//!   (`World.no-duplicate-posts`, `uniq newest-first`); `seq` gives the
//!   newest-first ordering and `post_id` is a foreign key
//!   (`only-valid-posts`).
//!
//! * `likes` — primary key `(post_id, username)`: `World.no-duplicate-likes`
//!   (`uniq (Post.likes post)`), and `like-post` has no `user ∉ likes`
//!   precondition, so re-liking is idempotent and duplicate rows collapse
//!   like `INSERT OR IGNORE`. Both columns are foreign keys, so a like exists
//!   only for a stored post by a registered account (`only-valid-posts`,
//!   `only-valid-sessions` style). `post-at` reads them back ascending by
//!   username, a deterministic total order; the spec invariant is order-free.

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

diesel::allow_tables_to_appear_in_same_query!(accounts, posts, sessions, follows, timelines, likes,);

// One `joinable!` per table pair: each generates a `JoinTo` impl in both
// directions, so a second one between the same tables would conflict.
// `follows` has two foreign keys to `accounts`; the `followee` side joins
// explicitly with `.on()`. The posts self-join on `parent` uses
// `diesel::alias!` at the query site — a self-referential `joinable!` would
// generate the same impl twice.
diesel::joinable!(posts -> accounts (author));
diesel::joinable!(sessions -> accounts (username));
diesel::joinable!(follows -> accounts (follower));
diesel::joinable!(timelines -> posts (post_id));
diesel::joinable!(likes -> posts (post_id));
diesel::joinable!(likes -> accounts (username));
