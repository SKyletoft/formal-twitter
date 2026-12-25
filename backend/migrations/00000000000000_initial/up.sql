-- Initial schema for the entities of `spec/Twitter.agda`.
--
-- Design notes (see `src/schema.rs` for the entity mapping):
--
-- * Enum-like spec types (`Visibility`, `PostStatus`, `SessionStatus`) are
--   stored as TEXT with CHECK constraints, so illegal states are
--   unrepresentable. `SessionStatus.unused` is row-absence in `sessions`.
-- * `posts.id` / `sessions.id` use AUTOINCREMENT so ids are monotonic and
--   never reused (`spec/Helpers.agda` `CreateNew`, `PostIsNew`, and
--   `login`'s `session-at sid ≡ unused` requirement). Monotonic ids make the
--   derived `World.newest-first` (`SELECT id FROM posts ORDER BY id DESC`) and
--   the derived reply list equal to the spec's prepend-ordered lists.
-- * Foreign keys exist only where the spec structurally guarantees the
--   reference (`posts.parent_id`, `likes.post_id`). There is deliberately no
--   FK on `follows.followee` (the spec's follow/unfollow rules perform no
--   existence check) and no FKs from `posts.author` / `likes.username` /
--   `sessions.username` (account existence is guaranteed behaviorally by
--   `ValidSession` and `World.only-valid-sessions`, and accounts are never
--   deleted). The schema must never reject a legal spec state.
-- * `PRAGMA foreign_keys = ON` is per-connection, so it is issued by
--   `db::establish` rather than here.

CREATE TABLE accounts (
	username           TEXT NOT NULL PRIMARY KEY,
	password           TEXT NOT NULL,
	default_visibility TEXT NOT NULL DEFAULT 'everyone'
	                               CHECK (default_visibility IN ('everyone', 'followers-only'))
);

CREATE TABLE posts (
	id         INTEGER PRIMARY KEY AUTOINCREMENT,
	author     TEXT NOT NULL,
	text       TEXT NOT NULL,
	visibility TEXT NOT NULL CHECK (visibility IN ('everyone', 'followers-only')),
	status     TEXT NOT NULL CHECK (status IN ('live', 'deleted')),
	parent_id  INTEGER REFERENCES posts(id),
	-- World.only-valid-replies: a reply's parent is never itself.
	CHECK (parent_id IS NULL OR parent_id <> id)
);

CREATE TABLE likes (
	post_id  INTEGER NOT NULL REFERENCES posts(id),
	username TEXT NOT NULL,
	-- World.no-duplicate-likes: uniq (Post.likes post)
	PRIMARY KEY (post_id, username)
);

CREATE TABLE follows (
	follower TEXT NOT NULL,
	followee TEXT NOT NULL,
	PRIMARY KEY (follower, followee)
);

CREATE TABLE sessions (
	id       INTEGER PRIMARY KEY AUTOINCREMENT,
	username TEXT NOT NULL,
	status   TEXT NOT NULL CHECK (status IN ('active', 'revoked'))
);

CREATE INDEX idx_posts_author ON posts(author);
CREATE INDEX idx_posts_parent ON posts(parent_id);
CREATE INDEX idx_posts_status ON posts(status, visibility);
CREATE INDEX idx_likes_username ON likes(username);
CREATE INDEX idx_sessions_status ON sessions(status);