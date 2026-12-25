-- Posts/tweets table for `record Post` of `spec/Twitter.agda` (the entity
-- mapping lives in `src/schema.rs`; there is no separate `tweets` table).
--
-- This migration is idempotent: on databases that already carry the `posts`
-- table from `00000000000000_initial`, `CREATE TABLE IF NOT EXISTS` and
-- `CREATE INDEX IF NOT EXISTS` make it a true no-op, so the program stays
-- reentrant and can start from an existing database (`db::establish`).
CREATE TABLE IF NOT EXISTS posts (
	id         INTEGER PRIMARY KEY AUTOINCREMENT,
	author     TEXT NOT NULL,
	text       TEXT NOT NULL,
	visibility TEXT NOT NULL CHECK (visibility IN ('everyone', 'followers-only')),
	status     TEXT NOT NULL CHECK (status IN ('live', 'deleted')),
	parent_id  INTEGER REFERENCES posts(id),
	-- World.only-valid-replies: a reply's parent is never itself.
	CHECK (parent_id IS NULL OR parent_id <> id)
);

CREATE INDEX IF NOT EXISTS idx_posts_author ON posts(author);
CREATE INDEX IF NOT EXISTS idx_posts_parent ON posts(parent_id);
CREATE INDEX IF NOT EXISTS idx_posts_status ON posts(status, visibility);