-- Run on every start, so it has to leave an existing database as it is.
PRAGMA busy_timeout = 10000;
PRAGMA journal_mode = WAL;
PRAGMA foreign_keys = ON;

CREATE TABLE IF NOT EXISTS accounts (
	username               TEXT    NOT NULL PRIMARY KEY,
	password               TEXT    NOT NULL,
	default_followers_only BOOLEAN NOT NULL DEFAULT FALSE
);

-- A token without a row is unused.  Rows are kept when revoked so that no token
-- is ever issued twice.
CREATE TABLE IF NOT EXISTS sessions (
	token    TEXT    NOT NULL PRIMARY KEY,
	username TEXT    NOT NULL REFERENCES accounts (username),
	revoked  BOOLEAN NOT NULL DEFAULT FALSE
);

-- Ids only ever grow, so newest first is descending id.  The replies of a post
-- are the rows that have it as their parent.
CREATE TABLE IF NOT EXISTS posts (
	id             INTEGER NOT NULL PRIMARY KEY AUTOINCREMENT,
	author         TEXT    NOT NULL REFERENCES accounts (username),
	text           TEXT    NOT NULL,
	followers_only BOOLEAN NOT NULL,
	deleted        BOOLEAN NOT NULL DEFAULT FALSE,
	parent         INTEGER REFERENCES posts (id) CHECK (parent < id)
);
CREATE INDEX IF NOT EXISTS posts_by_parent ON posts (parent);

CREATE TABLE IF NOT EXISTS likes (
	post     INTEGER NOT NULL REFERENCES posts (id),
	username TEXT    NOT NULL REFERENCES accounts (username),
	PRIMARY KEY (post, username)
) WITHOUT ROWID;

-- The specification lets anyone follow a name nobody has registered yet, so
-- followee is deliberately not a foreign key.
CREATE TABLE IF NOT EXISTS follows (
	follower TEXT NOT NULL REFERENCES accounts (username),
	followee TEXT NOT NULL,
	PRIMARY KEY (follower, followee)
) WITHOUT ROWID;

-- When sessions last timed out, in seconds since the epoch.
CREATE TABLE IF NOT EXISTS clock (
	id           INTEGER NOT NULL PRIMARY KEY CHECK (id = 0),
	last_timeout BIGINT  NOT NULL
);
