CREATE TABLE accounts (
  username           TEXT    PRIMARY KEY NOT NULL,
  password           TEXT    NOT NULL,
  default_visibility INTEGER NOT NULL CHECK (default_visibility IN (0, 1))
);

CREATE TABLE posts (
  id         INTEGER PRIMARY KEY AUTOINCREMENT,
  author     TEXT    NOT NULL REFERENCES accounts(username),
  text       TEXT    NOT NULL,
  visibility INTEGER NOT NULL CHECK (visibility IN (0, 1)),
  status     INTEGER NOT NULL CHECK (status IN (0, 1)),
  parent     INTEGER REFERENCES posts(id)
);
CREATE INDEX posts_author ON posts(author);

CREATE TABLE sessions (
  id       INTEGER PRIMARY KEY AUTOINCREMENT,
  username TEXT    NOT NULL REFERENCES accounts(username),
  revoked  INTEGER NOT NULL DEFAULT 0 CHECK (revoked IN (0, 1))
);

CREATE TABLE follows (
  follower TEXT NOT NULL REFERENCES accounts(username),
  followee TEXT NOT NULL REFERENCES accounts(username),
  PRIMARY KEY (follower, followee)
);

CREATE TABLE timelines (
  post_id INTEGER PRIMARY KEY REFERENCES posts(id),
  seq     INTEGER NOT NULL
);