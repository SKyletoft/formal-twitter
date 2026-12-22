CREATE TABLE IF NOT EXISTS accounts (
    username TEXT NOT NULL PRIMARY KEY,
    password TEXT NOT NULL,
    default_visibility TEXT NOT NULL
        CHECK (default_visibility IN ('everyone', 'followers-only'))
);

CREATE TABLE IF NOT EXISTS sessions (
    session_id TEXT NOT NULL PRIMARY KEY,
    username TEXT NULL REFERENCES accounts(username)
        ON DELETE RESTRICT ON UPDATE RESTRICT
);

CREATE INDEX IF NOT EXISTS sessions_username_idx ON sessions(username);
