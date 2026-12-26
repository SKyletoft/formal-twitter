CREATE TABLE IF NOT EXISTS accounts (
    username TEXT NOT NULL COLLATE BINARY PRIMARY KEY,
    password TEXT NOT NULL,
    default_visibility TEXT NOT NULL
        CHECK (default_visibility IN ('everyone', 'followers_only'))
) STRICT;
