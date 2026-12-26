CREATE TABLE IF NOT EXISTS posts (
    id INTEGER NOT NULL PRIMARY KEY,
    author TEXT NOT NULL REFERENCES accounts(username),
    text TEXT NOT NULL,
    visibility TEXT NOT NULL
        CHECK (visibility IN ('everyone', 'followers_only')),
    status TEXT NOT NULL
        CHECK (status IN ('live', 'deleted')),
    parent_id INTEGER REFERENCES posts(id)
) STRICT;
