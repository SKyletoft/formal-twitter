CREATE TABLE IF NOT EXISTS posts (
    post_id TEXT NOT NULL PRIMARY KEY,
    author TEXT NOT NULL,
    text TEXT NOT NULL,
    visibility TEXT NOT NULL
        CHECK (visibility IN ('everyone', 'followers-only')),
    status TEXT NOT NULL
        CHECK (status IN ('live', 'deleted')),
    parent_id TEXT NULL
);

CREATE TABLE IF NOT EXISTS replies (
    parent_id TEXT NOT NULL REFERENCES posts(post_id)
        ON DELETE RESTRICT ON UPDATE RESTRICT,
    child_id TEXT NOT NULL REFERENCES posts(post_id)
        ON DELETE RESTRICT ON UPDATE RESTRICT,
    position INTEGER NOT NULL,
    PRIMARY KEY (parent_id, child_id),
    UNIQUE (parent_id, position),
    CHECK (parent_id <> child_id)
);

CREATE INDEX IF NOT EXISTS replies_child_idx ON replies(child_id);

CREATE TABLE IF NOT EXISTS likes (
    post_id TEXT NOT NULL REFERENCES posts(post_id)
        ON DELETE RESTRICT ON UPDATE RESTRICT,
    username TEXT NOT NULL,
    position INTEGER NOT NULL,
    PRIMARY KEY (post_id, username),
    UNIQUE (post_id, position)
);
