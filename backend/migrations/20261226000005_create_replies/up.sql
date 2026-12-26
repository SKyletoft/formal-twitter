CREATE TABLE IF NOT EXISTS replies (
    parent_id INTEGER NOT NULL REFERENCES posts(id),
    child_id INTEGER NOT NULL UNIQUE REFERENCES posts(id),
    PRIMARY KEY (parent_id, child_id),
    CHECK (parent_id <> child_id)
) STRICT;
