CREATE TABLE accounts_migrated (
    username TEXT NOT NULL COLLATE BINARY PRIMARY KEY,
    password TEXT NOT NULL,
    default_visibility TEXT NOT NULL
        CHECK (default_visibility IN ('everyone', 'followers_only'))
) STRICT;
INSERT INTO accounts_migrated (username, password, default_visibility)
    SELECT username, password, default_visibility FROM accounts;
DROP TABLE accounts;
ALTER TABLE accounts_migrated RENAME TO accounts;
