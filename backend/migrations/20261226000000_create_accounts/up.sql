CREATE TABLE IF NOT EXISTS accounts (
    username TEXT COLLATE BINARY PRIMARY KEY NOT NULL,
    password TEXT NOT NULL,
    default_visibility TEXT NOT NULL
);
