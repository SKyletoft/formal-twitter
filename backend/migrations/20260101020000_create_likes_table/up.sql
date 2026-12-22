CREATE TABLE likes (
  post_id  INTEGER NOT NULL REFERENCES posts(id),
  username TEXT    NOT NULL REFERENCES accounts(username),
  PRIMARY KEY (post_id, username)
);