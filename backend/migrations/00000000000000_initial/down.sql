DROP INDEX IF EXISTS idx_sessions_status;
DROP INDEX IF EXISTS idx_likes_username;
DROP INDEX IF EXISTS idx_posts_status;
DROP INDEX IF EXISTS idx_posts_parent;
DROP INDEX IF EXISTS idx_posts_author;

DROP TABLE IF EXISTS sessions;
DROP TABLE IF EXISTS follows;
DROP TABLE IF EXISTS likes;
DROP TABLE IF EXISTS posts;
DROP TABLE IF EXISTS accounts;