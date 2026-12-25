-- Exact inverse of up.sql, scoped to this migration's objects. Note: with
-- foreign keys enforced, rolling back a database that has `likes` rows
-- referencing posts requires clearing those references first (the initial
-- migration's down.sql drops `likes` before `posts` for the same reason).
DROP INDEX IF EXISTS idx_posts_status;
DROP INDEX IF EXISTS idx_posts_parent;
DROP INDEX IF EXISTS idx_posts_author;
DROP TABLE IF EXISTS posts;