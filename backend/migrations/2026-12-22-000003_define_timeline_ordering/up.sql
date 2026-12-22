CREATE TABLE IF NOT EXISTS timeline_order (
    post_id TEXT NOT NULL PRIMARY KEY
        REFERENCES posts(post_id)
        ON DELETE RESTRICT ON UPDATE RESTRICT,
    rank INTEGER NOT NULL UNIQUE CHECK (rank > 0)
);

CREATE TABLE IF NOT EXISTS timeline_order_migrations (
    migration TEXT NOT NULL PRIMARY KEY
);

-- Legacy databases created before `timeline_order` have no persisted order.
-- Backfill them once, in insertion (rowid) order. The marker table makes this
-- backfill a one-time operation: later startups re-run this script, and posts
-- intentionally absent from `timeline_order` must not be re-added.
INSERT OR IGNORE INTO timeline_order (post_id, rank)
SELECT posts.post_id,
       (SELECT COALESCE(MAX(rank), 0) FROM timeline_order)
         + ROW_NUMBER() OVER (ORDER BY posts.rowid)
FROM posts
WHERE NOT EXISTS (
    SELECT 1 FROM timeline_order_migrations
    WHERE migration = 'timeline_order_backfill_v1'
)
AND NOT EXISTS (
    SELECT 1 FROM timeline_order
    WHERE timeline_order.post_id = posts.post_id
);

INSERT OR IGNORE INTO timeline_order_migrations (migration)
VALUES ('timeline_order_backfill_v1');

CREATE INDEX IF NOT EXISTS posts_author_live_idx
    ON posts(author, post_id) WHERE status = 'live';

CREATE INDEX IF NOT EXISTS posts_everyone_live_idx
    ON posts(post_id) WHERE status = 'live' AND visibility = 'everyone';

CREATE INDEX IF NOT EXISTS posts_live_idx
    ON posts(post_id) WHERE status = 'live';
