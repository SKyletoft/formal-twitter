//! SQLite persistence: schema, connection pool, and reentrant startup.
//!
//! The program must be reentrant and be able to start with an existing
//! database, so `DbPool::open` only ever creates tables that are missing
//! (`CREATE TABLE IF NOT EXISTS`) and never drops or migrates away data.
//!
//! Tokens are `u128`, which does not fit in SQLite's signed 64-bit integers,
//! so ids are stored as decimal TEXT. Creation order lives in a separate
//! monotonic `seq` column, which gives the spec's `newest-first` list.

use std::path::Path;
use std::sync::{Arc, Mutex, MutexGuard};
use std::time::Duration;

use diesel::connection::SimpleConnection;
use diesel::prelude::*;
use diesel::sql_query;

/// Session row statuses. `Unused` is the absence of a row, mirroring the
/// spec invariant `only-used-sids`: a token is in the used set once issued.
pub const SESSION_ACTIVE: i32 = 1;
pub const SESSION_REVOKED: i32 = 2;

// Timeline index rationale (measured with EXPLAIN QUERY PLAN on a 5000-row
// table): the anonymous global timeline seeks directly into
// (visibility, status, seq DESC) instead of scanning newest-first and
// filtering; the personal timeline drives from the follower's small follow
// list into (author, seq DESC), so a reader following nobody — or only
// ghosts — returns in O(follows) instead of scanning the whole posts table.
// All indexes are IF NOT EXISTS, so existing databases pick them up on the
// next open (reentrant).
const SCHEMA: &str = "\
CREATE TABLE IF NOT EXISTS accounts (
  username TEXT PRIMARY KEY,
  password TEXT NOT NULL,
  default_visibility INTEGER NOT NULL
);
CREATE TABLE IF NOT EXISTS sessions (
  token TEXT PRIMARY KEY,
  username TEXT,
  status INTEGER NOT NULL,
  expires_at INTEGER NOT NULL
);
CREATE TABLE IF NOT EXISTS posts (
  id TEXT PRIMARY KEY,
  author TEXT NOT NULL,
  text TEXT NOT NULL,
  visibility INTEGER NOT NULL,
  status INTEGER NOT NULL,
  parent TEXT,
  seq INTEGER NOT NULL
);
CREATE TABLE IF NOT EXISTS likes (
  post_id TEXT NOT NULL,
  username TEXT NOT NULL,
  PRIMARY KEY (post_id, username)
);
CREATE TABLE IF NOT EXISTS replies (
  parent_id TEXT NOT NULL,
  child_id TEXT NOT NULL,
  PRIMARY KEY (parent_id, child_id)
);
CREATE TABLE IF NOT EXISTS follows (
  follower TEXT NOT NULL,
  followee TEXT NOT NULL,
  PRIMARY KEY (follower, followee)
);
CREATE INDEX IF NOT EXISTS idx_posts_seq ON posts (seq DESC);
CREATE INDEX IF NOT EXISTS idx_replies_parent ON replies (parent_id);
CREATE INDEX IF NOT EXISTS idx_posts_public ON posts (visibility, status, seq DESC);
CREATE INDEX IF NOT EXISTS idx_posts_author ON posts (author, seq DESC);
";

/// A small fixed-size connection pool. SQLite with WAL allows one writer at
/// a time; `busy_timeout` makes concurrent writers queue instead of failing.
/// Cloning shares the same pool (Arc), so background tasks can join.
#[derive(Clone)]
pub struct DbPool {
	inner: Arc<Mutex<Vec<SqliteConnection>>>,
}

/// A pooled connection returned to the pool on drop.
pub struct PooledConn<'a> {
	conn: Option<SqliteConnection>,
	pool: &'a DbPool,
}

impl PooledConn<'_> {
	pub fn conn(&self) -> &SqliteConnection {
		self.conn.as_ref().expect("connection already returned")
	}

	pub fn conn_mut(&mut self) -> &mut SqliteConnection {
		self.conn.as_mut().expect("connection already returned")
	}
}

impl std::ops::Deref for PooledConn<'_> {
	type Target = SqliteConnection;
	fn deref(&self) -> &Self::Target {
		self.conn()
	}
}

impl std::ops::DerefMut for PooledConn<'_> {
	fn deref_mut(&mut self) -> &mut Self::Target {
		self.conn_mut()
	}
}

impl Drop for PooledConn<'_> {
	fn drop(&mut self) {
		if let Some(c) = self.conn.take()
			&& let Ok(mut conns) = self.pool.inner.lock()
		{
			conns.push(c);
		}
	}
}

fn configure(conn: &mut SqliteConnection) -> Result<(), diesel::result::Error> {
	// Queue instead of failing on contention.
	sql_query("PRAGMA busy_timeout = 5000").execute(conn)?;
	sql_query("PRAGMA foreign_keys = ON").execute(conn)?;
	// WAL + NORMAL: durable across process crashes without an fsync per
	// commit; write transactions are BEGIN IMMEDIATE so lock upgrades
	// cannot deadlock against concurrent writers.
	sql_query("PRAGMA synchronous = NORMAL").execute(conn)?;
	Ok(())
}

impl DbPool {
	/// Open (or create) the database at `path` and ensure the schema exists.
	/// Safe to call repeatedly and on a database written by a previous run.
	pub fn open(path: impl AsRef<Path>, size: usize) -> Result<Self, Box<dyn std::error::Error>> {
		let path = path.as_ref().to_path_buf();
		if let Some(parent) = path.parent()
			&& !parent.as_os_str().is_empty()
		{
			let _ = std::fs::create_dir_all(parent);
		}
		let text = path.to_str().ok_or("database path is not valid UTF-8")?;
		let mut conn = SqliteConnection::establish(text)?;
		sql_query("PRAGMA journal_mode = WAL").execute(&mut conn)?;
		sql_query("PRAGMA synchronous = NORMAL").execute(&mut conn)?;
		configure(&mut conn)?;
		// batch_execute hands the whole script to SQLite's parser, which
		// skips comments and empty statements correctly (splitting on `;`
		// here would break on any semicolon inside a comment or literal).
		conn.batch_execute(SCHEMA)?;
		let mut conns = Vec::with_capacity(size.max(1));
		conns.push(conn);
		for _ in 1..size.max(1) {
			let mut c = SqliteConnection::establish(text)?;
			configure(&mut c)?;
			conns.push(c);
		}
		Ok(DbPool {
			inner: Arc::new(Mutex::new(conns)),
		})
	}

	fn lock(&self) -> MutexGuard<'_, Vec<SqliteConnection>> {
		self.inner.lock().expect("db pool mutex poisoned")
	}

	/// Take a connection from the pool, blocking until one is free.
	pub fn conn(&self) -> PooledConn<'_> {
		loop {
			if let Some(c) = self.lock().pop() {
				return PooledConn {
					conn: Some(c),
					pool: self,
				};
			}
			std::thread::sleep(Duration::from_millis(1));
		}
	}
}

#[cfg(test)]
mod tests {
	use super::*;
	use crate::schema::accounts;
	use quickcheck_macros::quickcheck;
	use std::path::{Path, PathBuf};
	use std::sync::atomic::{AtomicU32, Ordering};

	static COUNTER: AtomicU32 = AtomicU32::new(0);

	/// A database directory that removes itself when dropped, so every
	/// property run and test cleans up after itself — including when one
	/// panics or returns early.
	struct TempDb(PathBuf);

	impl TempDb {
		fn new(tag: &str) -> TempDb {
			let n = COUNTER.fetch_add(1, Ordering::Relaxed);
			let dir = std::env::temp_dir().join(format!(
				"formal-twitter-db-{}-{}-{}",
				tag,
				std::process::id(),
				n
			));
			let _ = std::fs::remove_dir_all(&dir);
			let _ = std::fs::create_dir_all(&dir);
			TempDb(dir)
		}

		fn path(&self) -> PathBuf {
			self.0.join("test.sqlite")
		}
	}

	impl Drop for TempDb {
		fn drop(&mut self) {
			let _ = std::fs::remove_dir_all(&self.0);
		}
	}

	/// Open a fresh database, write `users + 1` accounts, then reopen the
	/// same file: the schema is kept and every record survives.
	fn reentrant_roundtrip(path: &Path, users: u8) -> bool {
		let n = usize::from(users) + 1;
		let pool = match DbPool::open(path, 2) {
			Ok(p) => p,
			Err(_) => return false,
		};
		{
			let mut conn = pool.conn();
			for i in 0..n {
				let inserted = diesel::insert_into(accounts::table)
					.values((
						accounts::username.eq(format!("u{i}")),
						accounts::password.eq("p"),
						accounts::default_visibility.eq(0),
					))
					.execute(&mut *conn);
				if inserted.is_err() {
					return false;
				}
			}
		}
		// Reopen over the existing database: schema is kept, data survives.
		let pool2 = match DbPool::open(path, 2) {
			Ok(p) => p,
			Err(_) => return false,
		};
		let mut conn = pool2.conn();
		let count: i64 = accounts::table.count().get_result(&mut *conn).unwrap_or(-1);
		count == n as i64
	}

	/// More threads than connections: every thread gets a connection and
	/// returns it, so nobody deadlocks or loses one.
	fn pool_roundtrip(path: &Path, users: u8) -> bool {
		let pool = match DbPool::open(path, 3) {
			Ok(p) => p,
			Err(_) => return false,
		};
		let n = (users % 6 + 1) as usize;
		let mut handles = Vec::new();
		for _ in 0..n {
			let pool = pool.clone();
			handles.push(std::thread::spawn(move || {
				let mut conn = pool.conn();
				accounts::table
					.count()
					.get_result::<i64>(&mut *conn)
					.map(|_| ())
					.is_ok()
			}));
		}
		handles.into_iter().all(|h| h.join().unwrap_or(false))
	}

	/// Property: opening a fresh database creates the schema, writing works,
	/// and reopening the same file (reentrancy) preserves the data. The seed
	/// varies how many records are written before the reopen, so the runs are
	/// not identical.
	#[quickcheck]
	fn qc_reentrant_open(seed: u32) -> bool {
		let db = TempDb::new("reentrant");
		reentrant_roundtrip(&db.path(), (seed % 8) as u8)
	}

	/// Property: the pool hands out every connection and returns them all,
	/// so concurrent users never deadlock or lose connections.
	#[quickcheck]
	fn qc_pool_roundtrip(users: u8) -> bool {
		let db = TempDb::new("pool");
		pool_roundtrip(&db.path(), users)
	}

	/// Property: a file whose bytes are not a SQLite database is refused:
	/// `open` fails, so the server never starts on (and never overwrites) a
	/// corrupt file. The garbage prefix guarantees an invalid header — no
	/// random tail can repair it, because SQLite checks the magic bytes
	/// first — and the file is left byte-for-byte untouched.
	#[quickcheck]
	fn qc_open_rejects_garbage(tail: Vec<u8>) -> bool {
		let db = TempDb::new("garbage");
		let path = db.path();
		let mut bytes = b"definitely not a sqlite database".to_vec();
		bytes.extend_from_slice(&tail);
		if std::fs::write(&path, &bytes).is_err() {
			return false;
		}
		let refused = DbPool::open(&path, 1).is_err();
		let untouched = std::fs::read(&path).map(|b| b == bytes).unwrap_or(false);
		refused && untouched
	}

	/// A directory is not a database either: opening it fails cleanly.
	#[test]
	fn open_directory_fails() {
		let db = TempDb::new("directory");
		let path = db.path();
		assert!(
			std::fs::create_dir_all(&path).is_ok(),
			"create the directory-as-db path"
		);
		assert!(DbPool::open(&path, 1).is_err(), "a directory must not open");
	}
}
