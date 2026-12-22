//! Persistent, reentrant SQLite connection for the backend.
//!
//! [`connect`] opens (creating the file and its parent directory if needed)
//! the database, enables the production pragmas, and applies any pending
//! migrations. Calling it repeatedly on the same file is safe and never
//! touches stored data: that is the reentrancy the loop requires, and it
//! mirrors `boot-preserves-data` and `boot-dbⁿ-idem` in `ImplProofs.agda`.
//!
//! SQLite enforces foreign keys only when `PRAGMA foreign_keys = ON` is set
//! per connection, so that pragma must run on every connect; `journal_mode`
//! and `synchronous` are idempotent and persist per file.

use std::error::Error;
use std::fmt::{Display, Formatter};
use std::fs;
use std::path::Path;

use diesel::connection::SimpleConnection;
use diesel::prelude::*;
use diesel::result::ConnectionError;
use diesel::result::Error as DieselError;
use diesel::sqlite::SqliteConnection;
use diesel_migrations::{EmbeddedMigrations, MigrationHarness, embed_migrations};

/// The migrations shipped with the schema, embedded at compile time.
pub const EMBEDDED_MIGRATIONS: EmbeddedMigrations = embed_migrations!("migrations");

/// Foreign keys are off by default and per connection; WAL and NORMAL
/// synchronisation give crash safety without fsyncing on every commit.
const PRAGMAS: &str =
	"PRAGMA foreign_keys = ON; PRAGMA journal_mode = WAL; PRAGMA synchronous = NORMAL;";

/// Everything that can fail while opening the database.
#[derive(Debug)]
pub enum ConnectError {
	/// The parent directory of the database file could not be created.
	CreateDirectory(std::io::Error),
	/// The database file could not be opened or created.
	Establish(ConnectionError),
	/// The production pragmas could not be set.
	Pragma(DieselError),
	/// A pending migration failed to apply.
	Migration(Box<dyn Error + Send + Sync>),
}

impl Display for ConnectError {
	fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
		match self {
			ConnectError::CreateDirectory(e) => {
				write!(f, "cannot create the database directory: {e}")
			}
			ConnectError::Establish(e) => write!(f, "cannot open the database: {e}"),
			ConnectError::Pragma(e) => write!(f, "cannot set the database pragmas: {e}"),
			ConnectError::Migration(e) => write!(f, "a migration failed to apply: {e}"),
		}
	}
}

impl Error for ConnectError {}

/// Open the database at `path`, creating the file (and its parent directory)
/// if missing, apply pending migrations, and return a live connection.
///
/// The database is persistent: rows written through the connection survive
/// closing it, and reopening the same file applies nothing new and preserves
/// every row — the program can always start from an existing database.
pub fn connect(path: &Path) -> Result<SqliteConnection, ConnectError> {
	if let Some(parent) = path.parent()
		&& !parent.as_os_str().is_empty()
	{
		fs::create_dir_all(parent).map_err(ConnectError::CreateDirectory)?;
	}
	let mut conn = SqliteConnection::establish(&format!("sqlite://{}", path.display()))
		.map_err(ConnectError::Establish)?;
	conn.batch_execute(PRAGMAS).map_err(ConnectError::Pragma)?;
	conn.run_pending_migrations(EMBEDDED_MIGRATIONS)
		.map_err(ConnectError::Migration)?;
	Ok(conn)
}

#[cfg(test)]
mod tests {
	use std::path::{Path, PathBuf};
	use std::sync::atomic::{AtomicUsize, Ordering};

	use diesel::QueryableByName;
	use diesel::prelude::*;
	use diesel::sql_query;
	use diesel::sql_types::{BigInt, Text};
	use diesel_migrations::MigrationHarness;

	use super::{EMBEDDED_MIGRATIONS, connect};

	struct TempDb {
		path: PathBuf,
	}

	impl TempDb {
		fn new(tag: &str) -> Self {
			static COUNTER: AtomicUsize = AtomicUsize::new(0);
			let n = COUNTER.fetch_add(1, Ordering::SeqCst);
			let path = std::env::temp_dir().join(format!(
				"formal-twitter-db-{tag}-{}-{n}.sqlite3",
				std::process::id()
			));
			let _ = std::fs::remove_file(&path);
			Self { path }
		}
	}

	impl Drop for TempDb {
		fn drop(&mut self) {
			let _ = std::fs::remove_file(&self.path);
			let _ = std::fs::remove_file(with_suffix(&self.path, "-wal"));
			let _ = std::fs::remove_file(with_suffix(&self.path, "-shm"));
		}
	}

	fn with_suffix(path: &Path, suffix: &str) -> PathBuf {
		let mut s = path.as_os_str().to_os_string();
		s.push(suffix);
		PathBuf::from(s)
	}

	#[derive(QueryableByName)]
	struct CountRow {
		#[diesel(sql_type = BigInt)]
		count: i64,
	}

	#[derive(QueryableByName)]
	struct NameRow {
		#[diesel(sql_type = Text)]
		name: String,
	}

	#[derive(Debug, PartialEq, QueryableByName)]
	struct AuthorTextRow {
		#[diesel(sql_type = Text)]
		username: String,
		#[diesel(sql_type = Text)]
		text: String,
	}

	fn table_names(conn: &mut SqliteConnection) -> Vec<String> {
		sql_query("SELECT name FROM sqlite_master WHERE type = 'table' ORDER BY name")
			.load::<NameRow>(conn)
			.unwrap()
			.into_iter()
			.map(|row| row.name)
			.collect()
	}

	fn applied_migration_count(conn: &mut SqliteConnection) -> i64 {
		sql_query("SELECT COUNT(*) AS count FROM __diesel_schema_migrations")
			.get_result::<CountRow>(conn)
			.unwrap()
			.count
	}

	/// A fresh file gets every table and no pending migrations.
	/// Proof: `boot-fresh` in ImplProofs.agda.
	#[test]
	fn fresh_file_gets_all_tables() {
		let db = TempDb::new("fresh");
		let mut conn = connect(&db.path).unwrap();
		let names = table_names(&mut conn);
		for expected in ["accounts", "posts", "sessions", "follows", "timelines"] {
			assert!(
				names.contains(&expected.to_string()),
				"missing table {expected}"
			);
		}
		assert!(names.contains(&"__diesel_schema_migrations".to_string()));
		assert_eq!(applied_migration_count(&mut conn), 1);
		assert!(!conn.has_pending_migration(EMBEDDED_MIGRATIONS).unwrap());
	}

	/// Connecting repeatedly on the same file applies nothing new and
	/// preserves every row.
	/// Proof: `boot-dbⁿ-idem` and `boot-preserves-data` in ImplProofs.agda.
	#[test]
	fn connect_is_reentrant_and_preserves_data() {
		let db = TempDb::new("reentrant");
		{
			let mut conn = connect(&db.path).unwrap();
			sql_query(
				"INSERT INTO accounts (username, password, default_visibility) VALUES ('alice', 'secret', 0)",
			)
			.execute(&mut conn)
			.unwrap();
			sql_query(
				"INSERT INTO posts (author, text, visibility, status, parent) VALUES ('alice', 'hello', 0, 0, NULL)",
			)
			.execute(&mut conn)
			.unwrap();
		}
		for _ in 0..3 {
			let mut conn = connect(&db.path).unwrap();
			assert_eq!(applied_migration_count(&mut conn), 1);
			assert!(!conn.has_pending_migration(EMBEDDED_MIGRATIONS).unwrap());
			let names = table_names(&mut conn);
			for expected in ["accounts", "posts", "sessions", "follows", "timelines"] {
				assert!(names.contains(&expected.to_string()));
			}
			let rows: Vec<AuthorTextRow> = sql_query(
				"SELECT a.username AS username, p.text AS text FROM accounts a JOIN posts p ON p.author = a.username",
			)
			.load(&mut conn)
			.unwrap();
			assert_eq!(
				rows,
				vec![AuthorTextRow {
					username: "alice".to_string(),
					text: "hello".to_string(),
				}]
			);
		}
	}

	/// Foreign keys are enforced: the pragma runs on every connect.
	/// Proof: `schema-invariants-preserved` in ImplProofs.agda.
	#[test]
	fn foreign_keys_are_enforced() {
		let db = TempDb::new("fk");
		let mut conn = connect(&db.path).unwrap();
		assert!(
			sql_query(
				"INSERT INTO posts (author, text, visibility, status, parent) VALUES ('nobody', 'x', 0, 0, NULL)"
			)
			.execute(&mut conn)
			.is_err(),
			"post with unknown author must be rejected"
		);
		sql_query(
			"INSERT INTO accounts (username, password, default_visibility) VALUES ('alice', 'pw', 0)",
		)
		.execute(&mut conn)
		.unwrap();
		sql_query(
			"INSERT INTO posts (author, text, visibility, status, parent) VALUES ('alice', 'x', 0, 0, NULL)",
		)
		.execute(&mut conn)
		.unwrap();
	}

	/// The parent directory of the database file is created if missing.
	#[test]
	fn connect_creates_missing_parent_directory() {
		static COUNTER: AtomicUsize = AtomicUsize::new(0);
		let n = COUNTER.fetch_add(1000, Ordering::SeqCst);
		let dir = std::env::temp_dir().join(format!(
			"formal-twitter-db-nested-{}-{n}",
			std::process::id()
		));
		let _ = std::fs::remove_dir_all(&dir);
		let path = dir.join("nested").join("twitter.sqlite3");
		let mut conn = connect(&path).unwrap();
		assert!(table_names(&mut conn).contains(&"accounts".to_string()));
		drop(conn);
		let _ = std::fs::remove_dir_all(&dir);
	}
}
