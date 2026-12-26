//! Shared persistent SQLite connection setup and migration runner.
//!
//! Connection setup, PRAGMAs, `schema_migrations`, and the ordered migration
//! registry live here so accounts and post ordering share one database handle
//! and transaction boundary.

use std::path::Path;
use std::sync::{Mutex, MutexGuard};

use diesel::connection::SimpleConnection;
use diesel::prelude::*;
use diesel::sqlite::SqliteConnection;

/// Storage-level database initialization failures.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DatabaseError {
	/// Any connection, PRAGMA, migration, or lock failure.
	Internal,
}

const MIGRATION_ACCOUNTS_UP: &str =
	include_str!("../migrations/20261226000000_create_accounts/up.sql");
const MIGRATION_STRICT_ACCOUNTS_UP: &str =
	include_str!("../migrations/20261226000001_strict_accounts/up.sql");
const MIGRATION_POST_ORDER_UP: &str =
	include_str!("../migrations/20261226000002_post_order/up.sql");

/// Ordered migration registry. Applied IDs are recorded in `schema_migrations`
/// and skipped on subsequent opens.
const MIGRATIONS: &[(&str, &str)] = &[
	("20261226000000_create_accounts", MIGRATION_ACCOUNTS_UP),
	(
		"20261226000001_strict_accounts",
		MIGRATION_STRICT_ACCOUNTS_UP,
	),
	("20261226000002_post_order", MIGRATION_POST_ORDER_UP),
];

const MIGRATIONS_TABLE: &str = "CREATE TABLE IF NOT EXISTS schema_migrations (
    id TEXT NOT NULL COLLATE BINARY PRIMARY KEY
) STRICT;";

#[derive(Debug, diesel::QueryableByName)]
struct MigrationRow {
	#[diesel(sql_type = diesel::sql_types::Text)]
	id: String,
}

/// Shared persistent SQLite database handle.
pub struct Database {
	connection: Mutex<SqliteConnection>,
}

impl Database {
	/// Opens the database at `path` and runs idempotent migrations in order.
	pub fn open(path: impl AsRef<Path>) -> Result<Self, DatabaseError> {
		let mut connection = open_connection(path)?;
		apply_migrations(&mut connection)?;
		Ok(Self {
			connection: Mutex::new(connection),
		})
	}

	/// Locks the shared connection for a storage operation.
	pub fn lock_connection(&self) -> Result<MutexGuard<'_, SqliteConnection>, DatabaseError> {
		self.connection.lock().map_err(|_| DatabaseError::Internal)
	}
}

/// Opens a raw connection with the backend's PRAGMAs and migrations applied.
pub fn open_connection(path: impl AsRef<Path>) -> Result<SqliteConnection, DatabaseError> {
	let path = path.as_ref();
	if path != Path::new(":memory:")
		&& let Some(parent) = path.parent()
		&& !parent.as_os_str().is_empty()
	{
		std::fs::create_dir_all(parent).map_err(|_| DatabaseError::Internal)?;
	}
	let database_url = path.to_string_lossy();
	let mut connection =
		SqliteConnection::establish(&database_url).map_err(|_| DatabaseError::Internal)?;
	for pragma in [
		"PRAGMA busy_timeout = 5000;",
		"PRAGMA journal_mode = WAL;",
		"PRAGMA synchronous = NORMAL;",
		"PRAGMA foreign_keys = ON;",
	] {
		connection
			.batch_execute(pragma)
			.map_err(|_| DatabaseError::Internal)?;
	}
	Ok(connection)
}

/// Applies every registered migration transactionally, skipping applied IDs.
pub fn apply_migrations(connection: &mut SqliteConnection) -> Result<(), DatabaseError> {
	connection
		.batch_execute(MIGRATIONS_TABLE)
		.map_err(|_| DatabaseError::Internal)?;
	for (id, sql) in MIGRATIONS {
		connection
			.transaction::<(), diesel::result::Error, _>(|connection| {
				let applied = diesel::sql_query("SELECT id FROM schema_migrations WHERE id = ?")
					.bind::<diesel::sql_types::Text, _>(*id)
					.load::<MigrationRow>(connection)?
					.iter()
					.any(|row| row.id == *id);
				if applied {
					return Ok(());
				}
				connection.batch_execute(sql)?;
				diesel::sql_query("INSERT INTO schema_migrations (id) VALUES (?)")
					.bind::<diesel::sql_types::Text, _>(*id)
					.execute(connection)?;
				Ok(())
			})
			.map_err(|_| DatabaseError::Internal)?;
	}
	Ok(())
}
