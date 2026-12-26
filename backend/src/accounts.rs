//! Persistent account storage and atomic signup dispatch.
//!
//! Signup validation (`crate::auth_validation::validate_signup`) checks whether
//! an exact username is absent before dispatch, but only the storage insert
//! itself can arbitrate concurrent signups. This module owns that insert-if-
//! absent boundary and maps its outcome to the spec results from
//! `spec/Twitter.agda` (`create-account`, `failed-create-account`).

use std::path::Path;
use std::sync::Mutex;

use diesel::connection::SimpleConnection;
use diesel::prelude::*;
use diesel::sqlite::SqliteConnection;

use crate::auth_validation::SignupLookup;
use crate::http_error::InternalError;
use crate::interface::SpecResult;
use crate::schema::accounts;
use crate::visibility::Visibility;

const MIGRATION_UP: &str = include_str!("../migrations/20261226000000_create_accounts/up.sql");
const MIGRATION_STRICT_UP: &str =
	include_str!("../migrations/20261226000001_strict_accounts/up.sql");
const MIGRATIONS: &[(&str, &str)] = &[
	("20261226000000_create_accounts", MIGRATION_UP),
	("20261226000001_strict_accounts", MIGRATION_STRICT_UP),
];
const MIGRATIONS_TABLE: &str = "CREATE TABLE IF NOT EXISTS schema_migrations (
    id TEXT NOT NULL COLLATE BINARY PRIMARY KEY
) STRICT;";
const DEFAULT_VISIBILITY_EVERYONE: &str = "everyone";
const DEFAULT_VISIBILITY_FOLLOWERS_ONLY: &str = "followers_only";

#[derive(Debug, diesel::QueryableByName)]
struct MigrationRow {
	#[diesel(sql_type = diesel::sql_types::Text)]
	id: String,
}

fn apply_migrations(connection: &mut SqliteConnection) -> diesel::QueryResult<()> {
	connection.batch_execute(MIGRATIONS_TABLE)?;
	for (id, sql) in MIGRATIONS {
		connection.transaction::<(), diesel::result::Error, _>(|connection| {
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
		})?;
	}
	Ok(())
}

fn visibility_to_str(visibility: Visibility) -> &'static str {
	match visibility {
		Visibility::Everyone => DEFAULT_VISIBILITY_EVERYONE,
		Visibility::FollowersOnly => DEFAULT_VISIBILITY_FOLLOWERS_ONLY,
	}
}

fn visibility_from_str(value: &str) -> Option<Visibility> {
	match value {
		DEFAULT_VISIBILITY_EVERYONE => Some(Visibility::Everyone),
		DEFAULT_VISIBILITY_FOLLOWERS_ONLY => Some(Visibility::FollowersOnly),
		_ => None,
	}
}

fn is_username_unique_conflict(error: &diesel::result::Error) -> bool {
	matches!(
		error,
		diesel::result::Error::DatabaseError(
			diesel::result::DatabaseErrorKind::UniqueViolation,
			info,
		) if info.message().contains("accounts.username")
	)
}

/// A persisted account from `spec/Twitter.agda`'s `Account` record.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Account {
	pub password: String,
	pub default_visibility: Visibility,
}

/// Storage-level account operation failures.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AccountStoreError {
	/// The exact username already exists. This is the only failure that maps
	/// to the spec's `signup-failed` result.
	DuplicateUsername,
	/// Any other storage or constraint failure; maps to a generic internal
	/// error rather than `signup-failed`.
	Internal,
}

/// Account persistence operations needed by signup and later auth flows.
pub trait AccountStore: SignupLookup {
	/// Plain insert of a new account, never an upsert or replace. Returns
	/// [`AccountStoreError::DuplicateUsername`] when the exact primary key
	/// already exists and leaves the existing row unchanged.
	fn insert_account(&self, username: &str, account: &Account) -> Result<(), AccountStoreError>;

	/// Loads the account under the exact username.
	fn account_at(&self, username: &str) -> Result<Option<Account>, AccountStoreError>;
}

/// Dispatches `register username password` atomically against `store`.
///
/// A successful plain insert returns [`SpecResult::Success`]; a primary-key
/// duplicate returns [`SpecResult::SignupFailed`]; every other storage failure
/// remains [`InternalError`].
pub fn dispatch_register<S: AccountStore>(
	store: &S,
	username: &str,
	password: &str,
) -> Result<SpecResult, InternalError> {
	let account = Account {
		password: password.to_owned(),
		default_visibility: Visibility::Everyone,
	};
	match store.insert_account(username, &account) {
		Ok(()) => Ok(SpecResult::Success),
		Err(AccountStoreError::DuplicateUsername) => Ok(SpecResult::SignupFailed),
		Err(AccountStoreError::Internal) => Err(InternalError::new()),
	}
}

/// Persistent SQLite-backed account store.
pub struct SqliteAccountStore {
	connection: Mutex<SqliteConnection>,
}

impl SqliteAccountStore {
	/// Opens the persistent SQLite database at `path` and runs idempotent
	/// migrations before returning.
	pub fn open(path: impl AsRef<Path>) -> Result<Self, AccountStoreError> {
		let path = path.as_ref();
		if path != Path::new(":memory:")
			&& let Some(parent) = path.parent()
			&& !parent.as_os_str().is_empty()
		{
			std::fs::create_dir_all(parent).map_err(|_| AccountStoreError::Internal)?;
		}
		let database_url = path.to_string_lossy();
		let mut connection =
			SqliteConnection::establish(&database_url).map_err(|_| AccountStoreError::Internal)?;
		for pragma in [
			"PRAGMA busy_timeout = 5000;",
			"PRAGMA journal_mode = WAL;",
			"PRAGMA synchronous = NORMAL;",
			"PRAGMA foreign_keys = ON;",
		] {
			connection
				.batch_execute(pragma)
				.map_err(|_| AccountStoreError::Internal)?;
		}
		apply_migrations(&mut connection).map_err(|_| AccountStoreError::Internal)?;
		Ok(Self {
			connection: Mutex::new(connection),
		})
	}

	fn lock_connection(
		&self,
	) -> Result<std::sync::MutexGuard<'_, SqliteConnection>, AccountStoreError> {
		self.connection
			.lock()
			.map_err(|_| AccountStoreError::Internal)
	}
}

impl SignupLookup for SqliteAccountStore {
	fn account_exists(&self, username: &str) -> bool {
		let Ok(mut connection) = self.lock_connection() else {
			return false;
		};
		accounts::table
			.filter(accounts::username.eq(username))
			.select(accounts::username)
			.first::<String>(&mut *connection)
			.optional()
			.map(|row| row.is_some())
			.unwrap_or(false)
	}
}

impl AccountStore for SqliteAccountStore {
	fn insert_account(&self, username: &str, account: &Account) -> Result<(), AccountStoreError> {
		let mut connection = self.lock_connection()?;
		let visibility = visibility_to_str(account.default_visibility);
		let result = diesel::insert_into(accounts::table)
			.values((
				accounts::username.eq(username),
				accounts::password.eq(&account.password),
				accounts::default_visibility.eq(visibility),
			))
			.execute(&mut *connection);
		match result {
			Ok(_) => Ok(()),
			Err(error) if is_username_unique_conflict(&error) => {
				Err(AccountStoreError::DuplicateUsername)
			}
			Err(_) => Err(AccountStoreError::Internal),
		}
	}

	fn account_at(&self, username: &str) -> Result<Option<Account>, AccountStoreError> {
		let mut connection = self.lock_connection()?;
		let row = accounts::table
			.filter(accounts::username.eq(username))
			.select((accounts::password, accounts::default_visibility))
			.first::<(String, String)>(&mut *connection)
			.optional()
			.map_err(|_| AccountStoreError::Internal)?;
		match row {
			None => Ok(None),
			Some((password, visibility)) => {
				let default_visibility =
					visibility_from_str(&visibility).ok_or(AccountStoreError::Internal)?;
				Ok(Some(Account {
					password,
					default_visibility,
				}))
			}
		}
	}
}

#[cfg(test)]
mod tests {
	use std::cell::RefCell;
	use std::collections::BTreeMap;
	use std::path::{Path, PathBuf};
	use std::sync::atomic::{AtomicU64, Ordering};

	use diesel::Connection;
	use diesel::connection::SimpleConnection;
	use diesel::prelude::*;
	use diesel::sqlite::SqliteConnection;
	use quickcheck::{Arbitrary, Gen, empty_shrinker};
	use quickcheck_macros::quickcheck;

	use super::{
		Account, AccountStore, AccountStoreError, MIGRATION_UP, SqliteAccountStore,
		dispatch_register, visibility_from_str, visibility_to_str,
	};
	use crate::auth_validation::{SignupLookup, validate_signup};
	use crate::http_error::InternalError;
	use crate::interface::SpecResult;
	use crate::request_validation::{
		API_METHOD, Request, SIGNUP_ROUTE, SignupRequest, decode_request,
	};
	use crate::schema::accounts;
	use crate::visibility::Visibility;

	fn single_line_string(g: &mut Gen) -> String {
		String::arbitrary(g)
			.chars()
			.filter(|character| *character != '\n')
			.collect()
	}

	#[derive(Debug, Default)]
	struct InMemoryAccounts {
		accounts: RefCell<BTreeMap<String, Account>>,
		forced_insert_error: Option<AccountStoreError>,
	}

	impl InMemoryAccounts {
		fn new(accounts: BTreeMap<String, Account>) -> Self {
			Self {
				accounts: RefCell::new(accounts),
				forced_insert_error: None,
			}
		}

		fn failing(error: AccountStoreError) -> Self {
			Self {
				accounts: RefCell::new(BTreeMap::new()),
				forced_insert_error: Some(error),
			}
		}

		fn snapshot(&self) -> BTreeMap<String, Account> {
			self.accounts.borrow().clone()
		}

		fn insert_direct(&self, username: &str, account: Account) {
			self.accounts
				.borrow_mut()
				.insert(username.to_owned(), account);
		}
	}

	impl SignupLookup for InMemoryAccounts {
		fn account_exists(&self, username: &str) -> bool {
			self.accounts.borrow().contains_key(username)
		}
	}

	impl AccountStore for InMemoryAccounts {
		fn insert_account(
			&self,
			username: &str,
			account: &Account,
		) -> Result<(), AccountStoreError> {
			if let Some(error) = self.forced_insert_error {
				return Err(error);
			}
			let mut accounts = self.accounts.borrow_mut();
			if accounts.contains_key(username) {
				return Err(AccountStoreError::DuplicateUsername);
			}
			accounts.insert(username.to_owned(), account.clone());
			Ok(())
		}

		fn account_at(&self, username: &str) -> Result<Option<Account>, AccountStoreError> {
			Ok(self.accounts.borrow().get(username).cloned())
		}
	}

	struct TempDir {
		path: PathBuf,
	}

	impl TempDir {
		fn new(label: &str) -> Self {
			static NEXT: AtomicU64 = AtomicU64::new(0);
			let id = NEXT.fetch_add(1, Ordering::Relaxed);
			let path = std::env::temp_dir().join(format!(
				"formal-twitter-accounts-{label}-{}-{id}",
				std::process::id()
			));
			let _ = std::fs::remove_dir_all(&path);
			std::fs::create_dir_all(&path).expect("create temporary database directory");
			Self { path }
		}
	}

	impl Drop for TempDir {
		fn drop(&mut self) {
			let _ = std::fs::remove_dir_all(&self.path);
		}
	}

	fn everyone_account(password: &str) -> Account {
		Account {
			password: password.to_owned(),
			default_visibility: Visibility::Everyone,
		}
	}

	// Mirrors ImplProofs.register-dispatch-matches-spec: absent username maps
	// to create-account with exact password and everyone visibility.
	#[test]
	fn first_signup_stores_exact_credentials_and_everyone_visibility() {
		let store = InMemoryAccounts::default();
		let username = " alice\t😀 ";
		let password = " päss 😀 \t";

		assert_eq!(
			dispatch_register(&store, username, password),
			Ok(SpecResult::Success)
		);
		assert_eq!(
			store.account_at(username),
			Ok(Some(everyone_account(password)))
		);
		assert_eq!(store.snapshot().len(), 1);
	}

	// Mirrors ImplProofs.register-dispatch-matches-spec: duplicate username
	// maps to failed-create-account without changing the existing row.
	#[test]
	fn exact_duplicate_is_rejected_without_mutation() {
		let existing = Account {
			password: "stored-secret".to_owned(),
			default_visibility: Visibility::FollowersOnly,
		};
		let mut accounts = BTreeMap::new();
		accounts.insert("alice".to_owned(), existing.clone());
		let store = InMemoryAccounts::new(accounts);

		assert_eq!(
			dispatch_register(&store, "alice", "replacement"),
			Ok(SpecResult::SignupFailed)
		);
		assert_eq!(store.account_at("alice"), Ok(Some(existing)));
		assert_eq!(store.snapshot().len(), 1);
	}

	// Mirrors ImplProofs.register-dispatch-matches-spec and
	// ImplProofs.signup-decision-matches-spec: usernames are compared exactly.
	#[test]
	fn case_and_whitespace_variants_are_distinct_and_empty_username_is_allowed() {
		let store = InMemoryAccounts::default();
		let decoded =
			decode_request(API_METHOD, SIGNUP_ROUTE, b"\nsecret\n").expect("valid empty username");
		assert_eq!(
			decoded,
			Request::Signup(SignupRequest {
				username: String::new(),
				password: "secret".to_owned(),
			})
		);
		let Request::Signup(request) = &decoded else {
			panic!("decoded signup request");
		};
		assert_eq!(validate_signup(&store, request), Ok(request));

		let usernames = ["Alice", "alice", " alice", "alice ", " alice ", ""];
		for username in usernames {
			assert_eq!(
				dispatch_register(&store, username, "pw"),
				Ok(SpecResult::Success),
				"{username:?}"
			);
		}
		for username in usernames {
			assert_eq!(
				store.account_at(username),
				Ok(Some(everyone_account("pw"))),
				"{username:?}"
			);
		}
		assert_eq!(store.snapshot().len(), usernames.len());

		assert_eq!(
			dispatch_register(&store, "Alice", "other"),
			Ok(SpecResult::SignupFailed)
		);
		assert_eq!(store.account_at("Alice"), Ok(Some(everyone_account("pw"))));
	}

	// Mirrors ImplProofs.register-dispatch-matches-spec: a primary-key
	// duplicate race maps to signup-failed, while other storage failures stay
	// generic internal errors (implementation contract, not a spec outcome).
	#[test]
	fn dispatch_maps_only_username_conflict_to_signup_failed() {
		let store = InMemoryAccounts::default();
		let request = SignupRequest {
			username: "race".to_owned(),
			password: "challenger".to_owned(),
		};
		assert_eq!(validate_signup(&store, &request), Ok(&request));

		let winner = everyone_account("winner");
		store.insert_direct("race", winner.clone());
		assert_eq!(
			dispatch_register(&store, "race", "challenger"),
			Ok(SpecResult::SignupFailed)
		);
		assert_eq!(store.account_at("race"), Ok(Some(winner)));

		let conflict = InMemoryAccounts::failing(AccountStoreError::DuplicateUsername);
		assert_eq!(
			dispatch_register(&conflict, "fresh", "pw"),
			Ok(SpecResult::SignupFailed)
		);
		assert!(conflict.snapshot().is_empty());

		let internal = InMemoryAccounts::failing(AccountStoreError::Internal);
		assert_eq!(
			dispatch_register(&internal, "fresh", "pw"),
			Err(InternalError::new())
		);
		assert!(internal.snapshot().is_empty());
	}

	// Mirrors ImplProofs.register-dispatch-matches-spec: a failed signup leaves
	// the whole account map unchanged and a success changes only the requested
	// username.
	#[test]
	fn failed_signup_preserves_account_set_and_success_changes_only_requested_account() {
		let mut accounts = BTreeMap::new();
		accounts.insert(
			"bob".to_owned(),
			Account {
				password: "bob-pw".to_owned(),
				default_visibility: Visibility::FollowersOnly,
			},
		);
		accounts.insert("carol".to_owned(), everyone_account("carol-pw"));
		let store = InMemoryAccounts::new(accounts);
		let before = store.snapshot();

		assert_eq!(
			dispatch_register(&store, "bob", "replacement"),
			Ok(SpecResult::SignupFailed)
		);
		assert_eq!(store.snapshot(), before);

		assert_eq!(
			dispatch_register(&store, "dave", "dave-pw"),
			Ok(SpecResult::Success)
		);
		let after = store.snapshot();
		assert_eq!(after.len(), before.len() + 1);
		assert_eq!(after.get("bob"), before.get("bob"));
		assert_eq!(after.get("carol"), before.get("carol"));
		assert_eq!(
			after.get("dave").cloned(),
			Some(everyone_account("dave-pw"))
		);
	}

	// Mirrors ImplProofs.register-dispatch-matches-spec against the real
	// SQLite primary key and binary collation: exact case/whitespace variants
	// and the empty username are distinct, while a duplicate leaves every
	// stored row unchanged.
	#[test]
	fn sqlite_store_preserves_exact_usernames_and_rejects_duplicate_without_mutation() {
		let temp = TempDir::new("exact");
		let database_path = temp.path.join("accounts.sqlite3");
		let store = SqliteAccountStore::open(&database_path).expect("open persistent database");
		let usernames = ["Alice", "alice", " alice", "alice ", " alice ", ""];

		for (index, username) in usernames.iter().enumerate() {
			let password = format!("pw-{index}");
			assert_eq!(
				dispatch_register(&store, username, &password),
				Ok(SpecResult::Success),
				"{username:?}"
			);
		}
		for (index, username) in usernames.iter().enumerate() {
			assert_eq!(
				store.account_at(username),
				Ok(Some(everyone_account(&format!("pw-{index}")))),
				"{username:?}"
			);
		}

		assert_eq!(
			dispatch_register(&store, "Alice", "replacement"),
			Ok(SpecResult::SignupFailed)
		);
		for (index, username) in usernames.iter().enumerate() {
			assert_eq!(
				store.account_at(username),
				Ok(Some(everyone_account(&format!("pw-{index}")))),
				"{username:?}"
			);
		}

		assert_eq!(
			dispatch_register(&store, "ALICE", "pw-upper"),
			Ok(SpecResult::Success)
		);
		assert_eq!(
			store.account_at("ALICE"),
			Ok(Some(everyone_account("pw-upper")))
		);
	}

	// A non-uniqueness SQLite failure must stay a generic internal error rather
	// than being misclassified as the spec's failed-create-account outcome.
	#[test]
	fn sqlite_non_unique_failure_maps_to_internal_error() {
		let temp = TempDir::new("internal");
		let database_path = temp.path.join("accounts.sqlite3");
		let store = SqliteAccountStore::open(&database_path).expect("open persistent database");
		{
			let mut connection = SqliteConnection::establish(&database_path.to_string_lossy())
				.expect("open second connection");
			connection
				.batch_execute("DROP TABLE accounts;")
				.expect("drop accounts table");
		}

		assert_eq!(
			dispatch_register(&store, "alice", "pw"),
			Err(InternalError::new())
		);
		assert_eq!(store.account_at("alice"), Err(AccountStoreError::Internal));
	}

	// Persistence beyond the single request is implementation-level; the
	// surviving account and duplicate rejection match
	// ImplProofs.register-dispatch-matches-spec.
	#[test]
	fn sqlite_store_reopen_preserves_account_and_rejects_duplicate() {
		let temp = TempDir::new("persist");
		let database_path = temp.path.join("accounts.sqlite3");
		let expected = everyone_account("secret");

		{
			let store = SqliteAccountStore::open(&database_path).expect("open persistent database");
			assert_eq!(
				dispatch_register(&store, "alice", "secret"),
				Ok(SpecResult::Success)
			);
			assert_eq!(store.account_at("alice"), Ok(Some(expected.clone())));
			assert!(store.account_exists("alice"));
		}

		{
			let store =
				SqliteAccountStore::open(&database_path).expect("reopen persistent database");
			assert_eq!(store.account_at("alice"), Ok(Some(expected.clone())));
			assert_eq!(
				dispatch_register(&store, "alice", "changed"),
				Ok(SpecResult::SignupFailed)
			);
			assert_eq!(store.account_at("alice"), Ok(Some(expected)));
		}
	}

	#[derive(Debug, Clone)]
	struct GeneratedSignupCase {
		accounts: BTreeMap<String, Account>,
		username: String,
		password: String,
	}

	impl Arbitrary for GeneratedSignupCase {
		fn arbitrary(g: &mut Gen) -> Self {
			let account_count = *g
				.choose(&[0usize, 1, 2, 3, 4])
				.expect("account count table is non-empty");
			let mut accounts = BTreeMap::new();
			for _ in 0..account_count {
				let username = single_line_string(g);
				let password = single_line_string(g);
				let default_visibility = if bool::arbitrary(g) {
					Visibility::Everyone
				} else {
					Visibility::FollowersOnly
				};
				accounts.insert(
					username,
					Account {
						password,
						default_visibility,
					},
				);
			}

			let keys: Vec<String> = accounts.keys().cloned().collect();
			let username = if !keys.is_empty() && bool::arbitrary(g) {
				keys[*g
					.choose(&(0..keys.len()).collect::<Vec<_>>())
					.expect("non-empty key table")]
				.clone()
			} else {
				single_line_string(g)
			};

			Self {
				accounts,
				username,
				password: single_line_string(g),
			}
		}

		fn shrink(&self) -> Box<dyn Iterator<Item = Self>> {
			empty_shrinker()
		}
	}

	// Mirrors ImplProofs.register-dispatch-matches-spec. Registering succeeds
	// iff the exact username is absent, creates exactly that account with the
	// submitted password and everyone visibility while leaving other accounts
	// unchanged, and a repeated registration fails without changing the map.
	#[quickcheck]
	fn prop_register_dispatch_matches_spec(case: GeneratedSignupCase) -> bool {
		let before = case.accounts.clone();
		let store = InMemoryAccounts::new(case.accounts);

		let first = dispatch_register(&store, &case.username, &case.password);
		let after_first = store.snapshot();
		let second = dispatch_register(&store, &case.username, &case.password);
		let after_second = store.snapshot();

		if before.contains_key(&case.username) {
			first == Ok(SpecResult::SignupFailed)
				&& after_first == before
				&& second == Ok(SpecResult::SignupFailed)
				&& after_second == before
		} else {
			let mut expected = before;
			expected.insert(case.username.clone(), everyone_account(&case.password));
			first == Ok(SpecResult::Success)
				&& after_first == expected
				&& second == Ok(SpecResult::SignupFailed)
				&& after_second == expected
		}
	}

	#[derive(Debug, diesel::QueryableByName)]
	struct TableColumn {
		#[diesel(sql_type = diesel::sql_types::Text)]
		name: String,
		#[diesel(sql_type = diesel::sql_types::Text)]
		column_type: String,
		#[diesel(sql_type = diesel::sql_types::Integer)]
		not_null: i32,
		#[diesel(sql_type = diesel::sql_types::Integer)]
		primary_key: i32,
	}

	fn open_raw_connection(path: &Path) -> SqliteConnection {
		SqliteConnection::establish(&path.to_string_lossy()).expect("open raw sqlite connection")
	}

	fn accounts_table_columns(connection: &mut SqliteConnection) -> Vec<TableColumn> {
		diesel::sql_query(
			"SELECT name, type AS column_type, \"notnull\" AS not_null, \
			 pk AS primary_key FROM pragma_table_info('accounts') ORDER BY cid",
		)
		.load::<TableColumn>(connection)
		.expect("read accounts table columns")
	}

	fn raw_insert_account(
		connection: &mut SqliteConnection,
		username: &str,
		password: &str,
		default_visibility: &str,
	) -> diesel::QueryResult<usize> {
		diesel::insert_into(accounts::table)
			.values((
				accounts::username.eq(username),
				accounts::password.eq(password),
				accounts::default_visibility.eq(default_visibility),
			))
			.execute(connection)
	}

	fn raw_execute(connection: &mut SqliteConnection, sql: &str) -> diesel::QueryResult<usize> {
		diesel::sql_query(sql).execute(connection)
	}

	const LEGACY_ACCOUNTS_UP: &str = "CREATE TABLE IF NOT EXISTS accounts (
    username TEXT COLLATE BINARY PRIMARY KEY NOT NULL,
    password TEXT NOT NULL,
    default_visibility TEXT NOT NULL
);";

	fn create_legacy_database(path: &Path, rows: &[(&str, &str, &str)]) {
		let mut connection = open_raw_connection(path);
		connection
			.batch_execute(LEGACY_ACCOUNTS_UP)
			.expect("create legacy accounts table without CHECK or STRICT");
		for (username, password, default_visibility) in rows {
			raw_insert_account(&mut connection, username, password, default_visibility)
				.expect("insert legacy row");
		}
	}

	// Mirrors ImplProofs.account-store-roundtrip-and-duplicate-matches-spec for
	// existing rows: a persistent database created by the earlier unconstrained
	// accounts table is rebuilt in place, preserving exact credentials while
	// adding the CHECK, STRICT, and BINARY primary-key constraints. Migration
	// mechanics themselves are outside the Agda model.
	#[test]
	fn legacy_database_is_upgraded_preserving_rows_and_adding_constraints() {
		let temp = TempDir::new("legacy-upgrade");
		let database_path = temp.path.join("accounts.sqlite3");
		create_legacy_database(
			&database_path,
			&[
				("everyone-legacy", "secret\n😀", "everyone"),
				("followers-legacy", "", "followers_only"),
				("", "blank-user", "everyone"),
			],
		);

		let store = SqliteAccountStore::open(&database_path).expect("upgrade legacy database");
		assert_eq!(
			store.account_at("everyone-legacy"),
			Ok(Some(everyone_account("secret\n😀")))
		);
		assert_eq!(
			store.account_at("followers-legacy"),
			Ok(Some(Account {
				password: String::new(),
				default_visibility: Visibility::FollowersOnly,
			}))
		);
		assert_eq!(
			store.account_at(""),
			Ok(Some(everyone_account("blank-user")))
		);
		assert_eq!(
			store.insert_account("everyone-legacy", &everyone_account("replacement")),
			Err(AccountStoreError::DuplicateUsername)
		);
		assert_eq!(
			store.account_at("everyone-legacy"),
			Ok(Some(everyone_account("secret\n😀")))
		);

		let mut connection = open_raw_connection(&database_path);
		assert!(
			raw_insert_account(&mut connection, "bad-vis", "pw", "Followers_Only").is_err(),
			"upgraded table enforces the visibility CHECK"
		);
		assert!(
			raw_insert_account(&mut connection, "everyone-legacy", "pw", "everyone").is_err(),
			"upgraded table keeps the binary primary key"
		);
		assert!(
			raw_insert_account(&mut connection, "null-new", "pw", "everyone").is_ok(),
			"upgraded table accepts valid rows"
		);
		assert!(
			raw_execute(
				&mut connection,
				"INSERT INTO accounts (username, password, default_visibility) VALUES ('blob', X'ab', 'everyone')"
			)
			.is_err(),
			"upgraded table is STRICT"
		);
		drop(connection);

		let reopened = SqliteAccountStore::open(&database_path).expect("reopen upgraded database");
		assert_eq!(
			reopened.account_at("followers-legacy"),
			Ok(Some(Account {
				password: String::new(),
				default_visibility: Visibility::FollowersOnly,
			}))
		);
	}

	#[test]
	fn legacy_database_with_invalid_visibility_fails_migration_without_data_loss() {
		let temp = TempDir::new("legacy-invalid");
		let database_path = temp.path.join("accounts.sqlite3");
		create_legacy_database(&database_path, &[("bad-legacy", "pw", "EveryOne")]);

		assert_eq!(
			SqliteAccountStore::open(&database_path).map(|_| ()),
			Err(AccountStoreError::Internal),
			"invalid legacy visibility fails the rebuild migration"
		);
		{
			let mut connection = open_raw_connection(&database_path);
			let statement = diesel::sql_query(
				"SELECT password, default_visibility FROM accounts WHERE username = 'bad-legacy'",
			);
			let rows = statement
				.load::<LegacyRow>(&mut connection)
				.expect("legacy row remains intact after failed migration");
			assert_eq!(rows.len(), 1);
			assert_eq!(rows[0].password, "pw");
			assert_eq!(rows[0].default_visibility, "EveryOne");
			raw_execute(
				&mut connection,
				"UPDATE accounts SET default_visibility = 'everyone' WHERE username = 'bad-legacy'",
			)
			.expect("repair legacy row");
		}

		let store = SqliteAccountStore::open(&database_path).expect("retry migration after repair");
		assert_eq!(
			store.account_at("bad-legacy"),
			Ok(Some(everyone_account("pw")))
		);
	}

	#[derive(Debug, diesel::QueryableByName)]
	struct LegacyRow {
		#[diesel(sql_type = diesel::sql_types::Text)]
		password: String,
		#[diesel(sql_type = diesel::sql_types::Text)]
		default_visibility: String,
	}

	#[test]
	fn malformed_stored_visibility_and_check_failure_map_to_internal_error() {
		let temp = TempDir::new("conversion-errors");
		let database_path = temp.path.join("accounts.sqlite3");
		let store = SqliteAccountStore::open(&database_path).expect("open persistent database");
		{
			let mut connection = open_raw_connection(&database_path);
			connection
				.batch_execute("DROP TABLE accounts;")
				.expect("drop accounts table");
			connection
				.batch_execute(LEGACY_ACCOUNTS_UP)
				.expect("create unconstrained table");
			raw_insert_account(&mut connection, "malformed", "pw", "followers-only")
				.expect("insert malformed stored visibility");
		}
		assert_eq!(
			store.account_at("malformed"),
			Err(AccountStoreError::Internal),
			"malformed stored visibility is an internal storage error"
		);

		{
			let mut connection = open_raw_connection(&database_path);
			connection
				.batch_execute("DROP TABLE accounts;")
				.expect("drop accounts table");
			connection
				.batch_execute(
					"CREATE TABLE accounts (
    username TEXT NOT NULL COLLATE BINARY PRIMARY KEY,
    password TEXT NOT NULL,
    default_visibility TEXT NOT NULL CHECK (default_visibility = 'impossible')
) STRICT;",
				)
				.expect("create table whose CHECK rejects every visibility");
		}
		assert_eq!(
			store.insert_account("alice", &everyone_account("pw")),
			Err(AccountStoreError::Internal),
			"CHECK failure is an internal storage error"
		);
		assert_eq!(
			dispatch_register(&store, "alice", "pw"),
			Err(InternalError::new()),
			"CHECK failure is not reinterpreted as duplicate signup"
		);
	}

	// Mirrors the storage boundary of `spec/Twitter.agda`'s `World.account-at`
	// key and total `Account` fields. Column metadata and SQLite collation are
	// storage mechanics outside the Agda model, so this test has no separate
	// Agda proof; exact binary equality also matches the exact-string semantics
	// used by `ImplProofs.register-dispatch-matches-spec`.
	#[test]
	fn fresh_migration_declares_account_columns_primary_key_and_binary_username() {
		let temp = TempDir::new("schema");
		let database_path = temp.path.join("accounts.sqlite3");
		let _store = SqliteAccountStore::open(&database_path).expect("open persistent database");
		let mut connection = open_raw_connection(&database_path);

		let columns = accounts_table_columns(&mut connection);
		assert_eq!(columns.len(), 3);
		assert_eq!(columns[0].name, "username");
		assert!(columns[0].column_type.eq_ignore_ascii_case("text"));
		assert_eq!(columns[0].not_null, 1);
		assert_eq!(columns[0].primary_key, 1);
		assert_eq!(columns[1].name, "password");
		assert!(columns[1].column_type.eq_ignore_ascii_case("text"));
		assert_eq!(columns[1].not_null, 1);
		assert_eq!(columns[1].primary_key, 0);
		assert_eq!(columns[2].name, "default_visibility");
		assert!(columns[2].column_type.eq_ignore_ascii_case("text"));
		assert_eq!(columns[2].not_null, 1);
		assert_eq!(columns[2].primary_key, 0);

		raw_insert_account(&mut connection, "Alice", "pw", "everyone")
			.expect("insert mixed-case username");
		raw_insert_account(&mut connection, "alice", "pw", "everyone")
			.expect("case-variant username is distinct");
		raw_insert_account(&mut connection, "", "pw", "everyone")
			.expect("empty username is stored exactly");
		assert!(
			raw_insert_account(&mut connection, "Alice", "other", "everyone").is_err(),
			"exact duplicate username must violate the primary key"
		);
	}

	// Aligns with ImplProofs.visibility-encoding-preserves-reflects-and-classifies:
	// stored spellings decode to exactly the two spec Visibility values and
	// every other spelling has no Visibility. The SQLite CHECK enforcement is
	// the storage-level reflection of the closed spec type.
	#[test]
	fn sqlite_schema_accepts_both_visibilities_and_rejects_malformed_spellings() {
		let temp = TempDir::new("visibility");
		let database_path = temp.path.join("accounts.sqlite3");
		let store = SqliteAccountStore::open(&database_path).expect("open persistent database");
		let mut connection = open_raw_connection(&database_path);

		raw_insert_account(&mut connection, "everyone-user", "pw1", "everyone")
			.expect("insert everyone spelling");
		raw_insert_account(&mut connection, "followers-user", "pw2", "followers_only")
			.expect("insert followers_only spelling");

		assert_eq!(
			store.account_at("everyone-user"),
			Ok(Some(Account {
				password: "pw1".to_owned(),
				default_visibility: Visibility::Everyone,
			}))
		);
		assert_eq!(
			store.account_at("followers-user"),
			Ok(Some(Account {
				password: "pw2".to_owned(),
				default_visibility: Visibility::FollowersOnly,
			}))
		);

		let malformed = [
			"",
			"Everyone",
			"FOLLOWERS_ONLY",
			"followers-only",
			" followers_only",
			"followers_only ",
			"everyone\n",
			"followers_only\n",
		];
		for (index, spelling) in malformed.iter().enumerate() {
			let username = format!("malformed-{index}");
			assert!(
				raw_insert_account(&mut connection, &username, "pw", spelling).is_err(),
				"malformed visibility {spelling:?} must be rejected"
			);
		}
	}

	// SQLite column constraints enforce the total Account fields from
	// spec/Twitter.agda; null and type mechanics are storage-level and outside
	// the Agda model. Numeric SQL literals are converted to TEXT by the columns'
	// TEXT affinity before the STRICT check, while BLOBs cannot be stored in a
	// STRICT TEXT column without a type error.
	#[test]
	fn sqlite_schema_rejects_nulls_missing_fields_and_non_text_values() {
		let temp = TempDir::new("constraints");
		let database_path = temp.path.join("accounts.sqlite3");
		let _store = SqliteAccountStore::open(&database_path).expect("open persistent database");
		let mut connection = open_raw_connection(&database_path);

		let invalid_statements = [
			"INSERT INTO accounts (username, password, default_visibility) VALUES (NULL, 'pw', 'everyone')",
			"INSERT INTO accounts (username, password, default_visibility) VALUES ('null-pw', NULL, 'everyone')",
			"INSERT INTO accounts (username, password, default_visibility) VALUES ('null-visibility', 'pw', NULL)",
			"INSERT INTO accounts (username, password) VALUES ('missing-visibility', 'pw')",
			"INSERT INTO accounts (username, default_visibility) VALUES ('missing-password', 'everyone')",
			"INSERT INTO accounts (password, default_visibility) VALUES ('pw', 'everyone')",
			"INSERT INTO accounts (username, password, default_visibility) VALUES (X'00', 'pw', 'everyone')",
			"INSERT INTO accounts (username, password, default_visibility) VALUES ('blob-pw', X'ab', 'everyone')",
			"INSERT INTO accounts (username, password, default_visibility) VALUES ('blob-visibility', 'pw', X'6162')",
		];
		for sql in invalid_statements {
			assert!(
				raw_execute(&mut connection, sql).is_err(),
				"statement must be rejected: {sql}"
			);
		}
	}

	// Aligns with ImplProofs.account-store-roundtrip-and-duplicate-matches-spec
	// and ImplProofs.account-equality-decides-structural-equality: stored
	// Account fields are read back exactly for both Visibility values across
	// empty, whitespace, newline, and Unicode passwords.
	#[test]
	fn sqlite_store_round_trips_passwords_exactly_for_both_visibilities() {
		let temp = TempDir::new("passwords");
		let database_path = temp.path.join("accounts.sqlite3");
		let cases = [
			("empty", "", Visibility::Everyone),
			("space", " ", Visibility::FollowersOnly),
			("tabs", "\t\t", Visibility::Everyone),
			("newlines", "line1\nline2\r\n", Visibility::FollowersOnly),
			("unicode", " päss 😀 \t", Visibility::Everyone),
		];

		{
			let store = SqliteAccountStore::open(&database_path).expect("open persistent database");
			for (username, password, default_visibility) in cases {
				let account = Account {
					password: password.to_owned(),
					default_visibility,
				};
				store
					.insert_account(username, &account)
					.expect("insert account");
				assert_eq!(store.account_at(username), Ok(Some(account)));
			}
		}

		{
			let store =
				SqliteAccountStore::open(&database_path).expect("reopen persistent database");
			for (username, password, default_visibility) in cases {
				assert_eq!(
					store.account_at(username),
					Ok(Some(Account {
						password: password.to_owned(),
						default_visibility,
					}))
				);
			}
		}
	}

	// The account survives restart and the migration/constraint boundary is
	// stable across repeated initialization. Row survival matches
	// ImplProofs.account-store-roundtrip-and-duplicate-matches-spec; re-running
	// the migration is SQLite initialization mechanics outside the Agda model.
	#[test]
	fn sqlite_store_reopen_and_reapply_preserve_rows_and_constraints() {
		let temp = TempDir::new("reopen-constraints");
		let database_path = temp.path.join("accounts.sqlite3");
		let expected = Account {
			password: "stored\n😀".to_owned(),
			default_visibility: Visibility::FollowersOnly,
		};

		{
			let store = SqliteAccountStore::open(&database_path).expect("open persistent database");
			store
				.insert_account("durable", &expected)
				.expect("insert persistent account");
		}

		{
			let store =
				SqliteAccountStore::open(&database_path).expect("reopen persistent database");
			assert_eq!(store.account_at("durable"), Ok(Some(expected.clone())));
			assert_eq!(
				store.insert_account("durable", &everyone_account("replacement")),
				Err(AccountStoreError::DuplicateUsername)
			);
			assert_eq!(store.account_at("durable"), Ok(Some(expected.clone())));
		}

		let mut connection = open_raw_connection(&database_path);
		connection
			.batch_execute(MIGRATION_UP)
			.expect("reapply idempotent initial migration");
		assert_eq!(
			accounts_table_columns(&mut connection).len(),
			3,
			"reapplying initialization keeps one accounts table"
		);
		assert!(
			raw_insert_account(&mut connection, "after-reapply", "pw", "Everyone").is_err(),
			"reapplied migration keeps the visibility check constraint"
		);
		assert!(
			raw_insert_account(&mut connection, "after-reapply", "pw", "everyone").is_ok(),
			"reapplied migration still accepts valid rows"
		);
		drop(connection);

		let store = SqliteAccountStore::open(&database_path).expect("reopen once more");
		assert_eq!(store.account_at("durable"), Ok(Some(expected)));
	}

	fn generated_visibility(g: &mut Gen) -> Visibility {
		if bool::arbitrary(g) {
			Visibility::Everyone
		} else {
			Visibility::FollowersOnly
		}
	}

	#[derive(Debug, Clone)]
	struct GeneratedVisibilityCase {
		raw: String,
		left: Visibility,
		right: Visibility,
	}

	impl Arbitrary for GeneratedVisibilityCase {
		fn arbitrary(g: &mut Gen) -> Self {
			Self {
				raw: String::arbitrary(g),
				left: generated_visibility(g),
				right: generated_visibility(g),
			}
		}

		fn shrink(&self) -> Box<dyn Iterator<Item = Self>> {
			empty_shrinker()
		}
	}

	// Mirrors ImplProofs.visibility-encoding-preserves-reflects-and-classifies.
	// The helper encoding is injective and decodes only the two spec spellings,
	// and the SQLite CHECK accepts exactly those spellings.
	#[quickcheck]
	fn prop_visibility_encoding_preserves_reflects_and_classifies(
		case: GeneratedVisibilityCase,
	) -> bool {
		let left_encoded = visibility_to_str(case.left);
		let right_encoded = visibility_to_str(case.right);
		let expected_decoded = match case.raw.as_str() {
			"everyone" => Some(Visibility::Everyone),
			"followers_only" => Some(Visibility::FollowersOnly),
			_ => None,
		};
		let encoding_ok = visibility_from_str(left_encoded) == Some(case.left)
			&& visibility_from_str(&case.raw) == expected_decoded
			&& ((left_encoded == right_encoded) == (case.left == case.right));

		let mut connection =
			SqliteConnection::establish(":memory:").expect("open in-memory database");
		connection
			.batch_execute(MIGRATION_UP)
			.expect("apply accounts migration");
		let accepted =
			raw_insert_account(&mut connection, "visibility-prop", "pw", &case.raw).is_ok();

		encoding_ok && accepted == expected_decoded.is_some()
	}

	#[derive(Debug, Clone)]
	struct GeneratedAccountCase {
		username: String,
		password: String,
		default_visibility: Visibility,
		second_username: String,
		second_password: String,
		second_visibility: Visibility,
	}

	impl Arbitrary for GeneratedAccountCase {
		fn arbitrary(g: &mut Gen) -> Self {
			let username = String::arbitrary(g);
			let second_username = if bool::arbitrary(g) {
				username.clone()
			} else {
				String::arbitrary(g)
			};
			Self {
				username,
				password: String::arbitrary(g),
				default_visibility: generated_visibility(g),
				second_username,
				second_password: String::arbitrary(g),
				second_visibility: generated_visibility(g),
			}
		}

		fn shrink(&self) -> Box<dyn Iterator<Item = Self>> {
			empty_shrinker()
		}
	}

	// Mirrors ImplProofs.account-store-roundtrip-and-duplicate-matches-spec:
	// inserting an arbitrary spec Account stores its exact password and
	// Visibility, a distinct exact username stores a second account, and a
	// duplicate exact username is rejected without changing the stored Account.
	#[quickcheck]
	fn prop_sqlite_account_roundtrip_and_duplicate_rejection(case: GeneratedAccountCase) -> bool {
		let store = match SqliteAccountStore::open(":memory:") {
			Ok(store) => store,
			Err(_) => return false,
		};
		let first = Account {
			password: case.password,
			default_visibility: case.default_visibility,
		};
		if store.insert_account(&case.username, &first) != Ok(()) {
			return false;
		}
		if store.account_at(&case.username) != Ok(Some(first.clone()))
			|| !store.account_exists(&case.username)
		{
			return false;
		}

		let second = Account {
			password: case.second_password,
			default_visibility: case.second_visibility,
		};
		let second_result = store.insert_account(&case.second_username, &second);
		if case.second_username == case.username {
			second_result == Err(AccountStoreError::DuplicateUsername)
				&& store.account_at(&case.username) == Ok(Some(first))
		} else {
			second_result == Ok(())
				&& store.account_at(&case.username) == Ok(Some(first))
				&& store.account_at(&case.second_username) == Ok(Some(second))
		}
	}
}
