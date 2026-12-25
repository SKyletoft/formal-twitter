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
const DEFAULT_VISIBILITY_EVERYONE: &str = "everyone";
const DEFAULT_VISIBILITY_FOLLOWERS_ONLY: &str = "followers_only";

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
		connection
			.batch_execute(MIGRATION_UP)
			.map_err(|_| AccountStoreError::Internal)?;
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
	use std::path::PathBuf;
	use std::sync::atomic::{AtomicU64, Ordering};

	use diesel::Connection;
	use diesel::connection::SimpleConnection;
	use diesel::sqlite::SqliteConnection;
	use quickcheck::{Arbitrary, Gen, empty_shrinker};
	use quickcheck_macros::quickcheck;

	use super::{Account, AccountStore, AccountStoreError, SqliteAccountStore, dispatch_register};
	use crate::auth_validation::{SignupLookup, validate_signup};
	use crate::http_error::InternalError;
	use crate::interface::SpecResult;
	use crate::request_validation::{
		API_METHOD, Request, SIGNUP_ROUTE, SignupRequest, decode_request,
	};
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
}
