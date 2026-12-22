use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use diesel::connection::SimpleConnection;
use diesel::prelude::*;
use diesel::result::Error as DieselError;
use diesel::sqlite::SqliteConnection;

use crate::domain::{Account, SessionId, SessionStatus, Visibility, World, WorldInvariantError};
use crate::schema::{accounts, sessions};

pub const MIGRATION_UP_SQL: &str =
	include_str!("../migrations/2026-12-22-000000_create_accounts_and_sessions/up.sql");
pub const MIGRATION_DOWN_SQL: &str =
	include_str!("../migrations/2026-12-22-000000_create_accounts_and_sessions/down.sql");

impl Visibility {
	pub const fn as_db_str(self) -> &'static str {
		match self {
			Self::Everyone => "everyone",
			Self::FollowersOnly => "followers-only",
		}
	}

	pub fn from_db_str(text: &str) -> Option<Self> {
		match text {
			"everyone" => Some(Self::Everyone),
			"followers-only" => Some(Self::FollowersOnly),
			_ => None,
		}
	}
}

#[derive(Clone, Debug, PartialEq, Eq, Queryable, Selectable)]
#[diesel(table_name = accounts)]
pub struct AccountRow {
	pub username: String,
	pub password: String,
	pub default_visibility: String,
}

impl AccountRow {
	pub fn from_account(username: &str, account: &Account) -> Self {
		Self {
			username: username.to_owned(),
			password: account.password.clone(),
			default_visibility: account.default_visibility.as_db_str().to_owned(),
		}
	}

	pub fn into_account(self) -> Option<(String, Account)> {
		let default_visibility = Visibility::from_db_str(&self.default_visibility)?;
		Some((
			self.username,
			Account {
				password: self.password,
				default_visibility,
			},
		))
	}
}

#[derive(Clone, Debug, Insertable)]
#[diesel(table_name = accounts)]
pub struct NewAccount<'a> {
	pub username: &'a str,
	pub password: &'a str,
	pub default_visibility: &'a str,
}

impl<'a> NewAccount<'a> {
	pub fn new(username: &'a str, password: &'a str, default_visibility: &'a str) -> Self {
		Self {
			username,
			password,
			default_visibility,
		}
	}

	pub fn from_account(username: &'a str, account: &'a Account) -> Self {
		Self::new(
			username,
			&account.password,
			account.default_visibility.as_db_str(),
		)
	}
}

#[derive(Clone, Debug, PartialEq, Eq, Queryable, Selectable)]
#[diesel(table_name = sessions)]
pub struct SessionRow {
	pub session_id: String,
	pub username: Option<String>,
}

impl SessionRow {
	pub fn from_status(session_id: &SessionId, status: &SessionStatus) -> Option<Self> {
		match status {
			SessionStatus::Unused => None,
			SessionStatus::Revoked => Some(Self {
				session_id: session_id.as_str().to_owned(),
				username: None,
			}),
			SessionStatus::Active(username) => Some(Self {
				session_id: session_id.as_str().to_owned(),
				username: Some(username.clone()),
			}),
		}
	}

	pub fn into_status(self) -> SessionStatus {
		match self.username {
			None => SessionStatus::Revoked,
			Some(username) => SessionStatus::Active(username),
		}
	}
}

#[derive(Clone, Debug, Insertable)]
#[diesel(table_name = sessions)]
pub struct NewSession<'a> {
	pub session_id: &'a str,
	pub username: Option<&'a str>,
}

impl<'a> NewSession<'a> {
	pub fn from_row(row: &'a SessionRow) -> Self {
		Self {
			session_id: &row.session_id,
			username: row.username.as_deref(),
		}
	}
}

#[derive(Debug)]
pub enum LoadError {
	Database(DieselError),
	InvalidVisibility { username: String, value: String },
	Invariant(WorldInvariantError),
}

impl fmt::Display for LoadError {
	fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
		match self {
			Self::Database(error) => write!(f, "database error: {error}"),
			Self::InvalidVisibility { username, value } => {
				write!(f, "invalid visibility {value:?} for account {username:?}")
			}
			Self::Invariant(error) => write!(f, "world invariant violation: {error:?}"),
		}
	}
}

impl std::error::Error for LoadError {}

impl From<DieselError> for LoadError {
	fn from(error: DieselError) -> Self {
		Self::Database(error)
	}
}

impl From<WorldInvariantError> for LoadError {
	fn from(error: WorldInvariantError) -> Self {
		Self::Invariant(error)
	}
}

pub fn establish(
	database_url: &str,
) -> Result<SqliteConnection, Box<dyn std::error::Error + Send + Sync>> {
	let mut connection = SqliteConnection::establish(database_url)?;
	configure_connection(&mut connection)?;
	Ok(connection)
}

pub fn configure_connection(connection: &mut SqliteConnection) -> QueryResult<()> {
	connection.batch_execute("PRAGMA foreign_keys = ON;")
}

pub fn apply_migration(connection: &mut SqliteConnection) -> QueryResult<()> {
	connection.batch_execute(MIGRATION_UP_SQL)
}

pub fn load_accounts(
	connection: &mut SqliteConnection,
) -> Result<BTreeMap<String, Account>, LoadError> {
	let rows = accounts::table
		.select(AccountRow::as_select())
		.load::<AccountRow>(connection)?;
	let mut loaded = BTreeMap::new();
	for row in rows {
		let AccountRow {
			username,
			password,
			default_visibility,
		} = row;
		let Some(visibility) = Visibility::from_db_str(&default_visibility) else {
			return Err(LoadError::InvalidVisibility {
				username,
				value: default_visibility,
			});
		};
		loaded.insert(
			username,
			Account {
				password,
				default_visibility: visibility,
			},
		);
	}
	Ok(loaded)
}

pub fn load_sessions(
	connection: &mut SqliteConnection,
) -> Result<BTreeMap<SessionId, SessionStatus>, LoadError> {
	let rows = sessions::table
		.select(SessionRow::as_select())
		.load::<SessionRow>(connection)?;
	let mut loaded = BTreeMap::new();
	for row in rows {
		let session_id = SessionId::new(row.session_id.as_str());
		let status = row.into_status();
		loaded.insert(session_id, status);
	}
	Ok(loaded)
}

pub fn load_world(connection: &mut SqliteConnection) -> Result<World, LoadError> {
	connection.transaction(|connection| {
		let accounts = load_accounts(connection)?;
		let sessions = load_sessions(connection)?;
		Ok(World::try_new(
			accounts,
			sessions,
			BTreeMap::new(),
			BTreeSet::new(),
			Vec::new(),
		)?)
	})
}

#[cfg(test)]
mod tests {
	use quickcheck::{Arbitrary, Gen};
	use quickcheck_macros::quickcheck;

	use super::*;
	use crate::domain::WorldInvariantError;
	use crate::schema::{accounts, sessions};

	fn setup() -> SqliteConnection {
		let mut connection = establish(":memory:").expect("in-memory sqlite connects");
		apply_migration(&mut connection).expect("up migration applies");
		connection
	}

	fn insert_account_row(
		connection: &mut SqliteConnection,
		username: &str,
		account: &Account,
	) -> QueryResult<usize> {
		let new_account = NewAccount::from_account(username, account);
		diesel::insert_into(accounts::table)
			.values(&new_account)
			.execute(connection)
	}

	fn insert_raw_account(
		connection: &mut SqliteConnection,
		username: &str,
		password: &str,
		default_visibility: &str,
	) -> QueryResult<usize> {
		let new_account = NewAccount::new(username, password, default_visibility);
		diesel::insert_into(accounts::table)
			.values(&new_account)
			.execute(connection)
	}

	fn insert_session_row(
		connection: &mut SqliteConnection,
		session_id: &SessionId,
		status: &SessionStatus,
	) -> QueryResult<usize> {
		match SessionRow::from_status(session_id, status) {
			Some(row) => insert_encoded_session(connection, &row),
			None => Ok(0),
		}
	}

	fn insert_encoded_session(
		connection: &mut SqliteConnection,
		row: &SessionRow,
	) -> QueryResult<usize> {
		let new_session = NewSession::from_row(row);
		diesel::insert_into(sessions::table)
			.values(&new_session)
			.execute(connection)
	}

	fn select_account_row(connection: &mut SqliteConnection, username: &str) -> Option<AccountRow> {
		accounts::table
			.filter(accounts::username.eq(username))
			.select(AccountRow::as_select())
			.first::<AccountRow>(connection)
			.optional()
			.expect("account select succeeds")
	}

	fn select_session_row(
		connection: &mut SqliteConnection,
		session_id: &str,
	) -> Option<SessionRow> {
		sessions::table
			.filter(sessions::session_id.eq(session_id))
			.select(SessionRow::as_select())
			.first::<SessionRow>(connection)
			.optional()
			.expect("session select succeeds")
	}

	fn delete_account(connection: &mut SqliteConnection, username: &str) -> QueryResult<usize> {
		diesel::delete(accounts::table.filter(accounts::username.eq(username))).execute(connection)
	}

	// Matches `account-database-roundtrip` and `account-row-roundtrip`.
	#[test]
	fn account_round_trips_password_and_visibility() {
		let mut connection = setup();
		let account = Account {
			password: "secret".to_owned(),
			default_visibility: Visibility::FollowersOnly,
		};
		insert_account_row(&mut connection, "alice", &account).expect("account inserts");

		let row = select_account_row(&mut connection, "alice").expect("account exists");
		assert_eq!(row, AccountRow::from_account("alice", &account));
		let (username, loaded) = row.into_account().expect("valid visibility decodes");
		assert_eq!(username, "alice");
		assert_eq!(loaded, account);
		assert!(select_account_row(&mut connection, "bob").is_none());
	}

	// Matches `insert-account-check-exact` and `visibility-decode-exact`.
	#[test]
	fn invalid_visibility_is_rejected() {
		let mut connection = setup();
		let result = insert_raw_account(&mut connection, "alice", "secret", "invalid");
		assert!(result.is_err());
		assert_eq!(Visibility::from_db_str("invalid"), None);
	}

	// Matches `insert-account-twice-rejected` and `insert-session-twice-rejected`.
	#[test]
	fn duplicate_usernames_and_session_ids_are_rejected() {
		let mut connection = setup();
		let account = Account {
			password: "secret".to_owned(),
			default_visibility: Visibility::Everyone,
		};
		insert_account_row(&mut connection, "alice", &account).expect("first account inserts");
		assert!(insert_account_row(&mut connection, "alice", &account).is_err());

		let session_id = SessionId::new("s1");
		insert_session_row(&mut connection, &session_id, &SessionStatus::Revoked)
			.expect("first session inserts");
		assert!(insert_session_row(&mut connection, &session_id, &SessionStatus::Revoked).is_err());
	}

	// Matches `session-row-roundtrip`, `session-row-preserves-id`, and
	// `session-stored-iff-used`.
	#[test]
	fn session_status_encoding_round_trips() {
		let mut connection = setup();
		let account = Account {
			password: "secret".to_owned(),
			default_visibility: Visibility::Everyone,
		};
		insert_account_row(&mut connection, "alice", &account).expect("account inserts");

		let active_id = SessionId::new("active-sid");
		let active = SessionStatus::Active("alice".to_owned());
		insert_session_row(&mut connection, &active_id, &active).expect("active session inserts");
		let active_row =
			select_session_row(&mut connection, active_id.as_str()).expect("active row exists");
		assert_eq!(
			active_row,
			SessionRow::from_status(&active_id, &active).expect("active encodes")
		);
		assert_eq!(active_row.into_status(), active);

		let revoked_id = SessionId::new("revoked-sid");
		insert_session_row(&mut connection, &revoked_id, &SessionStatus::Revoked)
			.expect("revoked session inserts");
		let revoked_row =
			select_session_row(&mut connection, revoked_id.as_str()).expect("revoked row exists");
		assert_eq!(revoked_row.username, None);
		assert_eq!(revoked_row.into_status(), SessionStatus::Revoked);

		let unused_id = SessionId::new("unused-sid");
		assert!(select_session_row(&mut connection, unused_id.as_str()).is_none());
		assert_eq!(
			SessionRow::from_status(&unused_id, &SessionStatus::Unused),
			None
		);
	}

	// Matches `insert-active-session-without-account-rejected` and
	// `insert-active-session-requires-account`.
	#[test]
	fn active_session_requires_existing_account() {
		let mut connection = setup();
		let session_id = SessionId::new("s1");
		let status = SessionStatus::Active("ghost".to_owned());
		let row = SessionRow::from_status(&session_id, &status).expect("active encodes");
		assert!(insert_encoded_session(&mut connection, &row).is_err());
	}

	// Matches `insert-revoked-session-without-account-allowed`.
	#[test]
	fn revoked_session_without_account_is_allowed() {
		let mut connection = setup();
		let session_id = SessionId::new("s1");
		insert_session_row(&mut connection, &session_id, &SessionStatus::Revoked)
			.expect("revoked session inserts");
		let row =
			select_session_row(&mut connection, session_id.as_str()).expect("revoked row exists");
		assert_eq!(row.username, None);
	}

	// Matches `account-then-active-session-delete-blocked-account` and SQLite
	// `ON DELETE RESTRICT`.
	#[test]
	fn deleting_account_referenced_by_active_session_fails() {
		let mut connection = setup();
		let account = Account {
			password: "secret".to_owned(),
			default_visibility: Visibility::Everyone,
		};
		insert_account_row(&mut connection, "alice", &account).expect("account inserts");
		let session_id = SessionId::new("s1");
		insert_session_row(
			&mut connection,
			&session_id,
			&SessionStatus::Active("alice".to_owned()),
		)
		.expect("active session inserts");
		assert!(delete_account(&mut connection, "alice").is_err());
	}

	// Matches `insert-active-session-requires-account` and
	// `active-session-row-has-account`.
	#[test]
	fn sessions_join_accounts() {
		let mut connection = setup();
		let account = Account {
			password: "secret".to_owned(),
			default_visibility: Visibility::Everyone,
		};
		insert_account_row(&mut connection, "alice", &account).expect("account inserts");
		let active_id = SessionId::new("s1");
		insert_session_row(
			&mut connection,
			&active_id,
			&SessionStatus::Active("alice".to_owned()),
		)
		.expect("active session inserts");
		let revoked_id = SessionId::new("s2");
		insert_session_row(&mut connection, &revoked_id, &SessionStatus::Revoked)
			.expect("revoked session inserts");

		let rows: Vec<(String, String)> = sessions::table
			.inner_join(accounts::table)
			.select((sessions::session_id, accounts::username))
			.load::<(String, String)>(&mut connection)
			.expect("join query succeeds");
		assert_eq!(rows, vec![("s1".to_owned(), "alice".to_owned())]);
	}

	// The loaded world satisfies the spec invariants proved by
	// `only-used-sids-sound`, `only-used-sids-complete`, and
	// `only-valid-sessions-sound`.
	#[test]
	fn loader_reconstructs_valid_world() {
		let mut connection = setup();
		let account = Account {
			password: "secret".to_owned(),
			default_visibility: Visibility::FollowersOnly,
		};
		insert_account_row(&mut connection, "alice", &account).expect("account inserts");
		let active_id = SessionId::new("s1");
		insert_session_row(
			&mut connection,
			&active_id,
			&SessionStatus::Active("alice".to_owned()),
		)
		.expect("active session inserts");
		let revoked_id = SessionId::new("s2");
		insert_session_row(&mut connection, &revoked_id, &SessionStatus::Revoked)
			.expect("revoked session inserts");

		let world = load_world(&mut connection).expect("valid database loads");
		assert_eq!(world.validate(), Ok(()));
		assert_eq!(world.account_at("alice"), Some(&account));
		assert_eq!(
			world.session_at(&active_id),
			SessionStatus::Active("alice".to_owned())
		);
		assert_eq!(world.session_at(&revoked_id), SessionStatus::Revoked);
		assert_eq!(
			world.session_at(&SessionId::new("missing")),
			SessionStatus::Unused
		);
		let used: BTreeSet<SessionId> = world.used_session_ids().cloned().collect();
		assert_eq!(used, BTreeSet::from([active_id, revoked_id]));
	}

	// Matches `only_valid_sessions_rejects_active_session_without_account` via
	// the loader's `World::try_new` validation path.
	#[test]
	fn loader_rejects_active_session_without_account() {
		let mut connection = SqliteConnection::establish(":memory:").expect("sqlite connects");
		apply_migration(&mut connection).expect("up migration applies");
		let session_id = SessionId::new("ghost-sid");
		insert_session_row(
			&mut connection,
			&session_id,
			&SessionStatus::Active("ghost".to_owned()),
		)
		.expect("foreign keys are off so raw row inserts");

		let result = load_world(&mut connection);
		assert!(matches!(
			result,
			Err(LoadError::Invariant(WorldInvariantError::OnlyValidSessions {
				session,
				username,
			})) if session == session_id && username == "ghost"
		));
	}

	#[derive(Clone, Debug)]
	struct ArbVisibility(Visibility);

	impl Arbitrary for ArbVisibility {
		fn arbitrary(generator: &mut Gen) -> Self {
			if bool::arbitrary(generator) {
				Self(Visibility::Everyone)
			} else {
				Self(Visibility::FollowersOnly)
			}
		}
	}

	#[derive(Clone, Debug)]
	struct ArbAccount {
		username: String,
		account: Account,
	}

	impl Arbitrary for ArbAccount {
		fn arbitrary(generator: &mut Gen) -> Self {
			let account = Account {
				password: String::arbitrary(generator),
				default_visibility: ArbVisibility::arbitrary(generator).0,
			};
			Self {
				username: String::arbitrary(generator),
				account,
			}
		}
	}

	#[derive(Clone, Debug)]
	struct ArbSession {
		session_id: SessionId,
		status: SessionStatus,
	}

	impl Arbitrary for ArbSession {
		fn arbitrary(generator: &mut Gen) -> Self {
			let status = match u8::arbitrary(generator) % 3 {
				0 => SessionStatus::Unused,
				1 => SessionStatus::Revoked,
				_ => SessionStatus::Active(String::arbitrary(generator)),
			};
			Self {
				session_id: SessionId::new(String::arbitrary(generator)),
				status,
			}
		}
	}

	#[quickcheck]
	fn prop_visibility_roundtrip(raw: ArbVisibility) -> bool {
		Visibility::from_db_str(raw.0.as_db_str()) == Some(raw.0)
	}

	#[quickcheck]
	fn prop_visibility_decode_is_exact(text: String) -> bool {
		match Visibility::from_db_str(&text) {
			Some(visibility) => text == visibility.as_db_str(),
			None => text != "everyone" && text != "followers-only",
		}
	}

	#[quickcheck]
	fn prop_account_row_roundtrip(raw: ArbAccount) -> bool {
		let row = AccountRow::from_account(&raw.username, &raw.account);
		let decoded = row.clone().into_account();
		decoded == Some((raw.username, raw.account))
	}

	#[quickcheck]
	fn prop_session_row_roundtrip(raw: ArbSession) -> bool {
		let row = SessionRow::from_status(&raw.session_id, &raw.status);
		let decoded = row
			.map(SessionRow::into_status)
			.unwrap_or(SessionStatus::Unused);
		decoded == raw.status
	}

	#[quickcheck]
	fn prop_session_row_preserves_id(raw: ArbSession) -> bool {
		SessionRow::from_status(&raw.session_id, &raw.status)
			.is_none_or(|row| row.session_id == raw.session_id.as_str())
	}

	#[quickcheck]
	fn prop_session_stored_iff_used(raw: ArbSession) -> bool {
		let stored = SessionRow::from_status(&raw.session_id, &raw.status).is_some();
		stored == (raw.status != SessionStatus::Unused)
	}

	#[quickcheck]
	fn prop_account_database_roundtrip(raw: ArbAccount) -> bool {
		let mut connection = setup();
		insert_account_row(&mut connection, &raw.username, &raw.account)
			.expect("valid account row inserts");
		let expected = AccountRow::from_account(&raw.username, &raw.account);
		let stored = select_account_row(&mut connection, &raw.username);
		let decoded = stored.clone().and_then(AccountRow::into_account);
		stored == Some(expected) && decoded == Some((raw.username, raw.account))
	}

	#[quickcheck]
	fn prop_session_database_roundtrip(raw: ArbSession) -> bool {
		let mut connection = setup();
		if let SessionStatus::Active(username) = &raw.status {
			let account = Account {
				password: "pw".to_owned(),
				default_visibility: Visibility::Everyone,
			};
			insert_account_row(&mut connection, username, &account).expect("account inserts");
		}
		insert_session_row(&mut connection, &raw.session_id, &raw.status)
			.expect("session row inserts");
		let expected = SessionRow::from_status(&raw.session_id, &raw.status);
		let stored = select_session_row(&mut connection, raw.session_id.as_str());
		let decoded = stored
			.clone()
			.map(SessionRow::into_status)
			.unwrap_or(SessionStatus::Unused);
		stored == expected && decoded == raw.status
	}

	#[quickcheck]
	fn prop_check_constraint_accepts_exactly_labels(default_visibility: String) -> bool {
		let mut connection = setup();
		let inserted =
			insert_raw_account(&mut connection, "alice", "pw", &default_visibility).is_ok();
		inserted == Visibility::from_db_str(&default_visibility).is_some()
	}

	#[quickcheck]
	fn prop_active_session_requires_existing_account(raw: ArbSession, username: String) -> bool {
		let mut connection = setup();
		let status = SessionStatus::Active(username);
		let row = SessionRow::from_status(&raw.session_id, &status).expect("active encodes");
		insert_encoded_session(&mut connection, &row).is_err()
	}

	#[quickcheck]
	fn prop_revoked_session_without_account_allowed(raw: ArbSession) -> bool {
		let mut connection = setup();
		insert_session_row(&mut connection, &raw.session_id, &SessionStatus::Revoked)
			.expect("revoked session inserts");
		select_session_row(&mut connection, raw.session_id.as_str())
			.is_some_and(|row| row.username.is_none())
	}

	#[quickcheck]
	fn prop_delete_referenced_account_rejected(raw: ArbAccount) -> bool {
		let mut connection = setup();
		insert_account_row(&mut connection, &raw.username, &raw.account).expect("account inserts");
		let session_id = SessionId::new("active-sid");
		insert_session_row(
			&mut connection,
			&session_id,
			&SessionStatus::Active(raw.username.clone()),
		)
		.expect("active session inserts");
		delete_account(&mut connection, &raw.username).is_err()
	}

	#[quickcheck]
	fn prop_duplicate_account_rejected(raw: ArbAccount) -> bool {
		let mut connection = setup();
		insert_account_row(&mut connection, &raw.username, &raw.account).expect("account inserts");
		insert_raw_account(&mut connection, &raw.username, "other", "everyone").is_err()
	}

	#[quickcheck]
	fn prop_duplicate_session_rejected(raw: ArbSession) -> bool {
		let mut connection = setup();
		insert_session_row(&mut connection, &raw.session_id, &SessionStatus::Revoked)
			.expect("session inserts");
		insert_session_row(&mut connection, &raw.session_id, &SessionStatus::Revoked).is_err()
	}
}
