//! Users: `World.account-at` and the two `Step.register` transitions.
//!
//! Spec anchors (`spec/Twitter.agda`):
//!
//! - `Step.create-account` (line 468): `register u p` succeeds **iff**
//!   `World.account-at before u ≡ nothing`, stores `account p everyone`, and
//!   changes nothing else. The implementation maps this to
//!   [`SignupOutcome::Created`].
//! - `Step.failed-create-account` (line 483): if the account already exists,
//!   `register` fails with `signup-failed` and leaves the world unchanged
//!   (`FailedRegisterDoesNothing`, `spec/Proofs.agda`). The implementation
//!   maps this to [`SignupOutcome::AlreadyExists`], which the HTTP layer (a
//!   later task) reports as `signup-error`.
//!
//! `spec/Interface.agda` has no delete-account or update-account endpoint
//! ("the model has no way to forget an account"), so users are create-only:
//! there is deliberately no update or delete function here.
//!
//! Proofs: `ImplProofs.register-preserves-other-accounts` and
//! `ImplProofs.failed-register-preserves-world`.

use diesel::prelude::*;
use diesel::sql_types::Text;

use crate::schema::accounts;

/// The spec's `Visibility` (`spec/Twitter.agda`), stored as TEXT with the
/// schema's CHECK constraint (`accounts.default_visibility`,
/// `posts.visibility`), so illegal values are unrepresentable. The SQL
/// literals `'everyone'` / `'followers-only'` mirror the spec's constructors.
/// `diesel::types::Enum` generates the `ToSql`/`FromSql` pair (via the text
/// mapping), plus `AsExpression` and `FromSqlRow`/`Queryable`, so the enum
/// round-trips through TEXT columns.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, diesel::types::Enum)]
#[diesel(sql_type = Text)]
pub enum Visibility {
	#[diesel(rename = "everyone")]
	Everyone,
	#[diesel(rename = "followers-only")]
	FollowersOnly,
}

/// The spec's `Account` record (`World.account-at : String → Maybe Account`).
/// The password is stored as given for now; hashing belongs to the
/// signup/login task and must preserve `authenticate`'s semantics.
#[derive(Queryable, Insertable, Clone, Debug, PartialEq, Eq)]
#[diesel(table_name = accounts)]
pub struct Account {
	pub username: String,
	pub password: String,
	pub default_visibility: Visibility,
}

/// The outcome of [`register`], mirroring the two `Step.register`
/// transitions: `Created` is `success` (`Step.create-account`),
/// `AlreadyExists` is `signup-failed` (`Step.failed-create-account`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SignupOutcome {
	Created(Account),
	AlreadyExists,
}

/// Implements `Step.create-account` / `Step.failed-create-account`: inserts a
/// new account with `default_visibility = everyone` (the spec always
/// registers with `everyone`; the SQL column DEFAULT is only a backstop) and
/// maps a unique-violation on `accounts.username` to
/// [`SignupOutcome::AlreadyExists`]. All other database errors propagate.
pub fn register(
	conn: &mut SqliteConnection,
	username: &str,
	password: &str,
) -> QueryResult<SignupOutcome> {
	use diesel::result::DatabaseErrorKind;
	use diesel::result::Error::DatabaseError;

	diesel::insert_into(accounts::table)
		.values((
			accounts::username.eq(username),
			accounts::password.eq(password),
			accounts::default_visibility.eq(Visibility::Everyone),
		))
		.execute(conn)
		.map(|_| {
			SignupOutcome::Created(Account {
				username: username.to_owned(),
				password: password.to_owned(),
				default_visibility: Visibility::Everyone,
			})
		})
		.or_else(|error| {
			// `Step.failed-create-account`: the username already has an
			// account, so the insert violates the `accounts.username` primary
			// key (a unique violation in SQLite) and the world is unchanged.
			// Any other database error propagates.
			match error {
				DatabaseError(DatabaseErrorKind::UniqueViolation, _) => {
					Ok(SignupOutcome::AlreadyExists)
				}
				other => Err(other),
			}
		})
}

/// Implements `World.account-at`: the account stored for `username`, or
/// `None` if there is none (`account-at u ≡ nothing`). Also the building
/// block for the future `authenticate`.
pub fn find_account(conn: &mut SqliteConnection, username: &str) -> QueryResult<Option<Account>> {
	accounts::table
		.filter(accounts::username.eq(username))
		.first::<Account>(conn)
		.optional()
}

#[cfg(test)]
mod tests {
	use std::path::Path;

	use diesel::prelude::*;
	use diesel::sqlite::SqliteConnection;

	use super::{Account, SignupOutcome, Visibility, find_account, register};
	use crate::db::establish;
	use crate::schema::accounts;

	fn mem() -> SqliteConnection {
		establish(Path::new(":memory:")).expect("establish in-memory database")
	}

	fn temp_db(name: &str) -> std::path::PathBuf {
		let dir = std::env::temp_dir().join(format!("formal-twitter-{name}"));
		std::fs::create_dir_all(&dir).expect("create temp dir");
		dir.join("test.db")
	}

	fn account(username: &str, password: &str) -> Account {
		Account {
			username: username.to_owned(),
			password: password.to_owned(),
			default_visibility: Visibility::Everyone,
		}
	}

	fn all_accounts(conn: &mut SqliteConnection) -> Vec<Account> {
		accounts::table
			.order(accounts::username.asc())
			.load::<Account>(conn)
			.expect("load accounts")
	}

	/// Mirrors `Step.create-account`: registering a username without an
	/// account succeeds and stores `account passwd everyone` — the spec always
	/// registers with `everyone`.
	#[test]
	fn register_creates_account_with_default_visibility_everyone() {
		let mut conn = mem();
		let outcome = register(&mut conn, "alice", "secret").expect("register a new account");
		let expected = account("alice", "secret");
		assert_eq!(outcome, SignupOutcome::Created(expected.clone()));
		assert_eq!(
			find_account(&mut conn, "alice").expect("find account"),
			Some(expected),
			"the created account must be readable back"
		);
	}

	/// Mirrors `Step.failed-create-account` and
	/// `Proofs.FailedRegisterDoesNothing`: registering an existing username
	/// fails (`signup-failed`, i.e. [`SignupOutcome::AlreadyExists`]) and
	/// changes nothing — no row is inserted and other accounts are untouched.
	#[test]
	fn register_duplicate_returns_already_exists_and_changes_nothing() {
		let mut conn = mem();
		register(&mut conn, "alice", "pw1").expect("register alice");
		register(&mut conn, "bob", "pw2").expect("register bob");
		let before = all_accounts(&mut conn);
		let outcome =
			register(&mut conn, "alice", "pw3").expect("duplicate register must not error");
		assert_eq!(outcome, SignupOutcome::AlreadyExists);
		assert_eq!(
			all_accounts(&mut conn),
			before,
			"a failed register must change nothing"
		);
	}

	/// Mirrors `World.account-at ≡ just acc` after `Step.create-account`:
	/// reading the account back returns exactly what was stored.
	#[test]
	fn find_account_roundtrip() {
		let mut conn = mem();
		register(&mut conn, "alice", "secret").expect("register");
		assert_eq!(
			find_account(&mut conn, "alice").expect("find account"),
			Some(account("alice", "secret"))
		);
	}

	/// Mirrors `World.account-at u ≡ nothing` for a username that was never
	/// registered: `find_account` returns `None`, not an error.
	#[test]
	fn find_account_absent_returns_none() {
		let mut conn = mem();
		assert_eq!(
			find_account(&mut conn, "nobody").expect("find account"),
			None
		);
	}

	/// TEXT uses BINARY collation, so usernames are case-sensitive, matching
	/// Agda's `String` equality (`≟ₛ`): `alice` and `Alice` are distinct
	/// usernames, and both can hold an account.
	#[test]
	fn usernames_are_case_sensitive() {
		let mut conn = mem();
		register(&mut conn, "Alice", "pw").expect("register Alice");
		assert_eq!(
			find_account(&mut conn, "alice").expect("find account"),
			None,
			"usernames are case-sensitive"
		);
		assert_eq!(
			find_account(&mut conn, "Alice").expect("find account"),
			Some(account("Alice", "pw"))
		);
		register(&mut conn, "alice", "pw2").expect("register alice");
		assert_eq!(
			find_account(&mut conn, "alice").expect("find account"),
			Some(account("alice", "pw2"))
		);
	}

	/// The program must be reentrant: an account registered on a persistent
	/// database must still be there after re-establishing the connection
	/// (data survives reopening).
	#[test]
	fn register_survives_reestablish() {
		let db = temp_db("users-reentrant");
		{
			let mut conn = establish(&db).expect("first establish");
			register(&mut conn, "alice", "secret").expect("register");
		}
		let mut conn =
			establish(&db).expect("second establish on an existing database must succeed");
		assert_eq!(
			find_account(&mut conn, "alice").expect("find account"),
			Some(account("alice", "secret")),
			"data must survive re-establishment"
		);
		std::fs::remove_dir_all(db.parent().expect("db has a parent")).ok();
	}
}
