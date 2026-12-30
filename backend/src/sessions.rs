//! Session validation: resolving a session token to an active account.
//!
//! Spec anchors (`spec/Twitter.agda`):
//!
//! - `SessionStatus` (line 58): `unused | active user | revoked`. The
//!   `sessions` table stores only `active`/`revoked` rows; an absent row —
//!   or an id that was never issued — is `unused` (`World.only-used-sids`:
//!   `¬ used-session-ids sid → session-at sid ≡ unused`).
//! - `ValidSession` (line 145): the witness `session-at sid ≡ active user` ∧
//!   `account-at user ≡ just acc` that a resolved session must provide.
//! - `can-have-valid-session` (line 261): the decidability [`resolve_session`]
//!   mirrors — `unused` and `revoked` have no witness; `active user` has one
//!   exactly when the username has an account (`World.only-valid-sessions`).
//! - `Step.failed-access` (line 462): any command whose extracted sid has no
//!   valid session steps `before → before` with result `expired`, which
//!   `spec/Interface.agda` maps to HTTP 401 `{"error": "session_expired"}`
//!   (`expired` → `outdated-login-token`). Validation failures are therefore
//!   always [`SessionOutcome::Expired`], never "denied": every `denied` rule
//!   in the spec presupposes `ValidSession` (authorization, a later task).
//! - `Step.session-timeout` (line 689): revocation is a sweep with no expiry
//!   timestamps, so "expired" means revoked/unknown, not time-based.
//! - `Step.login` (line 488) and `Step.failed-login-1`/`failed-login-2`
//!   (lines 505-514): the [`authenticate`] command — an existing account with
//!   a matching password issues an `active` session for a fresh `unused` sid
//!   (`issued-session`); a missing account or a mismatching password yields
//!   `login-failed` with the world unchanged (`before → before`).
//!
//! Resolution is a pure read: `failed-access` steps `before → before`, so the
//! resolver must not mutate any row (the middleware, a later task, runs it on
//! every request).
//!
//! Proofs: `ImplProofs.used-session-is-not-unused` (the forward direction of
//! `World.only-used-sids`: a used sid is never `unused`),
//! `ImplProofs.unused-session-has-no-witness`,
//! `ImplProofs.revoked-session-has-no-witness`,
//! `ImplProofs.active-session-with-account-is-valid`,
//! `ImplProofs.active-session-without-account-is-illegal`, and
//! `ImplProofs.failed-access-preserves-world`.
//! `ImplProofs.authenticate-issued-session-comes-from-login` and
//! `ImplProofs.authenticate-login-failed-comes-from-failed-login` pin the two
//! `authenticate` outcomes.

use diesel::prelude::*;
use diesel::sql_types::{BigInt, Text};

use crate::schema::sessions;
use crate::users::{Account, find_account};

/// The spec's `SessionStatus` (`spec/Twitter.agda`), stored as TEXT with the
/// schema's CHECK constraint (`sessions.status`). `unused` is row-absence
/// (`World.only-used-sids`), not a stored value, so the enum carries exactly
/// the two stored constructors; the SQL literals `'active'` / `'revoked'`
/// mirror them.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, diesel::types::Enum)]
#[diesel(sql_type = Text)]
pub enum SessionStatus {
	#[diesel(rename = "active")]
	Active,
	#[diesel(rename = "revoked")]
	Revoked,
}

/// A row of the `sessions` table: `World.session-at` for a used id. There is
/// deliberately no foreign key on `username` (the schema must never reject a
/// representable state; account existence is guaranteed behaviorally by
/// `ValidSession` / `World.only-valid-sessions`).
#[derive(Queryable, Insertable, Clone, Debug, PartialEq, Eq)]
#[diesel(table_name = sessions)]
pub struct Session {
	pub id: i64,
	pub username: String,
	pub status: SessionStatus,
}

/// The outcome of [`resolve_session`], mirroring the two sides of
/// `can-have-valid-session`: `Active` is the `ValidSession` witness
/// (`session-at sid ≡ active username` ∧ `account-at username ≡ just
/// account`), `Expired` is "no valid session exists" — an unused (absent or
/// unissued) sid, a revoked sid, or the degenerate `active` session whose
/// username has no account (`World.only-valid-sessions`). The HTTP layer (a
/// later task) reports `Expired` as 401 `session_expired`
/// (`spec/Interface.agda`: `expired` → `outdated-login-token`), per
/// `Step.failed-access`, which leaves the world unchanged.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SessionOutcome {
	Active { username: String, account: Account },
	Expired,
}

/// Implements session validation: resolves a session token (`sid`) to the
/// `ValidSession` witness or to [`SessionOutcome::Expired`], mirroring the
/// four-branch case analysis of `can-have-valid-session` (`spec/Twitter.agda`):
///
/// 1. no `sessions` row for `sid` (`unused`, including never-issued ids) ⇒
///    `Expired`;
/// 2. status `revoked` ⇒ `Expired`;
/// 3. status `active` and the username has an account ⇒ `Active` with the
///    stored username and account (the `ValidSession` witness);
/// 4. status `active` and the username has no account ⇒ `Expired` (the
///    degenerate state `World.only-valid-sessions` rules out in a valid
///    world; the resolver must not panic or error).
///
/// Read-only: resolution must not mutate any row (`Step.failed-access`:
/// `before → before`).
pub fn resolve_session(conn: &mut SqliteConnection, sid: i64) -> QueryResult<SessionOutcome> {
	// Branch 1: `unused`. No `sessions` row for `sid` — either never issued
	// (`World.only-used-sids`) or, since ids are never reused, absent. No
	// valid-session witness exists (`ImplProofs.unused-session-has-no-witness`).
	let session = sessions::table
		.filter(sessions::id.eq(sid))
		.first::<Session>(conn)
		.optional()?;
	let Some(session) = session else {
		return Ok(SessionOutcome::Expired);
	};

	// Branch 2: `revoked` (after `Step.logout` or the `Step.session-timeout`
	// sweep). No witness (`ImplProofs.revoked-session-has-no-witness`).
	if session.status != SessionStatus::Active {
		return Ok(SessionOutcome::Expired);
	}

	// Branches 3 and 4 (`can-have-valid-session`'s `active user` case): the
	// witness exists exactly when the username has an account. A degenerate
	// `active` session without an account is illegal in a valid world
	// (`ImplProofs.active-session-without-account-is-illegal`, via
	// `World.only-valid-sessions`), but the schema has no FK on
	// `sessions.username`, so map it to `Expired` rather than error.
	match crate::users::find_account(conn, &session.username)? {
		Some(account) => Ok(SessionOutcome::Active {
			username: session.username,
			account,
		}),
		None => Ok(SessionOutcome::Expired),
	}
}

/// Revokes a session — the production side of `Step.logout`
/// (`spec/Twitter.agda:675-687`): `World.session-at before sid ≡ active
/// user` becomes `World.session-at after sid ≡ revoked` (a `sessions.status`
/// flip `active → revoked`; the table's CHECK constraint
/// `status IN ('active', 'revoked')` is the storage mechanism), and the
/// rule's unchanged-clause (lines 680-686) leaves every other sid's
/// `session-at`, every `account-at`, every `post-at`, the whole `follows`
/// relation, and the derived `newest-first` untouched — the single-row
/// `UPDATE` below writes exactly that row. The revoked sid then has no
/// valid-session witness (`ImplProofs.revoked-session-has-no-witness` /
/// `logout-revokes-the-session`), so `resolve_session` maps it to `Expired`.
///
/// The flip is ONE atomic statement, guarded by `status = 'active'` and the
/// existence of an account for the session's username (the schema has no FK
/// on `sessions.username`; `World.only-valid-sessions` is behavioral): an
/// invalid sid — unused, already `revoked`, or `active` without an account —
/// matches zero rows and writes nothing, the `failed-access` side of the
/// route (`ImplProofs.logout-result-is-success-or-expired`,
/// `failed-access-preserves-world`), with no TOCTOU between check and write.
/// The return value distinguishes the two disjuncts of that lemma: `true`
/// when the session was revoked (`success`), `false` when the sid was
/// invalid (`expired`, world untouched).
pub fn revoke_session(conn: &mut SqliteConnection, sid: i64) -> QueryResult<bool> {
	let revoked = diesel::sql_query(
		"UPDATE sessions SET status = 'revoked' \
		 WHERE id = ? \
		   AND status = 'active' \
		   AND EXISTS (SELECT 1 FROM accounts WHERE accounts.username = sessions.username)",
	)
	.bind::<BigInt, _>(sid)
	.execute(conn)?;
	Ok(revoked > 0)
}

/// The outcome of [`authenticate`], mirroring the `authenticate` command's
/// conclusions (`spec/Twitter.agda:488-514`): `Issued { sid }` is
/// `issued-session sid` (`Step.login`), `Failed` is `login-failed`
/// (`Step.failed-login-1` / `Step.failed-login-2`, both of which step
/// `before → before` — the failed login writes nothing).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LoginOutcome {
	Issued { sid: i64 },
	Failed,
}

/// Implements `authenticate username passwd` (`Interface.agda:348`:
/// `from-input (login username passwd) = authenticate username passwd`), the
/// three `Step` rules of `spec/Twitter.agda:488-514`:
///
/// - [`LoginOutcome::Failed`] — `Step.failed-login-1` (no account for
///   `username`, `World.account-at before username ≡ nothing`) or
///   `Step.failed-login-2` (the account exists but `Account.password user ≢
///   passwd`): result `login-failed`, world unchanged (`before → before`), so
///   nothing is written.
/// - [`LoginOutcome::Issued { sid }`] — `Step.login`: the account exists, its
///   password matches, and the issued sid is `unused` before the step. The
///   `AUTOINCREMENT` allocator supplies a fresh sid (ids are never reused, so
///   the sid was `unused` — `World.only-used-sids`), and one atomic INSERT
///   stores `session-at after sid ≡ active username` with every other part of
///   the `World` unchanged (a single-row INSERT writes exactly one row).
///
/// Matching proofs: `ImplProofs.authenticate-issued-session-comes-from-login`
/// (an `issued-session` outcome can only come from `Step.login`),
/// `ImplProofs.authenticate-login-failed-comes-from-failed-login` (a
/// `login-failed` outcome can only come from `failed-login-1`/`failed-login-2`),
/// and `ImplProofs.active-session-with-account-is-valid` (the issued session is
/// a `ValidSession` witness for the known user).
pub fn authenticate(
	conn: &mut SqliteConnection,
	username: &str,
	passwd: &str,
) -> QueryResult<LoginOutcome> {
	// `Step.failed-login-1`: no account ⇒ `login-failed`, world unchanged.
	// Return before touching any table, so the failed path writes nothing.
	let Some(account) = find_account(conn, username)? else {
		return Ok(LoginOutcome::Failed);
	};

	// `Step.failed-login-2`: the account's password differs ⇒ `login-failed`,
	// world unchanged. (The password is stored as given — `users::Account` —
	// so the comparison is the spec's `Account.password user ≡ passwd`.)
	if account.password != passwd {
		return Ok(LoginOutcome::Failed);
	}

	// `Step.login`: one atomic INSERT of the `active` session row. The
	// `AUTOINCREMENT` allocator supplies the fresh `unused` sid (the
	// `session-at before sid ≡ unused` hypothesis), and the INSERT is the only
	// write, so every other part of the `World` is unchanged.
	diesel::insert_into(sessions::table)
		.values((
			sessions::username.eq(username),
			sessions::status.eq(SessionStatus::Active),
		))
		.execute(conn)?;

	// `last_insert_rowid` is the rowid of this connection's most recent
	// statement — the INSERT just executed; a successful SQLite INSERT always
	// records a rowid.
	let sid = conn
		.last_insert_rowid()
		.expect("a successful INSERT always records a rowid")
		.get();
	Ok(LoginOutcome::Issued { sid })
}

#[cfg(test)]
mod tests {
	use std::path::Path;

	use diesel::prelude::*;
	use diesel::sqlite::SqliteConnection;

	use super::{Session, SessionOutcome, SessionStatus, resolve_session, revoke_session};
	use crate::db::establish;
	use crate::schema::{accounts, sessions};
	use crate::users::{Account, Visibility, find_account, register};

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

	fn all_sessions(conn: &mut SqliteConnection) -> Vec<Session> {
		sessions::table
			.order(sessions::id.asc())
			.load::<Session>(conn)
			.expect("load sessions")
	}

	fn all_accounts(conn: &mut SqliteConnection) -> Vec<Account> {
		accounts::table
			.order(accounts::username.asc())
			.load::<Account>(conn)
			.expect("load accounts")
	}

	fn seed_session(conn: &mut SqliteConnection, sid: i64, username: &str, status: SessionStatus) {
		diesel::insert_into(sessions::table)
			.values((
				sessions::id.eq(sid),
				sessions::username.eq(username),
				sessions::status.eq(status),
			))
			.execute(conn)
			.expect("seed session");
	}

	/// Mirrors `ImplProofs.active-session-with-account-is-valid` (the
	/// `active user` + `account-at ≡ just acc` branch of
	/// `can-have-valid-session`): a used, active session whose username has an
	/// account resolves to the `ValidSession` witness — exactly the stored
	/// username and account.
	#[test]
	fn active_session_resolves_to_account() {
		let mut conn = mem();
		register(&mut conn, "alice", "secret").expect("register alice");
		seed_session(&mut conn, 1, "alice", SessionStatus::Active);
		let outcome = resolve_session(&mut conn, 1).expect("resolve an active session");
		assert_eq!(
			outcome,
			SessionOutcome::Active {
				username: "alice".to_owned(),
				account: account("alice", "secret"),
			},
			"the resolver must return the ValidSession witness"
		);
	}

	/// Mirrors `ImplProofs.unused-session-has-no-witness` (the `unused`
	/// branch): a sid with no `sessions` row is `unused`
	/// (`World.only-used-sids`) and has no valid session, so it resolves to
	/// `Expired` — `Step.failed-access` steps such a command `before → before`
	/// with result `expired`.
	#[test]
	fn absent_session_is_expired() {
		let mut conn = mem();
		register(&mut conn, "alice", "secret").expect("register alice");
		assert_eq!(
			resolve_session(&mut conn, 42).expect("resolve an unused sid"),
			SessionOutcome::Expired,
			"an unused sid has no valid session, even if accounts exist"
		);
	}

	/// Mirrors `ImplProofs.revoked-session-has-no-witness` (the `revoked`
	/// branch): a revoked session (after `Step.logout` or the
	/// `Step.session-timeout` sweep) has no valid session and resolves to
	/// `Expired`.
	#[test]
	fn revoked_session_is_expired() {
		let mut conn = mem();
		register(&mut conn, "alice", "secret").expect("register alice");
		seed_session(&mut conn, 1, "alice", SessionStatus::Revoked);
		assert_eq!(
			resolve_session(&mut conn, 1).expect("resolve a revoked session"),
			SessionOutcome::Expired
		);
	}

	/// The degenerate fourth branch of `can-have-valid-session`: an `active`
	/// session whose username has no account. Such a world is illegal
	/// (`ImplProofs.active-session-without-account-is-illegal`, via
	/// `World.only-valid-sessions`), but the schema deliberately has no FK on
	/// `sessions.username`, so the database can represent the state; the
	/// resolver must map it to `Expired` rather than panic or error.
	#[test]
	fn active_session_without_account_is_expired() {
		let mut conn = mem();
		seed_session(&mut conn, 1, "ghost", SessionStatus::Active);
		assert_eq!(
			resolve_session(&mut conn, 1).expect("resolving must not error"),
			SessionOutcome::Expired
		);
	}

	/// `World.only-used-sids`: an id that was never issued is `unused`.
	/// `sessions.id` is AUTOINCREMENT and ids are never reused
	/// (`ImplProofs.allocations-distinct`), so a sid beyond the issued ids
	/// resolves to `Expired`.
	#[test]
	fn unissued_id_is_expired() {
		let mut conn = mem();
		register(&mut conn, "alice", "secret").expect("register alice");
		seed_session(&mut conn, 1, "alice", SessionStatus::Active);
		seed_session(&mut conn, 2, "alice", SessionStatus::Revoked);
		assert_eq!(
			resolve_session(&mut conn, 999).expect("resolve an unissued sid"),
			SessionOutcome::Expired
		);
	}

	/// TEXT uses BINARY collation, so session usernames are case-sensitive,
	/// matching Agda's `String` equality (`≟ₛ`, used by `_≟active_`): an
	/// `active Alice` session does not resolve to the account `alice` (the
	/// username `Alice` has no account, so the session is `Expired`).
	#[test]
	fn session_usernames_are_case_sensitive() {
		let mut conn = mem();
		register(&mut conn, "alice", "pw").expect("register alice");
		seed_session(&mut conn, 1, "Alice", SessionStatus::Active);
		assert_eq!(
			resolve_session(&mut conn, 1).expect("resolve"),
			SessionOutcome::Expired,
			"'Alice' and 'alice' are distinct usernames"
		);
		seed_session(&mut conn, 2, "alice", SessionStatus::Active);
		assert_eq!(
			resolve_session(&mut conn, 2).expect("resolve"),
			SessionOutcome::Active {
				username: "alice".to_owned(),
				account: account("alice", "pw"),
			}
		);
	}

	/// `Step.failed-access` steps `before → before`: the expired outcome
	/// leaves the world unchanged (`ImplProofs.failed-access-preserves-world`),
	/// so resolving a session token is a pure read — repeated resolution must
	/// return the same result and change no row.
	#[test]
	fn resolve_does_not_mutate() {
		let mut conn = mem();
		register(&mut conn, "alice", "secret").expect("register alice");
		seed_session(&mut conn, 1, "alice", SessionStatus::Active);
		seed_session(&mut conn, 2, "alice", SessionStatus::Revoked);
		let sessions_before = all_sessions(&mut conn);
		let accounts_before = all_accounts(&mut conn);

		let first = resolve_session(&mut conn, 1).expect("resolve");
		let second = resolve_session(&mut conn, 1).expect("resolve");
		assert_eq!(first, second, "resolution must be stable");
		assert_eq!(
			all_sessions(&mut conn),
			sessions_before,
			"sessions must not change"
		);
		assert_eq!(
			all_accounts(&mut conn),
			accounts_before,
			"accounts must not change"
		);
	}

	/// The program must be reentrant: a session seeded on a persistent
	/// database must resolve identically after re-establishing the connection.
	#[test]
	fn session_survives_reestablish() {
		let db = temp_db("sessions-reentrant");
		let outcome;
		{
			let mut conn = establish(&db).expect("first establish");
			register(&mut conn, "alice", "secret").expect("register");
			seed_session(&mut conn, 1, "alice", SessionStatus::Active);
			outcome = resolve_session(&mut conn, 1).expect("resolve before reopening");
		}
		let mut conn =
			establish(&db).expect("second establish on an existing database must succeed");
		assert_eq!(
			resolve_session(&mut conn, 1).expect("resolve after reopening"),
			outcome,
			"sessions must survive re-establishment"
		);
		std::fs::remove_dir_all(db.parent().expect("db has a parent")).ok();
	}

	/// The resolver must agree with `World.account-at` on the witness account:
	/// the account it returns is exactly the one `find_account` reads.
	#[test]
	fn resolved_account_matches_find_account() {
		let mut conn = mem();
		register(&mut conn, "alice", "secret").expect("register alice");
		seed_session(&mut conn, 1, "alice", SessionStatus::Active);
		let outcome = resolve_session(&mut conn, 1).expect("resolve an active session");
		let SessionOutcome::Active { username, account } = outcome else {
			panic!("an active session with an account must resolve to Active")
		};
		assert_eq!(
			find_account(&mut conn, &username).expect("find account"),
			Some(account),
			"the resolved account must be the stored account-at of the session's username"
		);
	}

	/// Mirrors `ImplProofs.logout-step-is-not-a-no-op` (cited by the logout
	/// section of `ImplProofs.agda`): a successful logout steps `before →
	/// after` with `before ≢ after` — the target session row's status
	/// actually flips from `active` to `revoked`, while every other row is
	/// untouched (the unchanged-clause of `Step.logout`,
	/// `ImplProofs.logout-preserves-rest-of-world`).
	#[test]
	fn revoke_session_changes_the_session_status() {
		let mut conn = mem();
		register(&mut conn, "alice", "secret").expect("register alice");
		register(&mut conn, "bob", "secret").expect("register bob");
		seed_session(&mut conn, 1, "alice", SessionStatus::Active);
		seed_session(&mut conn, 2, "bob", SessionStatus::Revoked);
		assert!(
			revoke_session(&mut conn, 1).expect("revoke an active session"),
			"the valid session is revoked (the success disjunct)"
		);
		let rows = all_sessions(&mut conn);
		assert_eq!(
			rows[0].status,
			SessionStatus::Revoked,
			"the target flips to revoked"
		);
		assert_eq!(
			rows[1].status,
			SessionStatus::Revoked,
			"the other row is untouched"
		);
	}

	/// Mirrors the `expired` disjunct of
	/// `ImplProofs.logout-result-is-success-or-expired` and
	/// `ImplProofs.failed-access-preserves-world`: an invalid sid — already
	/// `revoked`, unused, or `active` without an account — writes nothing
	/// (the world is byte-identical) and still resolves `Expired`.
	#[test]
	fn revoke_session_invalid_sid_writes_nothing() {
		let mut conn = mem();
		register(&mut conn, "alice", "secret").expect("register alice");
		// sid 1: already revoked; sid 2: active but no account for "carol"
		// (the degenerate state the schema's missing FK allows); sid 3:
		// unused (no row).
		seed_session(&mut conn, 1, "alice", SessionStatus::Revoked);
		seed_session(&mut conn, 2, "carol", SessionStatus::Active);
		let before = all_sessions(&mut conn);
		assert!(
			!revoke_session(&mut conn, 1).expect("revoke a revoked session"),
			"an already-revoked sid is not a success"
		);
		assert!(
			!revoke_session(&mut conn, 3).expect("revoke an unused sid"),
			"an unused sid is not a success"
		);
		assert!(
			!revoke_session(&mut conn, 2).expect("revoke an account-less session"),
			"an active session without an account is not a success"
		);
		assert_eq!(all_sessions(&mut conn), before, "the world is untouched");
		assert_eq!(
			resolve_session(&mut conn, 1).expect("resolve the revoked session"),
			SessionOutcome::Expired
		);
	}
}
