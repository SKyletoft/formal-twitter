//! Shared test fixtures for the integration tests in `backend/tests/`: a
//! temporary database file, and a [`Fixture`] builder that creates users,
//! follow edges, and posts of each visibility level.
//!
//! Every fixture operation goes through the production [`Command`] and
//! [`step`], so a fixture cannot drift from production semantics; the only
//! direct SQL is the one pre-state no `Step` produces — an account whose
//! stored default visibility is `followers-only` ([`seed_private_account`];
//! `create-account` always stores `everyone`, `spec/Twitter.agda:470-483`),
//! the same convention as `make_followers_only` in `src/step.rs:588`.
//!
//! # Ids
//!
//! The helpers insert in call order, and the schema's `AUTOINCREMENT` ids
//! mirror the model's `next_pid`/`next_sid` starting at one: on a fresh
//! database the first [`Fixture::post`] gets id 1 and the first
//! [`Fixture::login`] issues session 1.
//!
//! # Proof alignment
//!
//! Each helper's doc comment names the `spec/Twitter.agda` rule it runs and
//! the theorem of `backend/ImplProofs.agda` that proves the same equation
//! (section 8.6 for the single steps, section 7.4 for the `World`
//! accessors, section 2 for the schema invariants).  The fixture layer adds
//! no new spec facts — it composes those equations — so section 21 of
//! ImplProofs.agda carries the one equation that is not an instance of them,
//! the `followers-only` reply visibility `tests/fixtures.rs` reads back.
//!
//! The module is shared by several test crates, and every integration test
//! is its own crate that compiles its own copy of it, so each crate sees the
//! whole API and reports the parts it does not use as dead.  The lint stays
//! on — nothing here is allowed wholesale — and only the two pieces that are
//! genuinely one shared surface, [`open_db`] and the [`Fixture`] builder,
//! carry an `allow` naming that reason, so a helper nobody reaches still
//! warns.

use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};

use diesel::prelude::*;
use diesel::sqlite::SqliteConnection;

use formal_twitter::db::connect;
use formal_twitter::schema::accounts;
use formal_twitter::step::{Command, Outcome, step};
use formal_twitter::world::{Visibility, World};

/// A database file that removes itself (and its WAL sidecars) on drop.
/// Integration tests are separate crates and cannot see the crate's
/// `#[cfg(test)]` `testutil::TempDb`, so this is the shared copy.
pub struct TempDb {
	pub path: PathBuf,
}

impl TempDb {
	pub fn new(tag: &str) -> Self {
		static COUNTER: AtomicUsize = AtomicUsize::new(0);
		let n = COUNTER.fetch_add(1, Ordering::SeqCst);
		let path = std::env::temp_dir().join(format!(
			"formal-twitter-{tag}-{}-{n}.sqlite3",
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

/// Open (and migrate) a fresh database file for `tag` and return the file
/// handle — which removes itself on drop — together with a live connection.
///
/// `connect` applies any pending migrations, so the connection is ready for
/// [`Fixture`]; reopening the same file is a no-op (the reentrancy the loop
/// requires, `src/db.rs:1-11`).
#[allow(
	dead_code,
	reason = "one shared surface, used by a subset of the test crates"
)]
pub fn open_db(tag: &str) -> (TempDb, SqliteConnection) {
	let db = TempDb::new(tag);
	let conn =
		connect(&db.path).unwrap_or_else(|e| panic!("cannot open {}: {e}", db.path.display()));
	(db, conn)
}

/// The pre-state fixture: store `name` with `password` and a
/// `followers-only` default visibility.
///
/// No `Step` produces this — `create-account` (`spec/Twitter.agda:470-483`)
/// always stores `account passwd everyone` — so the stored default is flipped
/// directly, the same convention as `make_followers_only` in `src/step.rs:588`
/// and the seeded `carol` of the flow tests.  The registration itself goes
/// through the production `Register` step, so the account row is the one
/// `create-account` writes.
///
/// Idempotent, for the restart paths: on a reopened database the register
/// answers `signup-failed` and stores nothing (`failed-create-account`,
/// `spec/Twitter.agda:485-488`), and the flip sets the same value again, so
/// re-seeding is a no-op — but only for the password it was seeded with, so
/// a name already held under a *different* password is a panic rather than a
/// silent overwrite of that account.  Proof of the stored flag's shape:
/// section 2 of ImplProofs.agda (`CHECK (default_visibility IN (0, 1))`),
/// and `t-register-fresh` / `t-register-duplicate`, section 8.6, for the two
/// outcomes.
pub fn seed_private_account(conn: &mut SqliteConnection, name: &str, password: &str) {
	let outcome = step(
		conn,
		Command::Register {
			username: name.to_string(),
			password: password.to_string(),
		},
	)
	.unwrap_or_else(|e| panic!("the register step failed: {e}"));
	match outcome {
		Outcome::Success => {}
		Outcome::SignupFailed => {
			let stored = World::new(conn)
				.account_at(name)
				.map(|account| account.password);
			assert_eq!(
				stored.as_deref(),
				Some(password),
				"{name} is held under another password, so this seed would overwrite its account"
			);
		}
		other => panic!("expected a fresh or a held name, got {other:?}"),
	}
	diesel::update(accounts::table.filter(accounts::username.eq(name)))
		.set(accounts::default_visibility.eq(Visibility::FollowersOnly as i32))
		.execute(conn)
		.unwrap_or_else(|e| panic!("the followers-only flip failed: {e}"));
}

/// A fixture builder over a migrated connection: it creates the users,
/// follow edges, and posts the tests run on, always through the production
/// [`step`].  Build one with [`Fixture::new`] over a connection from
/// [`open_db`], or over any connection that already holds the pre-state.
pub struct Fixture<'a> {
	conn: &'a mut SqliteConnection,
}

#[allow(
	dead_code,
	reason = "one shared surface, used by a subset of the test crates"
)]
impl<'a> Fixture<'a> {
	pub fn new(conn: &'a mut SqliteConnection) -> Self {
		Self { conn }
	}

	/// The underlying connection, for reads the fixture does not cover.
	pub fn conn(&mut self) -> &mut SqliteConnection {
		self.conn
	}

	/// `create-account` (`spec/Twitter.agda:470-483`): register a fresh user
	/// with an `everyone` default — the reachable-by-`Step` account of the
	/// two visibility levels ([`Fixture::private_user`] seeds the other one).
	/// Panics unless the name is fresh.
	/// Proof: `t-register-fresh`, section 8.6 of ImplProofs.agda.
	pub fn user(&mut self, name: &str, password: &str) {
		let outcome = step(
			self.conn,
			Command::Register {
				username: name.to_string(),
				password: password.to_string(),
			},
		)
		.unwrap_or_else(|e| panic!("the register step failed: {e}"));
		assert_eq!(outcome, Outcome::Success, "the name must be fresh");
	}

	/// The pre-state fixture of a `followers-only` account: register, then
	/// flip the stored default — see [`seed_private_account`].  Idempotent,
	/// so a reopened database re-seeds to the same state.
	/// Proof: pre-state convention (no `Step` produces it); section 2 of
	/// ImplProofs.agda for the stored flag's shape.
	pub fn private_user(&mut self, name: &str, password: &str) {
		seed_private_account(self.conn, name, password);
	}

	/// `login` (`spec/Twitter.agda:490-505`): authenticate and return the
	/// issued session id.  Panics unless the credentials match.
	/// Proof: `t-login-success`, section 8.6 of ImplProofs.agda.
	pub fn login(&mut self, name: &str, password: &str) -> i32 {
		let outcome = step(
			self.conn,
			Command::Authenticate {
				username: name.to_string(),
				password: password.to_string(),
			},
		)
		.unwrap_or_else(|e| panic!("the authenticate step failed: {e}"));
		match outcome {
			Outcome::IssuedSession(sid) => sid,
			other => panic!("expected a session, got {other:?}"),
		}
	}

	/// `follow-user` (`spec/Twitter.agda:655-664`): add one edge of the
	/// `follows` relation.  The followee must be registered (the schema's
	/// foreign keys; `t-follow-deviation` covers the unregistered name).
	/// Proof: `t-follow`, section 8.6 of ImplProofs.agda.
	pub fn follow(&mut self, sid: i32, followee: &str) {
		let outcome = step(
			self.conn,
			Command::Follow {
				sid,
				followee: followee.to_string(),
			},
		)
		.unwrap_or_else(|e| panic!("the follow step failed: {e}"));
		assert_eq!(outcome, Outcome::Success, "the followee must be registered");
	}

	/// `unfollow-user` (`spec/Twitter.agda:666-675`): remove one edge of the
	/// `follows` relation.  Proof: `t-unfollow`, section 8.6 of
	/// ImplProofs.agda.
	pub fn unfollow(&mut self, sid: i32, followee: &str) {
		let outcome = step(
			self.conn,
			Command::Unfollow {
				sid,
				followee: followee.to_string(),
			},
		)
		.unwrap_or_else(|e| panic!("the unfollow step failed: {e}"));
		assert_eq!(outcome, Outcome::Success);
	}

	/// `publish sid txt nothing` (`spec/Twitter.agda:387-399`): a top-level
	/// post takes the author's default visibility (`new-post`,
	/// `spec/Twitter.agda:209-211`) — so this one helper produces **both**
	/// visibility levels: `everyone` from a [`Fixture::user`],
	/// `followers-only` from a [`Fixture::private_user`].  Returns the new
	/// post id.
	/// Proof: `t-publish-post`, section 8.6 of ImplProofs.agda.
	pub fn post(&mut self, sid: i32, text: &str) -> i32 {
		self.publish(sid, text, None)
	}

	/// `publish sid txt (just ppid)` (`spec/Twitter.agda:401-422`): a reply
	/// takes the parent's visibility (`new-reply`, `spec/Twitter.agda:213-217`)
	/// — an `everyone` parent passes the author's default through, a
	/// `followers-only` parent forces `followers-only` — and the parent must
	/// be readable by the session.  Returns the new post id.
	/// Proofs: `t-publish-reply` and `t-reply-vis`, section 8.6 of
	/// ImplProofs.agda.
	pub fn reply(&mut self, sid: i32, text: &str, parent: i32) -> i32 {
		self.publish(sid, text, Some(parent))
	}

	fn publish(&mut self, sid: i32, text: &str, parent: Option<i32>) -> i32 {
		let outcome = step(
			self.conn,
			Command::Publish {
				sid,
				text: text.to_string(),
				parent,
			},
		)
		.unwrap_or_else(|e| panic!("the publish step failed: {e}"));
		match outcome {
			Outcome::CreatedPost(pid) => pid,
			other => panic!("expected a post, got {other:?}"),
		}
	}

	/// `like-post` (`spec/Twitter.agda:587-613`): the post must be readable
	/// by the session (`can-read-post`, `spec/Twitter.agda:285-340`).
	/// Proof: `t-like`, section 8.6 of ImplProofs.agda.
	pub fn like(&mut self, sid: i32, pid: i32) {
		let outcome = step(self.conn, Command::Like { sid, pid })
			.unwrap_or_else(|e| panic!("the like step failed: {e}"));
		assert_eq!(outcome, Outcome::Success, "the post must be readable");
	}

	/// `unlike-post` (`spec/Twitter.agda:621-647`): the post must be
	/// readable by the session.  Proof: `t-unlike`, section 8.6 of
	/// ImplProofs.agda.
	pub fn unlike(&mut self, sid: i32, pid: i32) {
		let outcome = step(self.conn, Command::Unlike { sid, pid })
			.unwrap_or_else(|e| panic!("the unlike step failed: {e}"));
		assert_eq!(outcome, Outcome::Success, "the post must be readable");
	}

	/// `delete-post` (`spec/Twitter.agda:430-449`): the author flips the
	/// status to `deleted`; the row stays as a tombstone.
	/// Proof: `t-delete`, section 8.6 of ImplProofs.agda.
	pub fn delete(&mut self, sid: i32, pid: i32) {
		let outcome = step(self.conn, Command::Delete { sid, pid })
			.unwrap_or_else(|e| panic!("the delete step failed: {e}"));
		assert_eq!(
			outcome,
			Outcome::Success,
			"the author must delete its own post"
		);
	}

	/// The stored world, read through the production accessors — the same
	/// view the flow tests' `stored()` reads off the tables.
	/// Proof: the section 7.4 accessor laws of ImplProofs.agda.
	pub fn world(&mut self) -> World<'_> {
		World::new(self.conn)
	}
}
