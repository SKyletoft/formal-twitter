//! The `Step` relation of `spec/Twitter.agda` as transitions over the stored
//! tables. [`step`] is the dispatcher: every [`Command`] maps to the spec's
//! `Result` (as [`Outcome`]), and the world is left untouched exactly when
//! the spec's `failed-*` constructors leave it untouched.
//!
//! | spec constructors                    | command                          |
//! | ------------------------------------ | -------------------------------- |
//! | `create-account`                     | [`Command::Register`]            |
//! | `failed-create-account`              | duplicate [`Command::Register`]  |
//! | `login`                              | [`Command::Authenticate`]        |
//! | `failed-login-1`, `failed-login-2`   | unknown user / wrong password    |
//! | `logout`                             | [`Command::RevokeToken`]         |
//! | `successful-post`                    | [`Command::Publish`]             |
//! | `successful-reply`                   | [`Command::Publish`] with parent |
//! | `failed-reply`                       | reply to an unreadable post      |
//! | `delete-post`                        | [`Command::Delete`]              |
//! | `failed-delete-non-existant-post`, `failed-delete-not-author` | missing post / not the author |
//! | `failed-access`                      | invalid session id               |
//! | `read-post-logged-in`, `read-post-anonymously`, `cant-read-post-*` | [`Command::ReadPost`] |
//! | `get-personal-timeline`, `get-private-global-timeline`, `get-public-global-timeline` | [`Command::ReadPersonalTimeline`], [`Command::ReadGlobalTimeline`] |
//! | `like-post`, `failed-like-post`      | [`Command::Like`]                |
//! | `unlike-post`, `failed-unlike-post`  | [`Command::Unlike`]              |
//! | `follow-user`, `unfollow-user`       | [`Command::Follow`], [`Command::Unfollow`] |
//!
//! `session-timeout` (`time-passes`) has no command here: the task covers
//! the explicit transitions only.
//!
//! Design notes, each tied to a spec premise:
//!
//! * Every command whose `extract-sid` is `just sid` first checks
//!   [`valid_session`] (`can-have-valid-session`); an `unused` or `revoked`
//!   session answers [`Outcome::Expired`] and leaves the world untouched
//!   (`failed-access`).
//! * [`Command::Register`] inserts with `default-visibility = everyone`
//!   (`create-account` stores `account passwd everyone`) and maps the unique
//!   violation of the `accounts` primary key to [`Outcome::SignupFailed`]
//!   (`failed-create-account`); the insert is atomic, so a failed one leaves
//!   the world unchanged.
//! * [`Command::Authenticate`] inserts the session row only after the account
//!   exists and the password matches (`failed-login-1/2` leave no row behind,
//!   so the world is unchanged). The `AUTOINCREMENT` id is fresh
//!   (`CreateNew`), so `session-at before sid ≡ unused` holds for it, and
//!   `last_insert_rowid` hands it out (`login`'s `issued-session sid`).
//! * [`Command::RevokeToken`] keeps the row and flips `revoked` (`logout`),
//!   so the sid stays used (`only-used-sids`).
//! * [`Command::Publish`] derives the reply's visibility from the parent
//!   (`new-reply`): an `everyone` parent gives the account's default
//!   visibility, a `followers-only` parent gives `followers-only`; a
//!   top-level post gets the account's default (`new-post`). Post and
//!   `timelines` entry go in one transaction; `seq = pid` makes
//!   `newest-first` the publication order (ids are monotonic, so no ties).
//!   The parent's `replies` needs no update: `post_at` derives them from
//!   `posts.parent`.
//! * [`Command::Delete`] flips `status` to `deleted` and keeps the row and
//!   its timeline entry: `delete-post` leaves `newest-first` unchanged, and
//!   the tombstone drops out of the read predicates only.
//! * [`Command::Like`], [`Command::Unlike`], [`Command::Follow`] and
//!   [`Command::Unfollow`] are idempotent (`INSERT OR IGNORE` / `DELETE` on
//!   a set), mirroring `add-follower`, `remove-follower`, and the order-free
//!   `no-duplicate-likes`.
//! * Timelines compose exactly as the spec does: filters first (`filter`,
//!   `filterᵇ`), then `take n` — [`newest_first`] is the input of the
//!   composition.
//! * Two places where the schema is stricter than the spec, both resolved as
//!   [`Outcome::Denied`]: following an unregistered name (the `follows`
//!   foreign keys require both endpoints registered, while the spec's
//!   `follow-user` has no existence premise), and an anonymous read of a
//!   post that is not public and live (the spec defines no `Step`
//!   constructor for it; `Denied` is the only sane `to-output` mapping).

use std::error::Error;
use std::fmt::{Display, Formatter};

use diesel::prelude::*;
use diesel::result::{DatabaseErrorKind, Error as DieselError};
use diesel::sql_types::{Integer, Text};
use diesel::sqlite::SqliteConnection;

use crate::schema::{accounts, follows, likes, posts, sessions, timelines};
use crate::world::{Account, Post, PostStatus, SessionStatus, Visibility, World};

/// `spec/Twitter.agda` `Command`, minus `time-passes` (the task covers the
/// explicit transitions only; `session-timeout` is not modelled here).
///
/// The JSON representation (`crate::server`) is serde's default externally
/// tagged one: the variant name (`Publish`, `ReadPost`, …) is the key and
/// the variant's fields the value. The variant names mirror the spec's
/// `publish`, `read-post`, … constructors, so a response names the command
/// `from-input` (`Interface.agda:346`) dispatched.
#[derive(Clone, Debug, Eq, PartialEq, serde::Serialize)]
pub enum Command {
	/// `publish sid txt (just ppid)` / `publish sid txt nothing`.
	Publish {
		sid: i32,
		text: String,
		parent: Option<i32>,
	},
	/// `delete sid pid`.
	Delete { sid: i32, pid: i32 },
	/// `read-post (just sid) pid` / `read-post nothing pid`.
	ReadPost { sid: Option<i32>, pid: i32 },
	/// `read-personal-timeline sid n`.
	ReadPersonalTimeline { sid: i32, n: usize },
	/// `read-global-timeline (just sid) n` / `read-global-timeline nothing n`.
	ReadGlobalTimeline { sid: Option<i32>, n: usize },
	/// `authenticate username passwd`.
	Authenticate { username: String, password: String },
	/// `revoke-token sid`.
	RevokeToken { sid: i32 },
	/// `register username passwd`.
	Register { username: String, password: String },
	/// `follow sid followee`.
	Follow { sid: i32, followee: String },
	/// `unfollow sid followee`.
	Unfollow { sid: i32, followee: String },
	/// `like sid pid`.
	Like { sid: i32, pid: i32 },
	/// `unlike sid pid`.
	Unlike { sid: i32, pid: i32 },
}

impl Command {
	/// `spec/Twitter.agda` `extract-sid`: the session id the command carries,
	/// if any.
	pub fn extract_sid(&self) -> Option<i32> {
		match self {
			Command::Publish { sid, .. } => Some(*sid),
			Command::Delete { sid, .. } => Some(*sid),
			Command::ReadPost { sid, .. } => *sid,
			Command::ReadPersonalTimeline { sid, .. } => Some(*sid),
			Command::ReadGlobalTimeline { sid, .. } => *sid,
			Command::Authenticate { .. } => None,
			Command::RevokeToken { sid } => Some(*sid),
			Command::Register { .. } => None,
			Command::Follow { sid, .. } => Some(*sid),
			Command::Unfollow { sid, .. } => Some(*sid),
			Command::Like { sid, .. } => Some(*sid),
			Command::Unlike { sid, .. } => Some(*sid),
		}
	}
}

/// `spec/Twitter.agda` `Result`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Outcome {
	/// `success`.
	Success,
	/// `denied`.
	Denied,
	/// `expired`.
	Expired,
	/// `login-failed`.
	LoginFailed,
	/// `signup-failed`.
	SignupFailed,
	/// `returned-timeline xs`.
	ReturnedTimeline(Vec<i32>),
	/// `issued-session sid`.
	IssuedSession(i32),
	/// `created-post pid`.
	CreatedPost(i32),
	/// `returned-post author txt likes replies`.
	ReturnedPost {
		author: String,
		text: String,
		likes: usize,
		replies: Vec<i32>,
	},
}

/// Failures the spec does not model (I/O errors, a database corrupted behind
/// our back): every expected failure maps to an [`Outcome`], so anything
/// else is a bug and fails loudly instead of mistyping the state.
#[derive(Debug)]
pub enum StepError {
	/// A Diesel error that is not one of the expected constraint violations.
	Database(DieselError),
}

impl Display for StepError {
	fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
		match self {
			StepError::Database(e) => write!(f, "the database rejected the step: {e}"),
		}
	}
}

impl Error for StepError {}

impl From<DieselError> for StepError {
	fn from(e: DieselError) -> Self {
		Self::Database(e)
	}
}

/// `can-have-valid-session`: `session-at sid ≡ active user` and
/// `account-at user ≡ just acc`. `None` for an `unused` or `revoked`
/// session; an active session always has an account behind it (the `sessions`
/// foreign key, `only-valid-sessions`), so there is no third case.
fn valid_session(world: &mut World<'_>, sid: i32) -> Option<(String, Account)> {
	match world.session_at(sid) {
		SessionStatus::Active(user) => world.account_at(&user).map(|acc| (user, acc)),
		SessionStatus::Unused | SessionStatus::Revoked => None,
	}
}

/// `can-read-post`: a valid session, a stored post that is live, and either
/// `everyone` visibility or `followers-only` with the session's user
/// following the post's author. The spec has no author exemption: a user
/// cannot read their own followers-only post unless they follow themselves
/// (`post-is-public` / `post-is-private` are the only constructors).
fn can_read_post(world: &mut World<'_>, sid: i32, pid: i32) -> bool {
	let Some((user, _)) = valid_session(world, sid) else {
		return false;
	};
	let Some(post) = world.post_at(pid) else {
		return false;
	};
	post.status == PostStatus::Live
		&& (post.visibility == Visibility::Everyone || world.follows(&user, &post.author))
}

/// `is-post-public`: the post exists and is `everyone`-visible and live —
/// the filter `read-global-timeline nothing` and the anonymous `read-post`
/// use.
fn is_post_public(world: &mut World<'_>, pid: i32) -> bool {
	world.post_at(pid).is_some_and(|post| {
		post.visibility == Visibility::Everyone && post.status == PostStatus::Live
	})
}

/// `follows-post-author`: `user` follows the post's author; `false` for a
/// post that does not exist (the spec's `nothing` branch).
fn follows_post_author(world: &mut World<'_>, user: &str, pid: i32) -> bool {
	world
		.post_at(pid)
		.is_some_and(|post| world.follows(user, &post.author))
}

/// The `returned-post author txt likes replies` of a stored post
/// (`return-post`: the like *count* and the reply list).
fn returned_post(post: &Post) -> Outcome {
	Outcome::ReturnedPost {
		author: post.author.clone(),
		text: post.text.clone(),
		likes: post.likes.len(),
		replies: post.replies.clone(),
	}
}

/// Apply `cmd` to the stored world: one dispatch per `Step` constructor.
///
/// The world is read through [`World`] accessors and written with Diesel
/// directly; multi-statement writes run in a transaction, so a step either
/// fully happens or does not happen at all — the spec's `before`/`after`
/// worlds are always related by a single `Step`.
pub fn step(conn: &mut SqliteConnection, cmd: Command) -> Result<Outcome, StepError> {
	match cmd {
		Command::Register { username, password } => {
			match diesel::insert_into(accounts::table)
				.values((
					accounts::username.eq(&username),
					accounts::password.eq(&password),
					accounts::default_visibility.eq(Visibility::Everyone as i32),
				))
				.execute(conn)
			{
				Ok(_) => Ok(Outcome::Success),
				Err(DieselError::DatabaseError(DatabaseErrorKind::UniqueViolation, _)) => {
					Ok(Outcome::SignupFailed)
				}
				Err(e) => Err(e.into()),
			}
		}
		Command::Authenticate { username, password } => {
			let account = {
				let mut world = World::new(conn);
				world.account_at(&username)
			};
			let Some(account) = account else {
				return Ok(Outcome::LoginFailed);
			};
			if account.password != password {
				return Ok(Outcome::LoginFailed);
			}
			diesel::insert_into(sessions::table)
				.values((sessions::username.eq(&username), sessions::revoked.eq(0)))
				.execute(conn)?;
			let sid = conn
				.last_insert_rowid()
				.map(|id| id.get() as i32)
				.expect("the insert succeeded, so the rowid exists");
			Ok(Outcome::IssuedSession(sid))
		}
		Command::RevokeToken { sid } => {
			let session = {
				let mut world = World::new(conn);
				valid_session(&mut world, sid)
			};
			let Some((_, _)) = session else {
				return Ok(Outcome::Expired);
			};
			diesel::update(sessions::table.filter(sessions::id.eq(sid)))
				.set(sessions::revoked.eq(1))
				.execute(conn)?;
			Ok(Outcome::Success)
		}
		Command::Publish { sid, text, parent } => conn.transaction(|conn| {
			let (user, visibility) = {
				let mut world = World::new(conn);
				let Some((user, acc)) = valid_session(&mut world, sid) else {
					return Ok(Outcome::Expired);
				};
				let visibility = match parent {
					None => acc.default_visibility,
					Some(ppid) => {
						if !can_read_post(&mut world, sid, ppid) {
							return Ok(Outcome::Denied);
						}
						let ppost = world
							.post_at(ppid)
							.expect("can-read-post implies post-at answers");
						match ppost.visibility {
							Visibility::Everyone => acc.default_visibility,
							Visibility::FollowersOnly => Visibility::FollowersOnly,
						}
					}
				};
				(user, visibility)
			};
			diesel::insert_into(posts::table)
				.values((
					posts::author.eq(&user),
					posts::text.eq(&text),
					posts::visibility.eq(visibility as i32),
					posts::status.eq(PostStatus::Live as i32),
					posts::parent.eq(parent),
				))
				.execute(conn)?;
			let pid = conn
				.last_insert_rowid()
				.map(|id| id.get() as i32)
				.expect("the insert succeeded, so the rowid exists");
			diesel::insert_into(timelines::table)
				.values((timelines::post_id.eq(pid), timelines::seq.eq(pid)))
				.execute(conn)?;
			Ok(Outcome::CreatedPost(pid))
		}),
		Command::Delete { sid, pid } => {
			let authorized = {
				let mut world = World::new(conn);
				match valid_session(&mut world, sid) {
					None => return Ok(Outcome::Expired),
					Some((user, _)) => match world.post_at(pid) {
						None => return Ok(Outcome::Denied),
						Some(post) => post.author == user,
					},
				}
			};
			if !authorized {
				return Ok(Outcome::Denied);
			}
			diesel::update(posts::table.filter(posts::id.eq(pid)))
				.set(posts::status.eq(PostStatus::Deleted as i32))
				.execute(conn)?;
			Ok(Outcome::Success)
		}
		Command::ReadPost { sid, pid } => {
			let mut world = World::new(conn);
			Ok(match sid {
				Some(sid) => match valid_session(&mut world, sid) {
					None => Outcome::Expired,
					Some((user, _)) => match world.post_at(pid) {
						None => Outcome::Denied,
						Some(post) => {
							if post.status != PostStatus::Live
								|| (post.visibility == Visibility::FollowersOnly
									&& !world.follows(&user, &post.author))
							{
								Outcome::Denied
							} else {
								returned_post(&post)
							}
						}
					},
				},
				None => match world.post_at(pid) {
					Some(post)
						if post.visibility == Visibility::Everyone
							&& post.status == PostStatus::Live =>
					{
						returned_post(&post)
					}
					// The spec defines no `Step` constructor for an anonymous
					// read of a missing, deleted, or followers-only post;
					// `Denied` is the only sane `to-output` mapping.
					Some(_) | None => Outcome::Denied,
				},
			})
		}
		Command::ReadPersonalTimeline { sid, n } => {
			let mut world = World::new(conn);
			let Some((user, _)) = valid_session(&mut world, sid) else {
				return Ok(Outcome::Expired);
			};
			let timeline: Vec<i32> = world
				.newest_first()
				.into_iter()
				.filter(|pid| {
					can_read_post(&mut world, sid, *pid)
						&& follows_post_author(&mut world, &user, *pid)
				})
				.take(n)
				.collect();
			Ok(Outcome::ReturnedTimeline(timeline))
		}
		Command::ReadGlobalTimeline { sid, n } => {
			let mut world = World::new(conn);
			let timeline: Vec<i32> = match sid {
				Some(sid) => {
					if valid_session(&mut world, sid).is_none() {
						return Ok(Outcome::Expired);
					}
					world
						.newest_first()
						.into_iter()
						.filter(|pid| can_read_post(&mut world, sid, *pid))
						.take(n)
						.collect()
				}
				None => world
					.newest_first()
					.into_iter()
					.filter(|pid| is_post_public(&mut world, *pid))
					.take(n)
					.collect(),
			};
			Ok(Outcome::ReturnedTimeline(timeline))
		}
		Command::Follow { sid, followee } => {
			let user = {
				let mut world = World::new(conn);
				match valid_session(&mut world, sid) {
					None => return Ok(Outcome::Expired),
					Some((user, _)) => user,
				}
			};
			match diesel::sql_query(
				"INSERT OR IGNORE INTO follows (follower, followee) VALUES (?, ?)",
			)
			.bind::<Text, _>(&user)
			.bind::<Text, _>(&followee)
			.execute(conn)
			{
				Ok(_) => Ok(Outcome::Success),
				// The schema's foreign keys require both endpoints registered,
				// while the spec's `follow-user` has no existence premise:
				// an unregistered followee is `Denied` (documented deviation).
				Err(DieselError::DatabaseError(DatabaseErrorKind::ForeignKeyViolation, _)) => {
					Ok(Outcome::Denied)
				}
				Err(e) => Err(e.into()),
			}
		}
		Command::Unfollow { sid, followee } => {
			let user = {
				let mut world = World::new(conn);
				match valid_session(&mut world, sid) {
					None => return Ok(Outcome::Expired),
					Some((user, _)) => user,
				}
			};
			diesel::delete(
				follows::table
					.filter(follows::follower.eq(&user))
					.filter(follows::followee.eq(&followee)),
			)
			.execute(conn)?;
			Ok(Outcome::Success)
		}
		Command::Like { sid, pid } => {
			let user = {
				let mut world = World::new(conn);
				match valid_session(&mut world, sid) {
					None => return Ok(Outcome::Expired),
					Some((user, _)) => {
						if !can_read_post(&mut world, sid, pid) {
							return Ok(Outcome::Denied);
						}
						user
					}
				}
			};
			diesel::sql_query("INSERT OR IGNORE INTO likes (post_id, username) VALUES (?, ?)")
				.bind::<Integer, _>(pid)
				.bind::<Text, _>(&user)
				.execute(conn)?;
			Ok(Outcome::Success)
		}
		Command::Unlike { sid, pid } => {
			let user = {
				let mut world = World::new(conn);
				match valid_session(&mut world, sid) {
					None => return Ok(Outcome::Expired),
					Some((user, _)) => {
						if !can_read_post(&mut world, sid, pid) {
							return Ok(Outcome::Denied);
						}
						user
					}
				}
			};
			diesel::delete(
				likes::table
					.filter(likes::post_id.eq(pid))
					.filter(likes::username.eq(&user)),
			)
			.execute(conn)?;
			Ok(Outcome::Success)
		}
	}
}
#[cfg(test)]
mod tests {
	use diesel::prelude::*;
	use diesel::sqlite::SqliteConnection;

	use super::{Command, Outcome, step};
	use crate::db::connect;
	use crate::schema::accounts;
	use crate::testutil::TempDb;
	use crate::world::{Post, PostStatus, SessionStatus, Visibility, World};

	fn setup(tag: &str) -> (TempDb, SqliteConnection) {
		let db = TempDb::new(tag);
		let conn = connect(&db.path).unwrap();
		(db, conn)
	}

	fn register(conn: &mut SqliteConnection, username: &str, password: &str) -> Outcome {
		step(
			conn,
			Command::Register {
				username: username.to_string(),
				password: password.to_string(),
			},
		)
		.unwrap()
	}

	fn login(conn: &mut SqliteConnection, username: &str, password: &str) -> i32 {
		match step(
			conn,
			Command::Authenticate {
				username: username.to_string(),
				password: password.to_string(),
			},
		)
		.unwrap()
		{
			Outcome::IssuedSession(sid) => sid,
			other => panic!("expected a session, got {other:?}"),
		}
	}

	fn publish(conn: &mut SqliteConnection, sid: i32, text: &str, parent: Option<i32>) -> Outcome {
		step(
			conn,
			Command::Publish {
				sid,
				text: text.to_string(),
				parent,
			},
		)
		.unwrap()
	}

	fn publish_id(conn: &mut SqliteConnection, sid: i32, text: &str, parent: Option<i32>) -> i32 {
		match publish(conn, sid, text, parent) {
			Outcome::CreatedPost(pid) => pid,
			other => panic!("expected a post, got {other:?}"),
		}
	}

	/// `register` always stores `everyone` (`create-account`), so a test that
	/// needs a followers-only account flips the stored default directly — a
	/// fixture of the pre-state, not a Step.
	fn make_followers_only(conn: &mut SqliteConnection, username: &str) {
		diesel::update(accounts::table.filter(accounts::username.eq(username)))
			.set(accounts::default_visibility.eq(Visibility::FollowersOnly as i32))
			.execute(conn)
			.unwrap();
	}

	fn follow(conn: &mut SqliteConnection, sid: i32, followee: &str) {
		assert_eq!(
			step(
				conn,
				Command::Follow {
					sid,
					followee: followee.to_string(),
				}
			)
			.unwrap(),
			Outcome::Success
		);
	}

	/// The stored accounts, ascending by username: the `account-at` answers
	/// of every registered name at once.
	fn account_rows(conn: &mut SqliteConnection) -> Vec<(String, String, i32)> {
		accounts::table
			.select((
				accounts::username,
				accounts::password,
				accounts::default_visibility,
			))
			.order(accounts::username.asc())
			.load::<(String, String, i32)>(conn)
			.expect("the accounts table satisfies its schema constraints")
	}

	// -- register -------------------------------------------------------------

	/// A fresh name registers with `account passwd everyone` and the outcome
	/// is `success`.
	/// Proof: `t-register-fresh` in ImplProofs.agda.
	#[test]
	fn register_fresh_name_succeeds() {
		let (db, mut conn) = setup("register-fresh");
		assert_eq!(register(&mut conn, "alice", "secret"), Outcome::Success);
		let mut world = World::new(&mut conn);
		assert_eq!(
			world
				.account_at("alice")
				.map(|a| (a.password, a.default_visibility)),
			Some(("secret".to_string(), Visibility::Everyone))
		);
		assert_eq!(world.account_at("bob"), None);

		drop(db);
	}

	/// A duplicate name answers `signup-failed` and leaves the stored account
	/// untouched.
	/// Proof: `t-register-duplicate` in ImplProofs.agda.
	#[test]
	fn register_duplicate_fails() {
		let (db, mut conn) = setup("register-dup");
		register(&mut conn, "alice", "secret");
		assert_eq!(register(&mut conn, "alice", "other"), Outcome::SignupFailed);
		let mut world = World::new(&mut conn);
		assert_eq!(
			world.account_at("alice").map(|a| a.password),
			Some("secret".to_string())
		);

		drop(db);
	}

	/// `create-account`'s frame clause, pointwise: a fresh signup stores
	/// `account passwd everyone` under its own name and leaves every other
	/// answer — the other accounts, every session, every post, every follow,
	/// the timeline — unchanged.
	/// Proof: `t-create-account-frame` in ImplProofs.agda.
	#[test]
	fn register_leaves_other_accounts_and_state_unchanged() {
		let (db, mut conn) = setup("register-frame");
		register(&mut conn, "alice", "secret");
		register(&mut conn, "bob", "secret");
		let alice = login(&mut conn, "alice", "secret");
		let bob = login(&mut conn, "bob", "secret");
		let pid = publish_id(&mut conn, alice, "hello", None);
		follow(&mut conn, bob, "alice");
		let before_accounts = account_rows(&mut conn);
		let before_post = {
			let mut world = World::new(&mut conn);
			world.post_at(pid)
		};
		let before_timeline = {
			let mut world = World::new(&mut conn);
			world.newest_first()
		};

		assert_eq!(register(&mut conn, "carol", "pw"), Outcome::Success);

		// The accounts table gained exactly carol's row: every other name's
		// answer is unchanged (the `∀ u1` clause of `create-account`).
		let mut expected = before_accounts;
		expected.push((
			"carol".to_string(),
			"pw".to_string(),
			Visibility::Everyone as i32,
		));
		expected.sort();
		assert_eq!(account_rows(&mut conn), expected);

		let mut world = World::new(&mut conn);
		assert_eq!(
			world
				.account_at("carol")
				.map(|a| (a.password, a.default_visibility)),
			Some(("pw".to_string(), Visibility::Everyone))
		);
		// Sessions, posts, follows and the timeline are untouched (the
		// `∀ {sid pid u1 u2}` clause).
		assert_eq!(
			world.session_at(alice),
			SessionStatus::Active("alice".to_string())
		);
		assert_eq!(
			world.session_at(bob),
			SessionStatus::Active("bob".to_string())
		);
		assert_eq!(world.post_at(pid), before_post);
		assert_eq!(world.newest_first(), before_timeline);
		assert!(world.follows("bob", "alice"));
		assert!(!world.follows("carol", "alice"));
		assert!(!world.follows("alice", "carol"));

		drop(db);
	}

	// -- login / logout -------------------------------------------------------

	/// A successful login issues a fresh session: the id was `unused` before,
	/// is `active user` after, and the used-session-ids list grew by exactly
	/// one.
	/// Proof: `t-login-success` in ImplProofs.agda.
	#[test]
	fn login_success_issues_session() {
		let (db, mut conn) = setup("login-ok");
		register(&mut conn, "alice", "secret");
		let before = {
			let mut world = World::new(&mut conn);
			world.used_session_ids()
		};
		let sid = login(&mut conn, "alice", "secret");
		assert!(!before.contains(&sid), "the id must have been unused");
		let mut world = World::new(&mut conn);
		assert_eq!(
			world.session_at(sid),
			SessionStatus::Active("alice".to_string())
		);
		let used = world.used_session_ids();
		assert_eq!(used.len(), before.len() + 1);
		assert_eq!(used, vec![sid]);

		drop(db);
	}

	/// Logging in as an unknown user (`failed-login-1`) or with the wrong
	/// password (`failed-login-2`) answers `login-failed` and inserts no
	/// session row: the world is unchanged.
	/// Proof: `t-login-failed` in ImplProofs.agda.
	#[test]
	fn login_failures_insert_no_session() {
		let (db, mut conn) = setup("login-fail");
		register(&mut conn, "alice", "secret");
		for (username, password) in [("bob", "x"), ("alice", "wrong")] {
			assert_eq!(
				step(
					&mut conn,
					Command::Authenticate {
						username: username.to_string(),
						password: password.to_string(),
					}
				)
				.unwrap(),
				Outcome::LoginFailed
			);
		}
		let mut world = World::new(&mut conn);
		assert!(world.used_session_ids().is_empty());

		drop(db);
	}

	/// `logout` on an active session revokes it and keeps the id used; an
	/// `unused` or `revoked` id answers `expired` (`failed-access`).
	/// Proof: `t-logout` in ImplProofs.agda.
	#[test]
	fn logout_revokes_and_keeps_the_id_used() {
		let (db, mut conn) = setup("logout");
		register(&mut conn, "alice", "secret");
		let sid = login(&mut conn, "alice", "secret");
		assert_eq!(
			step(&mut conn, Command::RevokeToken { sid }).unwrap(),
			Outcome::Success
		);
		let mut world = World::new(&mut conn);
		assert_eq!(world.session_at(sid), SessionStatus::Revoked);
		assert_eq!(world.used_session_ids(), vec![sid]);

		assert_eq!(
			step(&mut conn, Command::RevokeToken { sid }).unwrap(),
			Outcome::Expired
		);
		assert_eq!(
			step(&mut conn, Command::RevokeToken { sid: sid + 100 }).unwrap(),
			Outcome::Expired
		);
		drop(db);
	}

	// -- publish --------------------------------------------------------------

	/// A top-level post stores `new-post`: the account's default visibility,
	/// live, no parent, no likes, no replies; its id heads `newest-first` and
	/// the outcome is `created-post pid`.
	/// Proof: `t-publish-post` in ImplProofs.agda.
	#[test]
	fn publish_creates_post_at_the_head_of_the_timeline() {
		let (db, mut conn) = setup("publish-post");
		register(&mut conn, "alice", "secret");
		let sid = login(&mut conn, "alice", "secret");
		let pid = publish_id(&mut conn, sid, "hello", None);
		let mut world = World::new(&mut conn);
		assert_eq!(
			world.post_at(pid),
			Some(Post {
				author: "alice".to_string(),
				text: "hello".to_string(),
				visibility: Visibility::Everyone,
				status: PostStatus::Live,
				likes: vec![],
				replies: vec![],
				parent: None,
			})
		);
		assert_eq!(world.newest_first(), vec![pid]);

		drop(db);
	}

	/// A reply stores `new-reply`: the parent's `replies` gains the child
	/// (newest first), the child's `parent` points at the parent, and the
	/// visibility rule holds — an `everyone` parent gives the account's
	/// default visibility, a `followers-only` parent gives
	/// `followers-only`.
	/// Proof: `t-publish-reply` in ImplProofs.agda.
	#[test]
	fn publish_reply_extends_its_parent() {
		let (db, mut conn) = setup("publish-reply");
		register(&mut conn, "alice", "secret");
		register(&mut conn, "bob", "secret");
		register(&mut conn, "carol", "secret");
		make_followers_only(&mut conn, "carol");
		let alice = login(&mut conn, "alice", "secret");
		let bob = login(&mut conn, "bob", "secret");
		let carol = login(&mut conn, "carol", "secret");
		let public = publish_id(&mut conn, bob, "public", None);
		let private = publish_id(&mut conn, carol, "private", None);
		// alice follows carol so she can read her private post.
		follow(&mut conn, alice, "carol");
		// everyone parent + everyone default -> everyone.
		let reply_public = publish_id(&mut conn, alice, "answer", Some(public));
		// everyone parent + followers-only default -> followers-only.
		let reply_from_carol = publish_id(&mut conn, carol, "answer", Some(public));
		// followers-only parent -> followers-only, whatever the default.
		follow(&mut conn, bob, "carol");
		let reply_private = publish_id(&mut conn, bob, "secret answer", Some(private));
		let mut world = World::new(&mut conn);
		assert_eq!(
			world.post_at(public).unwrap().replies,
			vec![reply_from_carol, reply_public]
		);
		assert_eq!(world.post_at(private).unwrap().replies, vec![reply_private]);
		assert_eq!(
			world.post_at(reply_public).unwrap().visibility,
			Visibility::Everyone
		);
		assert_eq!(world.post_at(reply_public).unwrap().parent, Some(public));
		assert_eq!(
			world.post_at(reply_from_carol).unwrap().visibility,
			Visibility::FollowersOnly
		);
		assert_eq!(
			world.post_at(reply_private).unwrap().visibility,
			Visibility::FollowersOnly
		);
		assert_eq!(world.post_at(reply_private).unwrap().parent, Some(private));
		assert_eq!(
			world.newest_first().first(),
			Some(&reply_private),
			"the newest post heads the timeline"
		);

		drop(db);
	}

	/// Three replies to the same parent, published one after another,
	/// accumulate in the parent's `replies` newest first: every
	/// `successful-reply` prepends the fresh id, so the list is the reverse
	/// of the order they were issued — and a logged-in read of the parent
	/// carries the same list.
	/// Proof: `t-publish-reply` applied three times, `wf-reply-updates-parent`,
	/// `wf-reply-parent-row-after` and `wf-reply-growth` in ImplProofs.agda.
	#[test]
	fn publish_replies_accumulate_newest_first() {
		let (db, mut conn) = setup("publish-replies");
		register(&mut conn, "alice", "secret");
		register(&mut conn, "bob", "secret");
		let alice = login(&mut conn, "alice", "secret");
		let bob = login(&mut conn, "bob", "secret");
		let parent = publish_id(&mut conn, alice, "parent", None);
		let r1 = publish_id(&mut conn, alice, "first", Some(parent));
		let r2 = publish_id(&mut conn, bob, "second", Some(parent));
		let r3 = publish_id(&mut conn, alice, "third", Some(parent));
		let mut world = World::new(&mut conn);
		assert_eq!(world.post_at(parent).unwrap().replies, vec![r3, r2, r1]);
		// Each child is stored, live, and points at the parent.
		for rid in [r1, r2, r3] {
			let child = world.post_at(rid).expect("the reply is stored");
			assert_eq!(child.parent, Some(parent));
			assert_eq!(child.status, PostStatus::Live);
		}
		// The read answers the same newest-first list.
		assert_eq!(
			step(
				&mut conn,
				Command::ReadPost {
					sid: Some(bob),
					pid: parent
				}
			)
			.unwrap(),
			Outcome::ReturnedPost {
				author: "alice".to_string(),
				text: "parent".to_string(),
				likes: 0,
				replies: vec![r3, r2, r1],
			}
		);

		drop(db);
	}

	/// Replying to a post the session cannot read (`failed-reply`), to a
	/// missing post, or with an invalid session (`failed-access`) answers
	/// `denied` / `expired` and leaves the world untouched.
	/// Proof: `t-publish-reply-denied` and `t-publish-expired` in
	/// ImplProofs.agda; the untouched status is `wf-publish-denied-inert`
	/// and `wf-publish-expired-inert`.
	#[test]
	fn publish_denied_or_expired_changes_nothing() {
		let (db, mut conn) = setup("publish-denied");
		register(&mut conn, "alice", "secret");
		register(&mut conn, "carol", "secret");
		make_followers_only(&mut conn, "carol");
		let alice = login(&mut conn, "alice", "secret");
		let carol = login(&mut conn, "carol", "secret");
		let private = publish_id(&mut conn, carol, "private", None);
		// carol's private post is unreadable for alice: `failed-reply`.
		assert_eq!(
			publish(&mut conn, alice, "ghost", Some(private)),
			Outcome::Denied
		);
		// A missing parent is unreadable too.
		assert_eq!(
			publish(&mut conn, alice, "ghost", Some(999)),
			Outcome::Denied
		);
		// An invalid session is `failed-access`.
		assert_eq!(publish(&mut conn, alice + 500, "x", None), Outcome::Expired);
		let mut world = World::new(&mut conn);
		assert_eq!(world.used_post_ids(), vec![private]);
		assert_eq!(world.newest_first(), vec![private]);
		// The denied reply and the expired publish leave the post's status
		// untouched: it is still `live`.
		assert_eq!(
			world.post_at(private).map(|p| p.status),
			Some(PostStatus::Live)
		);

		drop(db);
	}

	// -- delete ---------------------------------------------------------------

	/// `delete-post` by the author flips the status to `deleted` but keeps
	/// the row (a tombstone) and the timeline entry; a missing post or a
	/// non-author answers `denied`, an invalid session `expired`.
	/// Proof: `t-delete` in ImplProofs.agda.
	#[test]
	fn delete_leaves_a_tombstone() {
		let (db, mut conn) = setup("delete");
		register(&mut conn, "alice", "secret");
		register(&mut conn, "bob", "secret");
		let alice = login(&mut conn, "alice", "secret");
		let bob = login(&mut conn, "bob", "secret");
		let mine = publish_id(&mut conn, alice, "mine", None);
		let his = publish_id(&mut conn, bob, "his", None);
		assert_eq!(
			step(
				&mut conn,
				Command::Delete {
					sid: alice,
					pid: his
				}
			)
			.unwrap(),
			Outcome::Denied
		);
		assert_eq!(
			step(
				&mut conn,
				Command::Delete {
					sid: alice,
					pid: 999
				}
			)
			.unwrap(),
			Outcome::Denied
		);
		assert_eq!(
			step(
				&mut conn,
				Command::Delete {
					sid: alice,
					pid: mine
				}
			)
			.unwrap(),
			Outcome::Success
		);
		let mut world = World::new(&mut conn);
		let post = world.post_at(mine).expect("the tombstone is still stored");
		assert_eq!(post.status, PostStatus::Deleted);
		assert_eq!(post.text, "mine");
		assert!(world.newest_first().contains(&mine));
		assert!(world.used_post_ids().contains(&mine));

		assert_eq!(
			step(
				&mut conn,
				Command::Delete {
					sid: alice + 500,
					pid: mine
				}
			)
			.unwrap(),
			Outcome::Expired
		);
		drop(db);
	}

	/// Deleting a post twice: the second delete finds the tombstone still
	/// stored and still authored by the session's user, so it succeeds again
	/// and the status stays `deleted` — the deleted set neither grows nor
	/// shrinks.
	/// Proof: `t-delete` applied twice, `wf-delete-twice`,
	/// `wf-delete-twice-status`, and `wf-delete-row-idem` in
	/// ImplProofs.agda.
	#[test]
	fn delete_twice_stays_a_tombstone() {
		let (db, mut conn) = setup("delete-twice");
		register(&mut conn, "alice", "secret");
		let alice = login(&mut conn, "alice", "secret");
		let mine = publish_id(&mut conn, alice, "mine", None);
		for _ in 0..2 {
			assert_eq!(
				step(
					&mut conn,
					Command::Delete {
						sid: alice,
						pid: mine
					}
				)
				.unwrap(),
				Outcome::Success
			);
		}
		let mut world = World::new(&mut conn);
		let post = world.post_at(mine).expect("the tombstone is still stored");
		assert_eq!(post.status, PostStatus::Deleted);
		assert_eq!(post.text, "mine");
		assert!(world.newest_first().contains(&mine));
		assert!(world.used_post_ids().contains(&mine));

		drop(db);
	}

	/// `delete-post` keeps the reply list: the author's delete flips the
	/// status to `deleted` and leaves the row's `replies` exactly as it was —
	/// the children stay stored and live, still pointing at the tombstone —
	/// and the read of the tombstone is denied (`read-post-*` needs a live
	/// post), so no list is carried out.
	/// Proof: `t-delete` and `wf-delete-replies-kept` in ImplProofs.agda, over
	/// the `Post.replies post ≡ Post.replies post'` clause of `delete-post`.
	#[test]
	fn delete_keeps_the_replies_list() {
		let (db, mut conn) = setup("delete-replies");
		register(&mut conn, "alice", "secret");
		register(&mut conn, "bob", "secret");
		let alice = login(&mut conn, "alice", "secret");
		let bob = login(&mut conn, "bob", "secret");
		let parent = publish_id(&mut conn, alice, "parent", None);
		let r1 = publish_id(&mut conn, bob, "first", Some(parent));
		let r2 = publish_id(&mut conn, alice, "second", Some(parent));
		let before = {
			let mut world = World::new(&mut conn);
			world.post_at(parent).unwrap().replies
		};
		assert_eq!(
			step(
				&mut conn,
				Command::Delete {
					sid: alice,
					pid: parent
				}
			)
			.unwrap(),
			Outcome::Success
		);
		let mut world = World::new(&mut conn);
		let tombstone = world
			.post_at(parent)
			.expect("the tombstone is still stored");
		assert_eq!(tombstone.status, PostStatus::Deleted);
		assert_eq!(tombstone.replies, before, "the delete keeps the reply list");
		// The children stay stored and live, with the tombstone as their parent.
		for rid in [r1, r2] {
			let child = world.post_at(rid).expect("the reply is still stored");
			assert_eq!(child.parent, Some(parent));
			assert_eq!(child.status, PostStatus::Live);
		}
		// The read of the tombstone is denied.
		assert_eq!(
			step(
				&mut conn,
				Command::ReadPost {
					sid: Some(bob),
					pid: parent
				}
			)
			.unwrap(),
			Outcome::Denied
		);

		drop(db);
	}

	// -- like / unlike --------------------------------------------------------

	/// `like-post` adds the session's user to the post's likes and is
	/// idempotent; `unlike-post` removes the user and succeeds even when the
	/// user had not liked; both need `can-read-post`, and an invalid session
	/// is `expired`.
	/// Proof: `t-like` and `t-unlike` in ImplProofs.agda.
	#[test]
	fn like_and_unlike_are_idempotent_and_need_read_access() {
		let (db, mut conn) = setup("like");
		register(&mut conn, "alice", "secret");
		register(&mut conn, "carol", "secret");
		make_followers_only(&mut conn, "carol");
		let alice = login(&mut conn, "alice", "secret");
		let carol = login(&mut conn, "carol", "secret");
		let public = publish_id(&mut conn, alice, "hello", None);
		let private = publish_id(&mut conn, carol, "secret", None);
		for cmd in [
			Command::Like {
				sid: alice,
				pid: public,
			},
			Command::Like {
				sid: alice,
				pid: public,
			},
			Command::Unlike {
				sid: alice,
				pid: public,
			},
			Command::Unlike {
				sid: alice,
				pid: public,
			},
		] {
			assert_eq!(step(&mut conn, cmd).unwrap(), Outcome::Success);
		}
		let mut world = World::new(&mut conn);
		assert!(world.likes(public).is_empty());

		// The private post is unreadable for alice: `failed-like-post` and
		// `failed-unlike-post`.
		assert_eq!(
			step(
				&mut conn,
				Command::Like {
					sid: alice,
					pid: private
				}
			)
			.unwrap(),
			Outcome::Denied
		);
		assert_eq!(
			step(
				&mut conn,
				Command::Unlike {
					sid: alice,
					pid: private
				}
			)
			.unwrap(),
			Outcome::Denied
		);
		// A missing post is unreadable as well.
		assert_eq!(
			step(
				&mut conn,
				Command::Like {
					sid: alice,
					pid: 999
				}
			)
			.unwrap(),
			Outcome::Denied
		);
		assert_eq!(
			step(
				&mut conn,
				Command::Like {
					sid: alice + 500,
					pid: public
				}
			)
			.unwrap(),
			Outcome::Expired
		);
		drop(db);
	}

	/// A deleted post is unreadable (`t-can-read?` decides `deleted` first),
	/// so liking, unliking, and replying to it all answer `denied` — even for
	/// the author — and leave the world untouched.
	/// Proof: `wfl-can-read?-deleted-false` feeding `t-like-failed`,
	/// `t-unlike-failed`, and `t-publish-reply-denied` in ImplProofs.agda.
	#[test]
	fn deleted_post_denies_like_and_reply() {
		let (db, mut conn) = setup("deleted-denies");
		register(&mut conn, "alice", "secret");
		register(&mut conn, "bob", "secret");
		let alice = login(&mut conn, "alice", "secret");
		let bob = login(&mut conn, "bob", "secret");
		let mine = publish_id(&mut conn, alice, "mine", None);
		assert_eq!(
			step(
				&mut conn,
				Command::Delete {
					sid: alice,
					pid: mine
				}
			)
			.unwrap(),
			Outcome::Success
		);
		// The author cannot like, unlike, or reply to their own tombstone.
		for cmd in [
			Command::Like {
				sid: alice,
				pid: mine,
			},
			Command::Unlike {
				sid: alice,
				pid: mine,
			},
			Command::Publish {
				sid: alice,
				text: "ghost".to_string(),
				parent: Some(mine),
			},
		] {
			assert_eq!(step(&mut conn, cmd).unwrap(), Outcome::Denied);
		}
		// Nor can anyone else.
		assert_eq!(
			step(
				&mut conn,
				Command::Like {
					sid: bob,
					pid: mine
				}
			)
			.unwrap(),
			Outcome::Denied
		);
		let mut world = World::new(&mut conn);
		let post = world.post_at(mine).expect("the tombstone is still stored");
		assert_eq!(post.status, PostStatus::Deleted);
		assert!(world.likes(mine).is_empty());
		assert_eq!(world.used_post_ids(), vec![mine]);

		drop(db);
	}

	// -- follow / unfollow ----------------------------------------------------

	/// `follow-user` / `unfollow-user` update the relation exactly as
	/// `add-follower` / `remove-follower` do, idempotently; an unregistered
	/// followee violates the schema's foreign keys and answers `denied`
	/// (documented deviation); an invalid session is `expired`.
	/// Proof: `t-follow` and `t-unfollow` in ImplProofs.agda.
	#[test]
	fn follow_and_unfollow_update_the_relation() {
		let (db, mut conn) = setup("follow");
		register(&mut conn, "alice", "secret");
		register(&mut conn, "bob", "secret");
		let alice = login(&mut conn, "alice", "secret");
		follow(&mut conn, alice, "bob");
		// A repeated follow collapses: the relation is a set.
		follow(&mut conn, alice, "bob");
		let mut world = World::new(&mut conn);
		assert!(world.follows("alice", "bob"));

		// Unfollowing a name that was never followed still succeeds.
		assert_eq!(
			step(
				&mut conn,
				Command::Unfollow {
					sid: alice,
					followee: "carol".to_string(),
				}
			)
			.unwrap(),
			Outcome::Success
		);
		assert_eq!(
			step(
				&mut conn,
				Command::Unfollow {
					sid: alice,
					followee: "bob".to_string(),
				}
			)
			.unwrap(),
			Outcome::Success
		);
		let mut world = World::new(&mut conn);
		assert!(!world.follows("alice", "bob"));

		assert_eq!(
			step(
				&mut conn,
				Command::Follow {
					sid: alice,
					followee: "nobody".to_string(),
				}
			)
			.unwrap(),
			Outcome::Denied
		);
		assert_eq!(
			step(
				&mut conn,
				Command::Follow {
					sid: alice + 500,
					followee: "bob".to_string(),
				}
			)
			.unwrap(),
			Outcome::Expired
		);
		drop(db);
	}

	// -- timelines ------------------------------------------------------------

	/// The personal timeline is `take n` of the `follows-post-author` filter
	/// over the `can-read-post` filter of `newest-first`; the logged-in global
	/// timeline keeps the readable posts, the anonymous one the public live
	/// posts only; an invalid session is `expired`.
	/// Proof: `t-timelines` in ImplProofs.agda.
	#[test]
	fn timelines_compose_the_spec_filters() {
		let (db, mut conn) = setup("timelines");
		register(&mut conn, "alice", "secret");
		register(&mut conn, "bob", "secret");
		register(&mut conn, "carol", "secret");
		make_followers_only(&mut conn, "carol");
		let alice = login(&mut conn, "alice", "secret");
		let bob = login(&mut conn, "bob", "secret");
		let carol = login(&mut conn, "carol", "secret");
		let a1 = publish_id(&mut conn, alice, "a1", None);
		let b1 = publish_id(&mut conn, bob, "b1", None);
		let c1 = publish_id(&mut conn, carol, "c1", None);
		// Anonymous global: public live posts only, newest first.
		assert_eq!(
			step(&mut conn, Command::ReadGlobalTimeline { sid: None, n: 10 }).unwrap(),
			Outcome::ReturnedTimeline(vec![b1, a1])
		);
		// `n = 0` and `n > length` edge cases.
		assert_eq!(
			step(&mut conn, Command::ReadGlobalTimeline { sid: None, n: 0 }).unwrap(),
			Outcome::ReturnedTimeline(vec![])
		);
		assert_eq!(
			step(&mut conn, Command::ReadGlobalTimeline { sid: None, n: 99 }).unwrap(),
			Outcome::ReturnedTimeline(vec![b1, a1])
		);
		// Logged-in global, before following: carol's post is invisible.
		assert_eq!(
			step(
				&mut conn,
				Command::ReadGlobalTimeline {
					sid: Some(alice),
					n: 10
				}
			)
			.unwrap(),
			Outcome::ReturnedTimeline(vec![b1, a1])
		);
		// Personal, before following: empty.
		assert_eq!(
			step(
				&mut conn,
				Command::ReadPersonalTimeline { sid: alice, n: 10 }
			)
			.unwrap(),
			Outcome::ReturnedTimeline(vec![])
		);
		follow(&mut conn, alice, "carol");
		// Now carol's post is readable and on the personal timeline.
		assert_eq!(
			step(
				&mut conn,
				Command::ReadGlobalTimeline {
					sid: Some(alice),
					n: 10
				}
			)
			.unwrap(),
			Outcome::ReturnedTimeline(vec![c1, b1, a1])
		);
		assert_eq!(
			step(
				&mut conn,
				Command::ReadPersonalTimeline { sid: alice, n: 10 }
			)
			.unwrap(),
			Outcome::ReturnedTimeline(vec![c1])
		);
		assert_eq!(
			step(
				&mut conn,
				Command::ReadPersonalTimeline { sid: alice, n: 1 }
			)
			.unwrap(),
			Outcome::ReturnedTimeline(vec![c1])
		);
		// bob's posts join alice's personal timeline once she follows him.
		follow(&mut conn, alice, "bob");
		assert_eq!(
			step(
				&mut conn,
				Command::ReadPersonalTimeline { sid: alice, n: 10 }
			)
			.unwrap(),
			Outcome::ReturnedTimeline(vec![c1, b1])
		);
		assert_eq!(
			step(
				&mut conn,
				Command::ReadPersonalTimeline {
					sid: alice + 500,
					n: 10
				}
			)
			.unwrap(),
			Outcome::Expired
		);
		assert_eq!(
			step(
				&mut conn,
				Command::ReadGlobalTimeline {
					sid: Some(alice + 500),
					n: 10
				}
			)
			.unwrap(),
			Outcome::Expired
		);
		drop(db);
	}

	/// The Rust shape of Agda's `Sublist`: `needle` is a subsequence of
	/// `hay`.
	fn is_sublist(needle: &[i32], hay: &[i32]) -> bool {
		let mut rest = hay;
		for &n in needle {
			match rest.iter().position(|&h| h == n) {
				Some(i) => rest = &rest[i + 1..],
				None => return false,
			}
		}
		true
	}

	fn is_prefix(short: &[i32], long: &[i32]) -> bool {
		long.starts_with(short)
	}

	fn timeline_of(result: Outcome) -> Vec<i32> {
		match result {
			Outcome::ReturnedTimeline(ids) => ids,
			other => panic!("expected a timeline, got {other:?}"),
		}
	}

	/// Timeline reads return posts in the stored newest-first order: the
	/// global read keeps the readable posts (public live ones anonymously),
	/// the personal read only followed authors, and both lists descend in
	/// publication time — each a subsequence of the stored list.
	/// Proof: `t-timelines`, `t-timeline-personal-sub-tls` in ImplProofs.agda.
	#[test]
	fn timeline_reads_preserve_newest_first_order() {
		let (db, mut conn) = setup("tl-order");
		register(&mut conn, "alice", "secret");
		register(&mut conn, "bob", "secret");
		let alice = login(&mut conn, "alice", "secret");
		let bob = login(&mut conn, "bob", "secret");
		let a1 = publish_id(&mut conn, alice, "a1", None);
		let b1 = publish_id(&mut conn, bob, "b1", None);
		let a2 = publish_id(&mut conn, alice, "a2", None);
		// The full read is the publication history reversed.
		let anon = timeline_of(
			step(&mut conn, Command::ReadGlobalTimeline { sid: None, n: 100 }).unwrap(),
		);
		assert_eq!(anon, vec![a2, b1, a1]);
		// The personal read keeps bob's posts, in the same order.
		follow(&mut conn, alice, "bob");
		let personal = timeline_of(
			step(
				&mut conn,
				Command::ReadPersonalTimeline { sid: alice, n: 100 },
			)
			.unwrap(),
		);
		assert_eq!(personal, vec![b1]);
		assert!(is_sublist(&personal, &anon));
		drop(db);
	}

	/// Personal reads at increasing `n` are prefixes of each other and never
	/// longer than `n`: `take n` is monotone and length-bounded.
	/// Proof: `t-take-mono`, `t-take-length` in ImplProofs.agda.
	#[test]
	fn timeline_take_length_and_monotone() {
		let (db, mut conn) = setup("tl-mono");
		register(&mut conn, "alice", "secret");
		register(&mut conn, "bob", "secret");
		let alice = login(&mut conn, "alice", "secret");
		let bob = login(&mut conn, "bob", "secret");
		follow(&mut conn, alice, "bob");
		let b1 = publish_id(&mut conn, bob, "b1", None);
		let b2 = publish_id(&mut conn, bob, "b2", None);
		let b3 = publish_id(&mut conn, bob, "b3", None);
		let mut prev: Vec<i32> = vec![];
		for n in 0..=4 {
			let ids = timeline_of(
				step(&mut conn, Command::ReadPersonalTimeline { sid: alice, n }).unwrap(),
			);
			assert!(ids.len() <= n);
			assert!(is_prefix(&prev, &ids));
			prev = ids;
		}
		assert_eq!(prev, vec![b3, b2, b1]);
		drop(db);
	}

	/// The personal read and the anonymous global read are subsequences of
	/// the logged-in global read at full `n`.
	/// Proof: `t-timelines-personal⊑global-in`, `t-timelines-anon⊑global-in`
	/// in ImplProofs.agda.
	#[test]
	fn timeline_personal_is_sublist_of_global() {
		let (db, mut conn) = setup("tl-sublist");
		register(&mut conn, "alice", "secret");
		register(&mut conn, "bob", "secret");
		register(&mut conn, "carol", "secret");
		make_followers_only(&mut conn, "carol");
		let alice = login(&mut conn, "alice", "secret");
		let bob = login(&mut conn, "bob", "secret");
		let carol = login(&mut conn, "carol", "secret");
		let a1 = publish_id(&mut conn, alice, "a1", None);
		let b1 = publish_id(&mut conn, bob, "b1", None);
		let c1 = publish_id(&mut conn, carol, "c1", None);
		follow(&mut conn, alice, "carol");
		let anon = timeline_of(
			step(&mut conn, Command::ReadGlobalTimeline { sid: None, n: 100 }).unwrap(),
		);
		let global = timeline_of(
			step(
				&mut conn,
				Command::ReadGlobalTimeline {
					sid: Some(alice),
					n: 100,
				},
			)
			.unwrap(),
		);
		let personal = timeline_of(
			step(
				&mut conn,
				Command::ReadPersonalTimeline { sid: alice, n: 100 },
			)
			.unwrap(),
		);
		assert_eq!(anon, vec![b1, a1]);
		assert_eq!(global, vec![c1, b1, a1]);
		assert_eq!(personal, vec![c1]);
		assert!(is_sublist(&personal, &global));
		assert!(is_sublist(&anon, &global));
		drop(db);
	}

	/// Timeline reads never change stored state — accounts, posts, and
	/// session bookkeeping are inert — and repeated reads are stable,
	/// including reads with an expired session.
	/// Proof: `wf-global-anon-inert`, `wf-global-in-inert`,
	/// `wf-global-expired-inert`, `wf-personal-inert`,
	/// `wf-personal-expired-inert` and `t-access-inert` in ImplProofs.agda.
	#[test]
	fn timeline_reads_are_inert() {
		let (db, mut conn) = setup("tl-inert");
		register(&mut conn, "alice", "secret");
		register(&mut conn, "bob", "secret");
		register(&mut conn, "carol", "secret");
		make_followers_only(&mut conn, "carol");
		let alice = login(&mut conn, "alice", "secret");
		let bob = login(&mut conn, "bob", "secret");
		let carol = login(&mut conn, "carol", "secret");
		publish_id(&mut conn, alice, "a1", None);
		publish_id(&mut conn, bob, "b1", None);
		publish_id(&mut conn, carol, "c1", None);
		follow(&mut conn, alice, "carol");
		let accounts = account_rows(&mut conn);
		let mut world = World::new(&mut conn);
		let (newest, posts, sessions) = (
			world.newest_first(),
			world.used_post_ids(),
			world.used_session_ids(),
		);
		for cmd in [
			Command::ReadGlobalTimeline { sid: None, n: 0 },
			Command::ReadGlobalTimeline {
				sid: Some(alice),
				n: 3,
			},
			Command::ReadPersonalTimeline { sid: alice, n: 100 },
			Command::ReadPersonalTimeline {
				sid: alice + 500,
				n: 100,
			},
			Command::ReadGlobalTimeline {
				sid: Some(alice + 500),
				n: 10,
			},
		] {
			let _ = step(&mut conn, cmd).unwrap();
			assert_eq!(account_rows(&mut conn), accounts);
			let mut world = World::new(&mut conn);
			assert_eq!(world.newest_first(), newest);
			assert_eq!(world.used_post_ids(), posts);
			assert_eq!(world.used_session_ids(), sessions);
		}
		// Repeated reads are stable.
		assert_eq!(
			step(&mut conn, Command::ReadGlobalTimeline { sid: None, n: 10 }).unwrap(),
			step(&mut conn, Command::ReadGlobalTimeline { sid: None, n: 10 }).unwrap()
		);
		drop(db);
	}

	// -- read-post ------------------------------------------------------------

	/// `read-post-logged-in` returns the post's fields when `can-read-post`
	/// holds and `denied` otherwise — including the author's own
	/// followers-only post without self-follow (no author exemption);
	/// `read-post-anonymously` works for public live posts only, and the
	/// spec defines no constructor for an anonymous read of anything else
	/// (documented gap, `Denied`).
	/// Proof: `t-read-post` in ImplProofs.agda.
	#[test]
	fn read_post_follows_can_read_post() {
		let (db, mut conn) = setup("read-post");
		register(&mut conn, "alice", "secret");
		register(&mut conn, "carol", "secret");
		make_followers_only(&mut conn, "carol");
		let alice = login(&mut conn, "alice", "secret");
		let carol = login(&mut conn, "carol", "secret");
		let public = publish_id(&mut conn, alice, "public", None);
		let private = publish_id(&mut conn, carol, "secret", None);
		let returned = |author: &str, text: &str| Outcome::ReturnedPost {
			author: author.to_string(),
			text: text.to_string(),
			likes: 0,
			replies: vec![],
		};
		// Logged in: the public post is readable, with its fields.
		assert_eq!(
			step(
				&mut conn,
				Command::ReadPost {
					sid: Some(alice),
					pid: public
				}
			)
			.unwrap(),
			returned("alice", "public")
		);
		// The private post is denied to a non-follower ...
		assert_eq!(
			step(
				&mut conn,
				Command::ReadPost {
					sid: Some(alice),
					pid: private
				}
			)
			.unwrap(),
			Outcome::Denied
		);
		// ... and to the author herself without self-follow (no exemption).
		assert_eq!(
			step(
				&mut conn,
				Command::ReadPost {
					sid: Some(carol),
					pid: private
				}
			)
			.unwrap(),
			Outcome::Denied
		);
		// Anonymous reads work for the public post only.
		assert_eq!(
			step(
				&mut conn,
				Command::ReadPost {
					sid: None,
					pid: public
				}
			)
			.unwrap(),
			returned("alice", "public")
		);
		assert_eq!(
			step(
				&mut conn,
				Command::ReadPost {
					sid: None,
					pid: private
				}
			)
			.unwrap(),
			Outcome::Denied
		);
		// After alice follows carol, the private post is readable.
		follow(&mut conn, alice, "carol");
		assert_eq!(
			step(
				&mut conn,
				Command::ReadPost {
					sid: Some(alice),
					pid: private
				}
			)
			.unwrap(),
			returned("carol", "secret")
		);
		// A like is counted in the returned post.
		assert_eq!(
			step(
				&mut conn,
				Command::Like {
					sid: alice,
					pid: private
				}
			)
			.unwrap(),
			Outcome::Success
		);
		assert_eq!(
			step(
				&mut conn,
				Command::ReadPost {
					sid: Some(alice),
					pid: private
				}
			)
			.unwrap(),
			Outcome::ReturnedPost {
				author: "carol".to_string(),
				text: "secret".to_string(),
				likes: 1,
				replies: vec![],
			}
		);
		// A reply shows up in the returned post's reply list.
		let reply = publish_id(&mut conn, alice, "answer", Some(private));
		assert_eq!(
			step(
				&mut conn,
				Command::ReadPost {
					sid: Some(alice),
					pid: private
				}
			)
			.unwrap(),
			Outcome::ReturnedPost {
				author: "carol".to_string(),
				text: "secret".to_string(),
				likes: 1,
				replies: vec![reply],
			}
		);
		// Deleted: denied to everyone.
		assert_eq!(
			step(
				&mut conn,
				Command::Delete {
					sid: carol,
					pid: private
				}
			)
			.unwrap(),
			Outcome::Success
		);
		assert_eq!(
			step(
				&mut conn,
				Command::ReadPost {
					sid: Some(alice),
					pid: private
				}
			)
			.unwrap(),
			Outcome::Denied
		);
		assert_eq!(
			step(
				&mut conn,
				Command::ReadPost {
					sid: None,
					pid: private
				}
			)
			.unwrap(),
			Outcome::Denied
		);
		// Missing posts.
		assert_eq!(
			step(
				&mut conn,
				Command::ReadPost {
					sid: Some(alice),
					pid: 999
				}
			)
			.unwrap(),
			Outcome::Denied
		);
		assert_eq!(
			step(
				&mut conn,
				Command::ReadPost {
					sid: None,
					pid: 999
				}
			)
			.unwrap(),
			Outcome::Denied
		);
		// Invalid sessions.
		assert_eq!(
			step(
				&mut conn,
				Command::ReadPost {
					sid: Some(alice + 500),
					pid: public
				}
			)
			.unwrap(),
			Outcome::Expired
		);
		drop(db);
	}
}
