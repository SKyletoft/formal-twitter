//! Spec-level property tests.
//!
//! Random scenarios of [`Command`]s run against a real database, with the
//! expected [`Outcome`] of every step computed by an independent model of
//! the transitions in `spec/Twitter.agda`. This exercises the `∀` of the
//! spec's `data Step` constructors over randomly generated worlds:
//! successful and failed publishes, replies, deletes, reads under both
//! visibilities, timelines, likes, follows, logins, logouts, session
//! expiry and account registration collisions.

use std::collections::{HashMap, HashSet};
use std::path::PathBuf;
use std::sync::atomic::{AtomicU32, Ordering};
use std::time::Duration;

use quickcheck::{Arbitrary, Gen};
use quickcheck_macros::quickcheck;

use diesel::prelude::*;

use crate::db::{SESSION_ACTIVE, SESSION_REVOKED};
use crate::ids::{PostId, SessionId};
use crate::logic::{AppState, hash_password};
use crate::model::{Command, Outcome, extract_sid};
use crate::schema::{accounts, sessions};

const USERS: [&str; 4] = ["alice", "bob", "carol", "dave"];
const PASSES: [&str; 2] = ["p1", "p2"];

/// A session id that was never issued, for commands from users without a
/// token: the implementation must answer `expired` (failed-access).
const NO_TOKEN: SessionId = SessionId(0);

/// A post id that was never created, for replies to parents the model does
/// not have: the implementation must answer `denied` (failed-reply).
const GHOST_PID: PostId = PostId(u128::MAX);

fn sid_of(token: &Option<String>) -> SessionId {
	token
		.as_ref()
		.map(|t| SessionId(t.parse().unwrap()))
		.unwrap_or(NO_TOKEN)
}

/// One generated step of a scenario.
#[derive(Clone, Debug)]
enum Action {
	Register {
		user: String,
		pass: String,
	},
	/// A seeded account with followers-only default visibility, standing in
	/// for an existing database written by an earlier run.
	SeedFollowersOnly {
		user: String,
		pass: String,
	},
	Login {
		user: String,
		pass: String,
	},
	Logout {
		user: String,
	},
	Publish {
		user: String,
		text: String,
		parent: Option<u32>,
	},
	Delete {
		user: String,
		idx: u32,
	},
	Like {
		user: String,
		idx: u32,
	},
	Unlike {
		user: String,
		idx: u32,
	},
	Follow {
		user: String,
		target: String,
	},
	Unfollow {
		user: String,
		target: String,
	},
	Read {
		user: Option<String>,
		idx: u32,
	},
	PersonalTimeline {
		user: String,
		n: u64,
	},
	GlobalTimeline {
		user: Option<String>,
		n: u64,
	},
	TimePasses,
	/// Expire every session behind the server's back (as another process or
	/// the passage of time would), then drop the caches that could be stale.
	ExpireAll,
	/// Age the user's live session behind the server's back (as the passage
	/// of time would): the database deadline moves to the past and the
	/// cached entry — which may still claim the session live — is dropped,
	/// the way a cache eviction would. Other users' sessions are untouched.
	AgeSession {
		user: String,
	},
}

impl Arbitrary for Action {
	fn arbitrary(g: &mut Gen) -> Self {
		let user = USERS[usize::arbitrary(g) % USERS.len()].to_string();
		let target = USERS[usize::arbitrary(g) % USERS.len()].to_string();
		let pass = PASSES[usize::arbitrary(g) % PASSES.len()].to_string();
		let idx = u32::arbitrary(g) % 10;
		let n = u64::arbitrary(g) % 8;
		match u8::arbitrary(g) % 18 {
			0 => Action::Register { user, pass },
			1 => Action::SeedFollowersOnly { user, pass },
			2 => Action::Login {
				user,
				pass: if bool::arbitrary(g) {
					pass
				} else {
					"wrong".to_string()
				},
			},
			3 => Action::Logout { user },
			4 => Action::Publish {
				user,
				text: format!("t{}", usize::arbitrary(g) % 5),
				parent: None,
			},
			5 => Action::Publish {
				user,
				text: format!("t{}", usize::arbitrary(g) % 5),
				parent: Some(idx),
			},
			6 => Action::Delete { user, idx },
			7 => Action::Like { user, idx },
			8 => Action::Unlike { user, idx },
			9 => Action::Follow { user, target },
			10 => Action::Unfollow { user, target },
			11 => Action::Read {
				user: Some(user),
				idx,
			},
			12 => Action::Read { user: None, idx },
			13 => Action::PersonalTimeline { user, n },
			14 => Action::GlobalTimeline {
				user: if bool::arbitrary(g) { Some(user) } else { None },
				n,
			},
			16 => Action::AgeSession { user },
			_ => {
				if bool::arbitrary(g) {
					Action::TimePasses
				} else {
					Action::ExpireAll
				}
			}
		}
	}
}

// ----------------------------------------------------------------------
// the independent model
// ----------------------------------------------------------------------

struct UserModel {
	pass: String,
	/// The last issued token. Kept even after logout/expiry so that
	/// commands can still be *sent* with it and observed to expire.
	token: Option<String>,
	/// Whether the current token is valid right now.
	session_alive: bool,
	followers_only_default: bool,
}

struct ModelPost {
	author: String,
	text: String,
	followers_only: bool,
	deleted: bool,
	likes: HashSet<String>,
	/// Newest first, mirroring the spec's `pid ∷ preplies`.
	replies: Vec<usize>,
	/// `Post.parent`: the parent post's id, if this is a reply.
	parent: Option<PostId>,
	pid: Option<PostId>,
}

struct Model {
	users: HashMap<String, UserModel>,
	follows: HashSet<(String, String)>,
	posts: Vec<ModelPost>,
}

impl Model {
	fn new() -> Self {
		Model {
			users: HashMap::new(),
			follows: HashSet::new(),
			posts: Vec::new(),
		}
	}

	fn token_valid(&self, user: &str) -> bool {
		self.users
			.get(user)
			.map(|u| u.session_alive)
			.unwrap_or(false)
	}

	fn token(&self, user: &str) -> Option<String> {
		self.users.get(user).and_then(|u| u.token.clone())
	}

	fn follows(&self, a: &str, b: &str) -> bool {
		self.follows.contains(&(a.to_string(), b.to_string()))
	}

	/// `CanReadPost` for a logged-in user.
	fn can_read(&self, user: &str, post: &ModelPost) -> bool {
		!post.deleted && (!post.followers_only || self.follows(user, &post.author))
	}

	/// `is-post-public`: readable anonymously.
	fn is_public(&self, post: &ModelPost) -> bool {
		!post.deleted && !post.followers_only
	}

	fn post(&self, idx: usize) -> Option<&ModelPost> {
		self.posts.get(idx)
	}

	fn returned(&self, idx: usize) -> Outcome {
		let p = &self.posts[idx];
		Outcome::ReturnedPost {
			author: p.author.clone(),
			text: p.text.clone(),
			likes: p.likes.len(),
			replies: p
				.replies
				.iter()
				.filter_map(|i| self.posts[*i].pid)
				.collect(),
			parent: p.parent,
		}
	}

	/// `take n ∘ filter ∘ newest-first` over the post list. The posts vec
	/// is creation order, so `.rev()` already yields newest-first.
	fn timeline(&self, readable: impl Fn(&ModelPost) -> bool, n: u64) -> Vec<PostId> {
		self.posts
			.iter()
			.rev()
			.filter(|p| readable(p))
			.filter_map(|p| p.pid)
			.take(n as usize)
			.collect()
	}
}

// ----------------------------------------------------------------------
// running a scenario
// ----------------------------------------------------------------------

static COUNTER: AtomicU32 = AtomicU32::new(0);

/// A database directory that removes itself when dropped, so every property
/// run and test cleans up after itself — including when one panics.
struct TempDb(PathBuf);

impl Drop for TempDb {
	fn drop(&mut self) {
		let _ = std::fs::remove_dir_all(&self.0);
	}
}

fn fresh_state() -> (AppState, TempDb) {
	let n = COUNTER.fetch_add(1, Ordering::Relaxed);
	let dir =
		std::env::temp_dir().join(format!("formal-twitter-spec-{}-{}", std::process::id(), n));
	let _ = std::fs::remove_dir_all(&dir);
	// The guard is bound before the database opens, so even a failed open
	// leaves nothing behind.
	let db = TempDb(dir);
	let path = db.0.join("spec.sqlite");
	let state =
		AppState::try_new(&path, 2, Duration::from_secs(3600)).expect("cannot open test db");
	(state, db)
}

fn seed_followers_only(state: &AppState, user: &str, pass: &str) {
	let mut conn = state.db.conn();
	let _ = diesel::insert_into(accounts::table)
		.values((
			accounts::username.eq(user),
			accounts::password.eq(hash_password(pass)),
			accounts::default_visibility.eq(1),
		))
		.execute(&mut *conn);
}

fn expire_all(state: &AppState) {
	let mut conn = state.db.conn();
	let _ = diesel::update(sessions::table)
		.set(sessions::expires_at.eq(0))
		.execute(&mut *conn);
	// The caches may hold sessions that were live a moment ago; drop them
	// so the expiry is observed, the way a fresh process would.
	state.cache.lock().unwrap().sessions.clear();
}

/// Apply one action to both the model and the implementation, comparing
/// every outcome against the spec.
fn apply(state: &AppState, m: &mut Model, action: &Action) -> Result<(), String> {
	match action {
		Action::Register { user, pass } => {
			let expected = if m.users.contains_key(user) {
				Outcome::SignupFailed
			} else {
				m.users.insert(
					user.to_string(),
					UserModel {
						pass: pass.clone(),
						token: None,
						session_alive: false,
						followers_only_default: false,
					},
				);
				Outcome::Success
			};
			let out = state.step(&Command::Register(user.clone(), pass.clone()));
			check(&out, &expected, &format!("register {}", user))?;
			Ok(())
		}
		Action::SeedFollowersOnly { user, pass } => {
			if !m.users.contains_key(user) {
				m.users.insert(
					user.to_string(),
					UserModel {
						pass: pass.clone(),
						token: None,
						session_alive: false,
						followers_only_default: true,
					},
				);
				seed_followers_only(state, user, pass);
			}
			Ok(())
		}
		Action::Login { user, pass } => {
			let creds_ok = m.users.get(user).map(|u| u.pass == *pass).unwrap_or(false);
			let out = state.step(&Command::Authenticate(user.clone(), pass.clone()));
			if creds_ok {
				match out {
					Outcome::IssuedSession(sid) => {
						let u = m.users.get_mut(user).unwrap();
						u.token = Some(sid.to_string());
						u.session_alive = true;
						Ok(())
					}
					other => Err(format!("login {}: {:?} != issued-session", user, other)),
				}
			} else {
				check(&out, &Outcome::LoginFailed, &format!("login {}", user))?;
				Ok(())
			}
		}
		Action::Logout { user } => {
			let expected = if m.token_valid(user) {
				Outcome::Success
			} else {
				Outcome::Expired
			};
			let out = state.step(&Command::RevokeToken(sid_of(&m.token(user))));
			if m.token_valid(user) {
				m.users.get_mut(user).unwrap().session_alive = false;
			}
			check(&out, &expected, &format!("logout {}", user))?;
			Ok(())
		}
		Action::Publish { user, text, parent } => {
			let sid = sid_of(&m.token(user));
			if !m.token_valid(user) {
				let out = state.step(&Command::Publish(sid, text.clone(), None));
				check(&out, &Outcome::Expired, &format!("publish {}", user))?;
				return Ok(());
			}
			let parent_pid = match parent {
				None => None,
				Some(i) => m.post(*i as usize).and_then(|p| p.pid).or(Some(GHOST_PID)),
			};
			let expected_denied = match parent {
				None => false,
				Some(i) => match m.post(*i as usize) {
					None => true,
					Some(p) => !m.can_read(user, p),
				},
			};
			let out = state.step(&Command::Publish(sid, text.clone(), parent_pid));
			if expected_denied {
				check(&out, &Outcome::Denied, &format!("publish reply {}", user))?;
				return Ok(());
			}
			match out {
				Outcome::CreatedPost(pid) => {
					// `new-reply` (spec/Twitter.agda): a reply to a
					// followers-only parent is followers-only; otherwise it
					// carries the posting user's default visibility.
					let default_followers_only = m.users.get(user).unwrap().followers_only_default;
					let followers_only = match parent {
						Some(pi) => m.posts[*pi as usize].followers_only || default_followers_only,
						None => default_followers_only,
					};
					let idx = m.posts.len();
					m.posts.push(ModelPost {
						author: user.to_string(),
						text: text.clone(),
						followers_only,
						deleted: false,
						likes: HashSet::new(),
						replies: Vec::new(),
						parent: parent_pid,
						pid: Some(pid),
					});
					if let Some(pi) = parent {
						m.posts[*pi as usize].replies.insert(0, idx);
					}
					Ok(())
				}
				other => Err(format!("publish {}: {:?} != created-post", user, other)),
			}
		}
		Action::Delete { user, idx } => {
			let sid = sid_of(&m.token(user));
			if !m.token_valid(user) {
				let out = state.step(&Command::Delete(sid, PostId(0)));
				check(&out, &Outcome::Expired, &format!("delete {}", user))?;
				return Ok(());
			}
			let expected = match m.post(*idx as usize) {
				None => Outcome::Denied,
				Some(p) if p.author != *user => Outcome::Denied,
				Some(_) => Outcome::Success,
			};
			let pid = m
				.post(*idx as usize)
				.and_then(|p| p.pid)
				.unwrap_or(PostId(0));
			let out = state.step(&Command::Delete(sid, pid));
			check(&out, &expected, &format!("delete {}", user))?;
			if expected == Outcome::Success {
				m.posts[*idx as usize].deleted = true;
			}
			Ok(())
		}
		Action::Like { user, idx } | Action::Unlike { user, idx } => {
			let liked = matches!(action, Action::Like { .. });
			let sid = sid_of(&m.token(user));
			if !m.token_valid(user) {
				let out = state.step(&Command::Like(sid, PostId(0)));
				check(&out, &Outcome::Expired, &format!("like {}", user))?;
				return Ok(());
			}
			let expected = match m.post(*idx as usize) {
				None => Outcome::Denied,
				Some(p) if !m.can_read(user, p) => Outcome::Denied,
				Some(_) => Outcome::Success,
			};
			let pid = m
				.post(*idx as usize)
				.and_then(|p| p.pid)
				.unwrap_or(PostId(0));
			let cmd = if liked {
				Command::Like(sid, pid)
			} else {
				Command::Unlike(sid, pid)
			};
			let out = state.step(&cmd);
			check(&out, &expected, &format!("like {}", user))?;
			if expected == Outcome::Success {
				let likes = &mut m.posts[*idx as usize].likes;
				if liked {
					likes.insert(user.to_string());
				} else {
					likes.remove(user);
				}
			}
			Ok(())
		}
		Action::Follow { user, target } | Action::Unfollow { user, target } => {
			let follow = matches!(action, Action::Follow { .. });
			let sid = sid_of(&m.token(user));
			if !m.token_valid(user) {
				let out = state.step(&Command::Follow(sid, target.clone()));
				check(&out, &Outcome::Expired, &format!("follow {}", user))?;
				return Ok(());
			}
			let cmd = if follow {
				Command::Follow(sid, target.clone())
			} else {
				Command::Unfollow(sid, target.clone())
			};
			let out = state.step(&cmd);
			check(&out, &Outcome::Success, &format!("follow {}", user))?;
			if follow {
				m.follows.insert((user.to_string(), target.clone()));
			} else {
				m.follows.remove(&(user.to_string(), target.clone()));
			}
			Ok(())
		}
		Action::Read { user, idx } => {
			let expected = match user {
				None => match m.post(*idx as usize) {
					None => Outcome::Denied,
					Some(_) if m.is_public(m.post(*idx as usize).unwrap()) => {
						m.returned(*idx as usize)
					}
					Some(_) => Outcome::Denied,
				},
				Some(u) => {
					if !m.token_valid(u) {
						Outcome::Expired
					} else {
						match m.post(*idx as usize) {
							None => Outcome::Denied,
							Some(_) if m.can_read(u, m.post(*idx as usize).unwrap()) => {
								m.returned(*idx as usize)
							}
							Some(_) => Outcome::Denied,
						}
					}
				}
			};
			// A named user always sends `just sid` (even a dead token, so
			// the implementation observes the expiry); anonymous sends none.
			let sid = match user {
				Some(u) => sid_of(&m.token(u)),
				None => NO_TOKEN,
			};
			let pid = m
				.post(*idx as usize)
				.and_then(|p| p.pid)
				.unwrap_or(PostId(0));
			let cmd = match user {
				Some(_) => Command::ReadPost(Some(sid), pid),
				None => Command::ReadPost(None, pid),
			};
			let out = state.step(&cmd);
			check(&out, &expected, &format!("read {:?} {}", user, idx))?;
			Ok(())
		}
		Action::PersonalTimeline { user, n } => {
			let sid = sid_of(&m.token(user));
			if !m.token_valid(user) {
				let out = state.step(&Command::ReadPersonalTimeline(sid, *n));
				check(&out, &Outcome::Expired, &format!("personal {}", user))?;
				return Ok(());
			}
			let expected = m.timeline(|p| !p.deleted && m.follows(user, &p.author), *n);
			let out = state.step(&Command::ReadPersonalTimeline(sid, *n));
			match out {
				Outcome::ReturnedTimeline(got) if got == expected => Ok(()),
				other => Err(format!(
					"personal timeline {}: {:?} != {:?}",
					user, other, expected
				)),
			}
		}
		Action::GlobalTimeline { user, n } => {
			let sid = match user {
				Some(u) => sid_of(&m.token(u)),
				None => NO_TOKEN,
			};
			if let Some(u) = user
				&& !m.token_valid(u)
			{
				let out = state.step(&Command::ReadGlobalTimeline(Some(sid), *n));
				check(&out, &Outcome::Expired, &format!("global {}", u))?;
				return Ok(());
			}
			let expected = match user {
				None => m.timeline(|p| m.is_public(p), *n),
				Some(u) => m.timeline(
					|p| !p.deleted && (!p.followers_only || m.follows(u, &p.author)),
					*n,
				),
			};
			let cmd = match user {
				Some(u) => Command::ReadGlobalTimeline(Some(sid_of(&m.token(u))), *n),
				None => Command::ReadGlobalTimeline(None, *n),
			};
			let out = state.step(&cmd);
			match out {
				Outcome::ReturnedTimeline(got) if got == expected => Ok(()),
				other => Err(format!(
					"global timeline {:?}: {:?} != {:?}",
					user, other, expected
				)),
			}
		}
		Action::TimePasses => {
			// The spec's `session-timeout` revokes every active session, but
			// its World has no clock; the implementation refines session
			// validity with a TTL and revokes what has aged (ageing is checked
			// at lookup time). Nothing ages within a scenario — the session
			// TTL is 3600s — so this step revokes nothing and every session
			// stays valid, exactly as the model says. Ageing itself is
			// exercised by AgeSession and ExpireAll.
			let out = state.step(&Command::TimePasses);
			check(&out, &Outcome::Success, "time-passes")?;
			Ok(())
		}
		Action::ExpireAll => {
			expire_all(state);
			for u in m.users.values_mut() {
				u.session_alive = false;
			}
			Ok(())
		}
		Action::AgeSession { user } => {
			let alive = m
				.users
				.get(user)
				.map(|u| u.session_alive && u.token.is_some())
				.unwrap_or(false);
			if alive {
				let token = m.users.get(user).unwrap().token.clone().unwrap();
				let sid = SessionId(token.parse().unwrap());
				let mut conn = state.db.conn();
				let _ = diesel::update(sessions::table.filter(sessions::token.eq(sid.to_string())))
					.set(sessions::expires_at.eq(0))
					.execute(&mut *conn);
				// Drop the cached entry: until its own TTL evicts it, it may
				// still claim the session live — the cold-cache view is what
				// the aged database must now enforce.
				state.cache.lock().unwrap().sessions.remove(&sid);
				m.users.get_mut(user).unwrap().session_alive = false;
			}
			Ok(())
		}
	}
}

fn check(actual: &Outcome, expected: &Outcome, what: &str) -> Result<(), String> {
	if actual == expected {
		Ok(())
	} else {
		Err(format!("{}: {:?} != {:?}", what, actual, expected))
	}
}

fn run_scenario(actions: Vec<Action>) -> bool {
	let (state, _db) = fresh_state();
	let mut model = Model::new();
	let mut ok = true;
	for action in actions.into_iter().take(30) {
		if let Err(msg) = apply(&state, &mut model, &action) {
			eprintln!("scenario failed: {}", msg);
			ok = false;
			break;
		}
	}
	ok
}

/// Property: every randomly generated scenario of commands matches the
/// spec's transitions, step for step.
#[quickcheck]
fn qc_scenario(actions: Vec<Action>) -> bool {
	run_scenario(actions)
}

/// Replace the session id a command carries with one that was never issued,
/// covering every command that carries one (`extract_sid` returns `Some`).
fn with_dead_session(cmd: &Command) -> Command {
	match cmd {
		Command::Publish(_, txt, parent) => Command::Publish(NO_TOKEN, txt.clone(), *parent),
		Command::Delete(_, pid) => Command::Delete(NO_TOKEN, *pid),
		Command::ReadPost(Some(_), pid) => Command::ReadPost(Some(NO_TOKEN), *pid),
		Command::ReadPost(None, pid) => Command::ReadPost(None, *pid),
		Command::ReadPersonalTimeline(_, n) => Command::ReadPersonalTimeline(NO_TOKEN, *n),
		Command::ReadGlobalTimeline(Some(_), n) => Command::ReadGlobalTimeline(Some(NO_TOKEN), *n),
		Command::ReadGlobalTimeline(None, n) => Command::ReadGlobalTimeline(None, *n),
		Command::RevokeToken(_) => Command::RevokeToken(NO_TOKEN),
		Command::Follow(_, user) => Command::Follow(NO_TOKEN, user.clone()),
		Command::Unfollow(_, user) => Command::Unfollow(NO_TOKEN, user.clone()),
		Command::Like(_, pid) => Command::Like(NO_TOKEN, *pid),
		Command::Unlike(_, pid) => Command::Unlike(NO_TOKEN, *pid),
		other => other.clone(),
	}
}

/// Property: on a fresh database `expired` is returned exactly for commands
/// that carry a session id (none can be valid there): a command carrying a
/// never-issued session always expires, and a command carrying no session
/// never does. This ties `extract_sid` to the behaviour of `step` (register
/// succeeds, login fails, anonymous reads/timelines proceed, time-passes
/// succeeds).
///
/// Spec note: `failed-access`'s premise is vacuously true when `extract-sid`
/// is `nothing`, so the spec also permits `expired` for session-less
/// commands. The implementation deliberately refines that by running the
/// command's own transition when there is no session id; this property pins
/// that choice. `expired-inversion` / `expired-iff-invalid` in ImplProofs.agda
/// cover the session-carrying direction.
#[quickcheck]
fn qc_expired_iff_extract_sid(cmd: Command) -> bool {
	let (state, _db) = fresh_state();
	let dead = with_dead_session(&cmd);
	let out = state.step(&dead);
	(out == Outcome::Expired) == extract_sid(&dead).is_some()
}

/// A fixed script covering the happy path end to end — register, login,
/// publish, reply, follow, like, timelines, delete, logout — succeeds
/// exactly where the spec says it should. Not a QuickCheck property: the
/// script is fixed, so it runs once; the random scenario property above
/// covers the ∀.
#[test]
fn script_end_to_end() {
	let actions = vec![
		Action::Register {
			user: "alice".into(),
			pass: "p1".into(),
		},
		Action::Register {
			user: "alice".into(),
			pass: "p1".into(),
		},
		Action::Register {
			user: "bob".into(),
			pass: "p2".into(),
		},
		Action::Login {
			user: "alice".into(),
			pass: "wrong".into(),
		},
		Action::Login {
			user: "alice".into(),
			pass: "p1".into(),
		},
		Action::Login {
			user: "bob".into(),
			pass: "p2".into(),
		},
		Action::Publish {
			user: "alice".into(),
			text: "hello".into(),
			parent: None,
		},
		Action::Publish {
			user: "alice".into(),
			text: "reply".into(),
			parent: Some(0),
		},
		Action::Read { user: None, idx: 0 },
		Action::Read {
			user: Some("bob".into()),
			idx: 1,
		},
		Action::Like {
			user: "bob".into(),
			idx: 0,
		},
		Action::GlobalTimeline { user: None, n: 10 },
		Action::PersonalTimeline {
			user: "bob".into(),
			n: 10,
		},
		Action::Follow {
			user: "bob".into(),
			target: "alice".into(),
		},
		Action::PersonalTimeline {
			user: "bob".into(),
			n: 10,
		},
		Action::Delete {
			user: "bob".into(),
			idx: 0,
		},
		Action::Delete {
			user: "alice".into(),
			idx: 0,
		},
		Action::Read { user: None, idx: 0 },
		Action::Logout {
			user: "alice".into(),
		},
		Action::Publish {
			user: "alice".into(),
			text: "late".into(),
			parent: None,
		},
		Action::TimePasses,
	];
	assert!(run_scenario(actions), "the fixed script must pass");
}

/// Fixed script pinning the `new-reply` visibility rule
/// (spec/Twitter.agda): a reply to a followers-only post is itself
/// followers-only, even when the replier's default visibility is
/// everyone. carol is seeded with a followers-only default; alice
/// (everyone default) follows her and replies; dave (everyone default,
/// following nobody) must not see carol's post or alice's reply —
/// anonymously or logged in — until he follows alice. The random scenario
/// property can generate this world, but the model and the implementation
/// would have to share the same wrong rule for it to slip through, so this
/// fixed script pins the rule explicitly.
#[test]
fn script_reply_to_private_post_is_private() {
	let actions = vec![
		Action::SeedFollowersOnly {
			user: "carol".into(),
			pass: "p1".into(),
		},
		Action::Login {
			user: "carol".into(),
			pass: "p1".into(),
		},
		Action::Register {
			user: "alice".into(),
			pass: "p1".into(),
		},
		Action::Login {
			user: "alice".into(),
			pass: "p1".into(),
		},
		Action::Register {
			user: "dave".into(),
			pass: "p2".into(),
		},
		Action::Login {
			user: "dave".into(),
			pass: "p2".into(),
		},
		// carol's post: followers-only (her default visibility).
		Action::Publish {
			user: "carol".into(),
			text: "secret".into(),
			parent: None,
		},
		// alice follows carol and replies to her post.
		Action::Follow {
			user: "alice".into(),
			target: "carol".into(),
		},
		Action::Publish {
			user: "alice".into(),
			text: "private reply".into(),
			parent: Some(0),
		},
		// followers of the author can read carol's post...
		Action::Read {
			user: Some("alice".into()),
			idx: 0,
		},
		// ...but dave and anonymous readers cannot.
		Action::Read {
			user: Some("dave".into()),
			idx: 0,
		},
		Action::Read { user: None, idx: 0 },
		// alice's reply is followers-only too (new-reply): not even alice
		// can read it (the spec has no author exception), and dave and
		// anonymous readers cannot either.
		Action::Read {
			user: Some("alice".into()),
			idx: 1,
		},
		Action::Read {
			user: Some("dave".into()),
			idx: 1,
		},
		Action::Read { user: None, idx: 1 },
		// the anonymous global timeline hides both posts.
		Action::GlobalTimeline { user: None, n: 10 },
		// once dave follows alice, the reply becomes readable to him and
		// shows up in his personal timeline.
		Action::Follow {
			user: "dave".into(),
			target: "alice".into(),
		},
		Action::Read {
			user: Some("dave".into()),
			idx: 1,
		},
		Action::PersonalTimeline {
			user: "dave".into(),
			n: 10,
		},
	];
	assert!(run_scenario(actions), "the private-reply script must pass");
}

/// Fixed script pinning `time-passes` as the TTL refinement of
/// `session-timeout`: an expired session row is revoked and the token stops
/// working, while a live session is left untouched and keeps working.
/// Mirrors `time-passes-inversion` in ImplProofs.agda.
#[test]
fn script_time_passes_revokes_expired_sessions() {
	let (state, _db) = fresh_state();

	assert_eq!(
		state.step(&Command::Register("alice".into(), "p1".into())),
		Outcome::Success
	);
	let Outcome::IssuedSession(expired_sid) =
		state.step(&Command::Authenticate("alice".into(), "p1".into()))
	else {
		panic!("alice login must issue a session");
	};
	assert_eq!(
		state.step(&Command::Register("bob".into(), "p2".into())),
		Outcome::Success
	);
	let Outcome::IssuedSession(live_sid) =
		state.step(&Command::Authenticate("bob".into(), "p2".into()))
	else {
		panic!("bob login must issue a session");
	};

	// Age alice's session behind the server's back (deadline in the past and
	// the cached row dropped, as a reaper/another process would).
	{
		let mut conn = state.db.conn();
		diesel::update(sessions::table.filter(sessions::token.eq(expired_sid.to_string())))
			.set(sessions::expires_at.eq(0))
			.execute(&mut *conn)
			.expect("age session row");
	}
	state.cache.lock().unwrap().sessions.remove(&expired_sid);

	assert_eq!(state.step(&Command::TimePasses), Outcome::Success);

	let mut conn = state.db.conn();
	let expired_status: i32 = sessions::table
		.filter(sessions::token.eq(expired_sid.to_string()))
		.select(sessions::status)
		.first(&mut *conn)
		.expect("expired session row exists");
	let live_status: i32 = sessions::table
		.filter(sessions::token.eq(live_sid.to_string()))
		.select(sessions::status)
		.first(&mut *conn)
		.expect("live session row exists");
	assert_eq!(expired_status, SESSION_REVOKED);
	assert_eq!(live_status, SESSION_ACTIVE);
	drop(conn);

	// The revoked token expires; the live token still posts.
	assert_eq!(
		state.step(&Command::Publish(expired_sid, "late".into(), None)),
		Outcome::Expired
	);
	assert!(matches!(
		state.step(&Command::Publish(live_sid, "fine".into(), None)),
		Outcome::CreatedPost(_)
	));

	drop(state);
}
