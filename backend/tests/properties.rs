//! Property tests for the formal-twitter backend.
//!
//! Every property mirrors a theorem in `backend/ImplProofs.agda`; the mapping is
//! named in a comment above each test so the two sides can be reviewed for
//! alignment (AGENTS.md requires a proof for every test of an internal function,
//! and a QuickCheck test for every `∀` in Agda).
//!
//! The orphan rule forbids implementing quickcheck's `Arbitrary` directly for
//! `World` and `Command` (both foreign to this crate), so they are wrapped in
//! local newtypes [`ArbWorld`] / [`ArbCommand`].

use formal_twitter::engine::{self, Command, Result};
use formal_twitter::model::{
	Account, Post, PostId, PostStatus, SessionId, SessionStatus, Visibility, World, can_read_post,
	follows_post_author, is_post_public,
};
use quickcheck::{Arbitrary, Gen};
use quickcheck_macros::quickcheck;

/// A fixed pool of usernames keeps generated worlds interesting: sessions and
/// follows often refer to accounts that actually exist.
const NAMES: [&str; 4] = ["alice", "bob", "carol", "dave"];

fn arb_bool(g: &mut Gen) -> bool {
	*g.choose(&[true, false]).unwrap()
}

fn arb_name(g: &mut Gen) -> String {
	(*g.choose(&NAMES).unwrap()).to_string()
}

/// A random world.  Identifiers are assigned monotonically (as the spec's
/// `CreateNew` demands), but accounts/sessions/posts/follows are otherwise
/// arbitrary so the predicates are exercised across all cases.
fn gen_world(g: &mut Gen) -> World {
	let mut w = World::default();
	for name in NAMES {
		if arb_bool(g) {
			w.accounts.insert(
				name.to_string(),
				Account {
					password: Arbitrary::arbitrary(g),
					default_visibility: if arb_bool(g) {
						Visibility::Everyone
					} else {
						Visibility::FollowersOnly
					},
				},
			);
		}
	}
	for _ in 0..g.size().min(4) {
		let (a, b) = (arb_name(g), arb_name(g));
		w.follows.insert((a, b));
	}
	let mut sid = 1;
	for _ in 0..g.size().min(4) {
		let status = if arb_bool(g) {
			SessionStatus::Active(arb_name(g))
		} else {
			SessionStatus::Revoked
		};
		w.sessions.insert(sid, status);
		sid += 1;
	}
	w.next_session_id = sid;
	let mut pid = 1;
	for _ in 0..g.size().min(4) {
		w.posts.insert(
			pid,
			Post {
				author: arb_name(g),
				text: Arbitrary::arbitrary(g),
				visibility: if arb_bool(g) {
					Visibility::Everyone
				} else {
					Visibility::FollowersOnly
				},
				status: if arb_bool(g) {
					PostStatus::Live
				} else {
					PostStatus::Deleted
				},
				likes: (0..g.size().min(3)).map(|_| arb_name(g)).collect(),
				parent: if arb_bool(g) && pid > 1 {
					Some(pid - 1)
				} else {
					None
				},
			},
		);
		pid += 1;
	}
	w.next_post_id = pid;
	w
}

/// A random command covering every constructor of the spec's `Command`.
fn gen_command(g: &mut Gen) -> Command {
	let sid: SessionId = Arbitrary::arbitrary(g);
	let pid: PostId = Arbitrary::arbitrary(g);
	let text: String = Arbitrary::arbitrary(g);
	let name: String = Arbitrary::arbitrary(g);
	match <u8 as Arbitrary>::arbitrary(g) as usize % 16 {
		0 => Command::Publish {
			sid,
			text,
			parent: None,
		},
		1 => Command::Publish {
			sid,
			text,
			parent: if arb_bool(g) { Some(pid) } else { None },
		},
		2 => Command::Delete { sid, pid },
		3 => Command::ReadPost {
			sid: Some(sid),
			pid,
		},
		4 => Command::ReadPost { sid: None, pid },
		5 => Command::ReadPersonalTimeline {
			sid,
			n: (pid % 10) as usize,
		},
		6 => Command::ReadGlobalTimeline {
			sid: Some(sid),
			n: (pid % 10) as usize,
		},
		7 => Command::ReadGlobalTimeline {
			sid: None,
			n: (pid % 10) as usize,
		},
		8 => Command::Authenticate {
			username: name,
			password: text,
		},
		9 => Command::RevokeToken { sid },
		10 => Command::Register {
			username: name,
			password: text,
		},
		11 => Command::Follow {
			sid,
			followee: name,
		},
		12 => Command::Unfollow {
			sid,
			followee: name,
		},
		13 => Command::Like { sid, pid },
		14 => Command::Unlike { sid, pid },
		_ => Command::TimePasses,
	}
}

#[derive(Clone, Debug)]
struct ArbWorld(World);

#[derive(Clone, Debug)]
struct ArbCommand(Command);

impl Arbitrary for ArbWorld {
	fn arbitrary(g: &mut Gen) -> Self {
		ArbWorld(gen_world(g))
	}
}

impl Arbitrary for ArbCommand {
	fn arbitrary(g: &mut Gen) -> Self {
		ArbCommand(gen_command(g))
	}
}

// ---------------------------------------------------------------------------
// Reference characterisations, derived from the Agda theorems below.
// ---------------------------------------------------------------------------

/// `ImplProofs`: `crp-public` / `crp-private` / `crp-elim`.
fn ref_can_read_post(w: &World, sid: SessionId, pid: PostId) -> bool {
	let user = match w.valid_session(sid) {
		Some(u) => u.to_string(),
		None => return false,
	};
	let post = match w.post_at(pid) {
		Some(p) => p,
		None => return false,
	};
	if post.status != PostStatus::Live {
		return false;
	}
	match post.visibility {
		Visibility::Everyone => true,
		Visibility::FollowersOnly => w.follows(&user, &post.author),
	}
}

/// `ImplProofs`: `isp-yes→`.
fn ref_is_post_public(w: &World, pid: PostId) -> bool {
	match w.post_at(pid) {
		Some(p) => p.visibility == Visibility::Everyone && p.status == PostStatus::Live,
		None => false,
	}
}

/// `ImplProofs`: `fpa-nothing` / `fpa-just`.
fn ref_follows_post_author(w: &World, user: &str, pid: PostId) -> bool {
	match w.post_at(pid) {
		Some(p) => w.follows(user, &p.author),
		None => false,
	}
}

/// A world with `username` registered and logged in, plus its session id.
fn logged_in(username: &str, password: &str) -> (World, SessionId) {
	let mut w = World::default();
	engine::step(
		&mut w,
		Command::Register {
			username: username.to_string(),
			password: password.to_string(),
		},
	);
	match engine::step(
		&mut w,
		Command::Authenticate {
			username: username.to_string(),
			password: password.to_string(),
		},
	) {
		Result::IssuedSession(sid) => (w, sid),
		other => panic!("expected a session, got {other:?}"),
	}
}

// ---------------------------------------------------------------------------
// Properties.
// ---------------------------------------------------------------------------

/// `can_read_post` ↔ `ImplProofs.crp-public` / `crp-private` / `crp-elim`.
#[quickcheck]
fn can_read_post_matches_spec(w: ArbWorld, sid: SessionId, pid: PostId) -> bool {
	can_read_post(&w.0, sid, pid) == ref_can_read_post(&w.0, sid, pid)
}

/// `is_post_public` ↔ `ImplProofs.isp-yes→`.
#[quickcheck]
fn is_post_public_matches_spec(w: ArbWorld, pid: PostId) -> bool {
	is_post_public(&w.0, pid) == ref_is_post_public(&w.0, pid)
}

/// `follows_post_author` ↔ `ImplProofs.fpa-nothing` / `fpa-just`.
#[quickcheck]
fn follows_post_author_matches_spec(w: ArbWorld, user: String, pid: PostId) -> bool {
	follows_post_author(&w.0, &user, pid) == ref_follows_post_author(&w.0, &user, pid)
}

/// `engine::extract_sid` ↔ `ImplProofs.es-publish` … `es-time-passes`.
#[quickcheck]
fn extract_sid_matches_table(cmd: ArbCommand) -> bool {
	let expected = match &cmd.0 {
		Command::Publish { sid, .. }
		| Command::Delete { sid, .. }
		| Command::ReadPersonalTimeline { sid, .. }
		| Command::RevokeToken { sid }
		| Command::Follow { sid, .. }
		| Command::Unfollow { sid, .. }
		| Command::Like { sid, .. }
		| Command::Unlike { sid, .. } => Some(*sid),
		Command::ReadPost { sid, .. } | Command::ReadGlobalTimeline { sid, .. } => *sid,
		Command::Authenticate { .. } | Command::Register { .. } | Command::TimePasses => None,
	};
	engine::extract_sid(&cmd.0) == expected
}

/// Follow adds the target pair ↔ `ImplProofs.add-new`.
#[quickcheck]
fn follow_adds_target_pair(followee: String) -> bool {
	let (mut w, sid) = logged_in("alice", "pw");
	match engine::step(
		&mut w,
		Command::Follow {
			sid,
			followee: followee.clone(),
		},
	) {
		Result::Success => w.follows("alice", &followee),
		_ => false,
	}
}

/// Follow keeps existing relations ↔ `ImplProofs.add-keep`.
#[quickcheck]
fn follow_preserves_existing(follower: String, kept: String, added: String) -> bool {
	let (mut w, sid) = logged_in("alice", "pw");
	w.follows.insert((follower.clone(), kept.clone()));
	match engine::step(
		&mut w,
		Command::Follow {
			sid,
			followee: added.clone(),
		},
	) {
		Result::Success => w.follows("alice", &added) && w.follows(&follower, &kept),
		_ => false,
	}
}

/// Unfollow removes the target pair ↔ `ImplProofs.rem-new`.
#[quickcheck]
fn unfollow_removes_target_pair(followee: String) -> bool {
	let (mut w, sid) = logged_in("alice", "pw");
	engine::step(
		&mut w,
		Command::Follow {
			sid,
			followee: followee.clone(),
		},
	);
	match engine::step(
		&mut w,
		Command::Unfollow {
			sid,
			followee: followee.clone(),
		},
	) {
		Result::Success => !w.follows("alice", &followee),
		_ => false,
	}
}

/// Unfollow keeps other relations ↔ `ImplProofs.rem-else`.
#[quickcheck]
fn unfollow_preserves_existing(follower: String, kept: String, removed: String) -> bool {
	let (mut w, sid) = logged_in("alice", "pw");
	w.follows.insert((follower.clone(), kept.clone()));
	engine::step(
		&mut w,
		Command::Follow {
			sid,
			followee: removed.clone(),
		},
	);
	match engine::step(
		&mut w,
		Command::Unfollow {
			sid,
			followee: removed,
		},
	) {
		Result::Success => w.follows(&follower, &kept),
		_ => false,
	}
}

/// A command with an invalid session steps to `expired`, world unchanged ↔
/// `ImplProofs.step-expired` (the spec's `failed-access`).
#[quickcheck]
fn step_expired_on_invalid_session(w: ArbWorld, cmd: ArbCommand) -> bool {
	match engine::extract_sid(&cmd.0) {
		Some(sid) if w.0.valid_session(sid).is_none() => {
			let mut after = w.0.clone();
			let result = engine::step(&mut after, cmd.0);
			result == Result::Expired && after == w.0
		}
		_ => true,
	}
}
