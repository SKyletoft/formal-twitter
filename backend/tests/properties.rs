//! Property tests for the formal-twitter backend.
//!
//! Every property mirrors a theorem in `backend/ImplProofs.agda`; the mapping is
//! named in a comment above each test so the two sides can be reviewed for
//! alignment (AGENTS.md requires a proof for every test of an internal function,
//! and a QuickCheck test for every `∀` in Agda).
//!
//! The spec's `Step` rules come in two flavours.  Rules whose side conditions
//! use computable spec functions (`follow`, `unfollow`, `publish`, `read-post`,
//! `is-post-public`, …) are mirrored by lemmas about those functions in
//! `ImplProofs.agda`.  The purely relational rules (`delete`, `like`, `unlike`,
//! `login`, `register`, `logout`, `session-timeout`) define no computable spec
//! function — see the note in `ImplProofs.agda` section 13 — so their mirrors
//! check the implementation against the rules' stated postconditions and cite
//! the rule in `spec/Twitter.agda` instead.
//!
//! The orphan rule forbids implementing quickcheck's `Arbitrary` directly for
//! `World` and `Command` (both foreign to this crate), so they are wrapped in
//! local newtypes [`ArbWorld`] / [`ArbCommand`].

use formal_twitter::cache::Cache;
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

/// One operation of a differential cache test: an insert (carrying its own
/// timestamp, which may move the clock backwards) or a clear.
#[derive(Clone, Debug)]
enum CacheOp {
	Insert { key: String, at: u64, value: u64 },
	Clear,
}

/// A random op sequence, bounded so expiry and eviction stay frequent.
fn gen_cache_ops(g: &mut Gen) -> Vec<CacheOp> {
	let n = 1 + u8::arbitrary(g) % 40;
	(0..n)
		.map(|_| {
			if arb_bool(g) {
				CacheOp::Insert {
					key: format!("k{}", u8::arbitrary(g) % 8),
					at: (u32::arbitrary(g) % 200) as u64,
					value: (u32::arbitrary(g) % 200) as u64,
				}
			} else {
				CacheOp::Clear
			}
		})
		.collect()
}

#[derive(Clone, Debug)]
struct ArbCacheOps(Vec<CacheOp>);

impl Arbitrary for ArbCacheOps {
	fn arbitrary(g: &mut Gen) -> Self {
		ArbCacheOps(gen_cache_ops(g))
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

/// A copy of `extra` with `username` registered (if absent) and logged in,
/// plus the fresh session id.  The generated worlds' id counters are already
/// consistent, so cloning keeps the monotonic-`CreateNew` invariant.
fn world_with_session(extra: &World, username: &str, password: &str) -> (World, SessionId) {
	let mut w = extra.clone();
	if w.accounts.contains_key(username) {
		w.accounts.get_mut(username).unwrap().password = password.to_string();
	} else {
		engine::step(
			&mut w,
			Command::Register {
				username: username.to_string(),
				password: password.to_string(),
			},
		);
	}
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

/// `engine::step` `Publish` with no parent ↔ `ImplProofs.np-author` …
/// `np-parent` (spec rule `successful-post`).  The new post gets the next id,
/// is live with the account's default visibility and no likes/replies/parent,
/// and is consed onto the front of `newest-first`.
#[quickcheck]
fn publish_creates_expected_post(w: ArbWorld, text: String) -> bool {
	let (mut base, sid) = world_with_session(&w.0, "alice", "pw");
	let before_newest = base.newest_first();
	let pid = base.next_post_id;
	let default_vis = base.accounts.get("alice").unwrap().default_visibility;

	match engine::step(
		&mut base,
		Command::Publish {
			sid,
			text: text.clone(),
			parent: None,
		},
	) {
		Result::CreatedPost(created) if created == pid => {}
		_ => return false,
	}
	let post_ok = match base.post_at(pid) {
		Some(post) => {
			post.author == "alice"
				&& post.text == text
				&& post.visibility == default_vis
				&& post.status == PostStatus::Live
				&& post.likes.is_empty()
				&& post.parent.is_none()
		}
		None => false,
	};
	let mut expected = vec![pid];
	expected.extend(before_newest);
	post_ok && base.next_post_id == pid + 1 && base.newest_first() == expected
}

/// `engine::step` `Publish` with a parent ↔ `ImplProofs.nr-*` (spec rules
/// `successful-reply` / `failed-reply`).  A reply to a public parent takes the
/// account's default visibility; a reply to a followers-only parent stays
/// followers-only.  The parent id is recorded; the reply is live and starts
/// with no likes.
#[quickcheck]
fn reply_inherits_visibility(w: ArbWorld) -> bool {
	let (mut base, sid) = world_with_session(&w.0, "alice", "pw");
	let default_vis = base.accounts.get("alice").unwrap().default_visibility;
	// alice must be able to read both parents: follow bob, then give bob a
	// public and a followers-only live post.
	base.follows
		.insert(("alice".to_string(), "bob".to_string()));
	base.posts.insert(
		100,
		Post {
			author: "bob".to_string(),
			text: "public".to_string(),
			visibility: Visibility::Everyone,
			status: PostStatus::Live,
			likes: vec![],
			parent: None,
		},
	);
	base.posts.insert(
		101,
		Post {
			author: "bob".to_string(),
			text: "private".to_string(),
			visibility: Visibility::FollowersOnly,
			status: PostStatus::Live,
			likes: vec![],
			parent: None,
		},
	);
	let pid1 = base.next_post_id.max(102);
	base.next_post_id = pid1;

	match engine::step(
		&mut base,
		Command::Publish {
			sid,
			text: "r1".to_string(),
			parent: Some(100),
		},
	) {
		Result::CreatedPost(p) if p == pid1 => {}
		_ => return false,
	}
	match engine::step(
		&mut base,
		Command::Publish {
			sid,
			text: "r2".to_string(),
			parent: Some(101),
		},
	) {
		Result::CreatedPost(p) if p == pid1 + 1 => {}
		_ => return false,
	}
	let r1_ok = match base.post_at(pid1) {
		Some(p) => {
			p.author == "alice"
				&& p.text == "r1"
				&& p.visibility == default_vis
				&& p.parent == Some(100)
				&& p.status == PostStatus::Live
				&& p.likes.is_empty()
		}
		None => false,
	};
	let r2_ok = match base.post_at(pid1 + 1) {
		Some(p) => {
			p.author == "alice"
				&& p.text == "r2"
				&& p.visibility == Visibility::FollowersOnly
				&& p.parent == Some(101)
				&& p.status == PostStatus::Live
				&& p.likes.is_empty()
		}
		None => false,
	};
	r1_ok && r2_ok
}

/// A reply to a parent the session cannot read is denied and the world is
/// unchanged ↔ `ImplProofs.crp-public` / `crp-elim` (¬CanReadPost ⟺ ¬the
/// read conditions) and the spec's `failed-reply`.  alice follows nobody, so
/// a missing, deleted or followers-only parent is unreadable.
#[quickcheck]
fn reply_denied_when_parent_unreadable(w: ArbWorld, pid: PostId) -> bool {
	let (mut base, sid) = world_with_session(&w.0, "alice", "pw");
	base.follows.clear();
	let unreadable = match base.post_at(pid) {
		None => true,
		Some(p) => p.status == PostStatus::Deleted || p.visibility == Visibility::FollowersOnly,
	};
	if !unreadable {
		// The parent is public and live, so the reply succeeds; the positive
		// case is covered by `reply_inherits_visibility`.
		return true;
	}
	let before = base.clone();
	match engine::step(
		&mut base,
		Command::Publish {
			sid,
			text: "nope".to_string(),
			parent: Some(pid),
		},
	) {
		Result::Denied => base == before,
		_ => false,
	}
}

/// `engine::step` `ReadPost` ↔ `ImplProofs.rp-return-post` (spec rules
/// `read-post-logged-in` / `read-post-anonymously`).  A readable post is
/// returned with its author, text, like count and replies; an unreadable one
/// is denied (logged-in: ¬CanReadPost, anonymous: ¬is-post-public).
#[quickcheck]
fn read_post_returns_post_contents(w: ArbWorld, pid: PostId) -> bool {
	let (base, asid) = world_with_session(&w.0, "alice", "pw");
	let readable = can_read_post(&base, asid, pid);
	let public = is_post_public(&base, pid);

	let contents_ok = |author: String, text: String, likes: usize, replies: Vec<PostId>| {
		base.post_at(pid).is_some_and(|p| {
			author == p.author
				&& text == p.text
				&& likes == p.likes.len()
				&& replies == base.replies_of(pid)
		})
	};

	let logged_in = match engine::step(
		&mut base.clone(),
		Command::ReadPost {
			sid: Some(asid),
			pid,
		},
	) {
		Result::Denied if !readable => true,
		Result::ReturnedPost {
			author,
			text,
			likes,
			replies,
		} if readable => contents_ok(author, text, likes, replies),
		_ => false,
	};
	let anonymous = match engine::step(&mut base.clone(), Command::ReadPost { sid: None, pid }) {
		Result::Denied if !public => true,
		Result::ReturnedPost {
			author,
			text,
			likes,
			replies,
		} if public => contents_ok(author, text, likes, replies),
		_ => false,
	};
	logged_in && anonymous
}

/// `engine::step` `Delete` ↔ `ImplProofs.del-*` (spec rules `delete-post` /
/// `failed-delete-non-existant-post` / `failed-delete-not-author`).  The author
/// deletes the post: its status becomes `deleted` and nothing else changes;
/// anyone else (or a missing post) is denied with the world unchanged.
#[quickcheck]
fn delete_sets_deleted_status(w: ArbWorld, pid: PostId) -> bool {
	let (mut base, asid) = world_with_session(&w.0, "alice", "pw");
	let before = base.clone();
	let post = base.post_at(pid).cloned();
	match post {
		None => {
			matches!(
				engine::step(&mut base, Command::Delete { sid: asid, pid }),
				Result::Denied
			) && base == before
		}
		Some(post) => {
			let is_author = post.author == "alice";
			match engine::step(&mut base, Command::Delete { sid: asid, pid }) {
				Result::Denied if !is_author => base == before,
				Result::Success if is_author => match base.post_at(pid) {
					Some(p2) => {
						p2.status == PostStatus::Deleted
							&& p2.author == post.author
							&& p2.text == post.text
							&& p2.visibility == post.visibility
							&& p2.likes == post.likes
							&& p2.parent == post.parent
					}
					None => false,
				},
				_ => false,
			}
		}
	}
}

/// `engine::step` `Like`/`Unlike` ↔ the spec's `like-post` / `unlike-post` /
/// `failed-like-post` / `failed-unlike-post` (relational rules — see the note
/// in `ImplProofs.agda` section 13).  Liking adds the session's user exactly
/// once and preserves everybody else's likes; unliking removes the user and
/// preserves everybody else; unreadable posts are denied with the world
/// unchanged.
#[quickcheck]
fn like_then_unlike_matches_spec(w: ArbWorld, pid: PostId) -> bool {
	let (mut base, asid) = world_with_session(&w.0, "alice", "pw");
	let readable = can_read_post(&base, asid, pid);
	let before = base.clone();
	let before_likes: Vec<String> = base
		.post_at(pid)
		.map(|p| p.likes.clone())
		.unwrap_or_default();

	if !readable {
		let like = engine::step(&mut base, Command::Like { sid: asid, pid });
		let unlike = engine::step(&mut base, Command::Unlike { sid: asid, pid });
		return like == Result::Denied && unlike == Result::Denied && base == before;
	}

	match engine::step(&mut base, Command::Like { sid: asid, pid }) {
		Result::Success => {}
		_ => return false,
	}
	let after_likes = match base.post_at(pid) {
		Some(p) => p.likes.clone(),
		None => return false,
	};
	let like_ok = after_likes.iter().any(|u| u == "alice")
		&& before_likes.iter().all(|u| after_likes.contains(u))
		&& after_likes
			.iter()
			.all(|u| u == "alice" || before_likes.contains(u));

	match engine::step(&mut base, Command::Unlike { sid: asid, pid }) {
		Result::Success => {}
		_ => return false,
	}
	let final_likes = match base.post_at(pid) {
		Some(p) => p.likes.clone(),
		None => return false,
	};
	let unlike_ok = !final_likes.iter().any(|u| u == "alice")
		&& after_likes
			.iter()
			.all(|u| u == "alice" || final_likes.contains(u))
		&& final_likes.iter().all(|u| after_likes.contains(u));

	like_ok && unlike_ok
}

/// `engine::step` timeline reads ↔ the spec's `get-personal-timeline` /
/// `get-private-global-timeline` / `get-public-global-timeline`: the first `n`
/// of `newest-first` that pass the readability filter (and, for the personal
/// timeline, the follows-author filter).
#[quickcheck]
fn timelines_match_spec_pipeline(w: ArbWorld, n: usize) -> bool {
	let (base, asid) = world_with_session(&w.0, "alice", "pw");
	let n = n % 10;

	// Personal timeline: readable AND follows the author.
	let mut expected = Vec::new();
	for pid in base.newest_first() {
		if expected.len() >= n {
			break;
		}
		if can_read_post(&base, asid, pid) && follows_post_author(&base, "alice", pid) {
			expected.push(pid);
		}
	}
	match engine::step(
		&mut base.clone(),
		Command::ReadPersonalTimeline { sid: asid, n },
	) {
		Result::ReturnedTimeline(got) if got == expected => {}
		_ => return false,
	}

	// Private global timeline (logged in): readable.
	let mut expected = Vec::new();
	for pid in base.newest_first() {
		if expected.len() >= n {
			break;
		}
		if can_read_post(&base, asid, pid) {
			expected.push(pid);
		}
	}
	match engine::step(
		&mut base.clone(),
		Command::ReadGlobalTimeline { sid: Some(asid), n },
	) {
		Result::ReturnedTimeline(got) if got == expected => {}
		_ => return false,
	}

	// Public global timeline (anonymous): public.
	let mut expected = Vec::new();
	for pid in base.newest_first() {
		if expected.len() >= n {
			break;
		}
		if is_post_public(&base, pid) {
			expected.push(pid);
		}
	}
	match engine::step(
		&mut base.clone(),
		Command::ReadGlobalTimeline { sid: None, n },
	) {
		Result::ReturnedTimeline(got) if got == expected => {}
		_ => return false,
	}
	true
}

/// `engine::step` `Authenticate` ↔ the spec's `login` / `failed-login-1` /
/// `failed-login-2` (relational rules — see the note in `ImplProofs.agda`
/// section 13).  A known account with the right password gets a fresh active
/// session and nothing else changes; otherwise the attempt fails.
#[quickcheck]
fn authenticate_matches_spec(w: ArbWorld, username: String, password: String) -> bool {
	let mut base = w.0;
	match base.account_at(&username) {
		None => matches!(
			engine::step(
				&mut base,
				Command::Authenticate {
					username: username.clone(),
					password: password.clone(),
				},
			),
			Result::LoginFailed
		),
		Some(acc) => {
			if acc.password != password {
				matches!(
					engine::step(
						&mut base,
						Command::Authenticate {
							username: username.clone(),
							password: password.clone(),
						},
					),
					Result::LoginFailed
				)
			} else {
				let before = base.clone();
				match engine::step(
					&mut base,
					Command::Authenticate {
						username: username.clone(),
						password,
					},
				) {
					Result::IssuedSession(sid) => {
						matches!(base.session_at(sid), Some(SessionStatus::Active(u)) if *u == username)
							&& !before.sessions.contains_key(&sid)
							&& base.next_session_id == before.next_session_id + 1
							&& before
								.sessions
								.iter()
								.all(|(k, v)| base.session_at(*k) == Some(v))
							&& base.accounts == before.accounts
							&& base.posts == before.posts
							&& base.follows == before.follows
					}
					_ => false,
				}
			}
		}
	}
}

/// `engine::step` `Register` ↔ the spec's `create-account` /
/// `failed-create-account` (relational rules — see the note in
/// `ImplProofs.agda` section 13).  A fresh username gets an account with
/// `everyone` default visibility and nothing else changes; an existing one is
/// rejected.
#[quickcheck]
fn register_matches_spec(w: ArbWorld, username: String, password: String) -> bool {
	let mut base = w.0;
	if base.accounts.contains_key(&username) {
		return matches!(
			engine::step(&mut base, Command::Register { username, password }),
			Result::SignupFailed
		);
	}
	let before = base.clone();
	match engine::step(
		&mut base,
		Command::Register {
			username: username.clone(),
			password: password.clone(),
		},
	) {
		Result::Success => {
			matches!(
				base.account_at(&username),
				Some(acc) if acc.password == password && acc.default_visibility == Visibility::Everyone
			) && before
				.accounts
				.iter()
				.all(|(k, v)| base.account_at(k) == Some(v))
				&& base.sessions == before.sessions
				&& base.posts == before.posts
				&& base.follows == before.follows
		}
		_ => false,
	}
}

/// `engine::step` `RevokeToken` / `TimePasses` ↔ the spec's `logout` /
/// `session-timeout` (relational rules — see the note in `ImplProofs.agda`
/// section 13).  Logout revokes exactly that session; time passing revokes
/// every active session; nothing else changes in either case.
#[quickcheck]
fn logout_and_time_passes_revoke_sessions(w: ArbWorld) -> bool {
	let (mut base, sid) = world_with_session(&w.0, "alice", "pw");
	let before = base.clone();
	let logout_ok = match engine::step(&mut base, Command::RevokeToken { sid }) {
		Result::Success => {
			matches!(base.session_at(sid), Some(SessionStatus::Revoked))
				&& before
					.sessions
					.iter()
					.all(|(k, v)| *k == sid || base.session_at(*k) == Some(v))
				&& base.accounts == before.accounts
				&& base.posts == before.posts
				&& base.follows == before.follows
		}
		_ => false,
	};
	let before = base.clone();
	let timeout_ok = match engine::step(&mut base, Command::TimePasses) {
		Result::Success => {
			base.sessions
				.values()
				.all(|s| matches!(s, SessionStatus::Revoked))
				&& base.accounts == before.accounts
				&& base.posts == before.posts
				&& base.follows == before.follows
		}
		_ => false,
	};
	logout_ok && timeout_ok
}

// ---------------------------------------------------------------------------
// Cache properties (backend/src/cache.rs ↔ ImplProofs.agda section 14).
//
// The properties below mirror the individual §14 theorems one by one.  The
// last one (`cache_matches_reference_model`) is a differential property: it
// runs random op sequences against both the real `Cache` and a naive
// reference transcription of the §14 list model, comparing observable
// behaviour after every operation — an implementation-level equivalence check
// on top of §14, not a new semantic claim (no new `∀` in Agda).
// ---------------------------------------------------------------------------

/// `Cache::get` on an empty cache misses every key ↔ `ImplProofs.get-empty`
/// (via `get-miss`: `find k [] ≡ nothing`).
#[quickcheck]
fn cache_get_on_empty_is_none(key: String, now: u64) -> bool {
	let mut c = Cache::<String, u64>::new(4, 100);
	c.is_empty() && c.get(&key, now).is_none()
}

/// `Cache::insert` then `Cache::get` returns the value while fresh, and
/// re-inserting replaces it ↔ `ImplProofs.find-insert` / `get-after-insert`
/// (the fresh case is `(now ∸ t ≤ᵇ ttl) ≡ true`, which `span.min(100)`
/// guarantees for `ttl = 100`).
#[quickcheck]
fn cache_insert_then_get_returns_value(key: String, t: u64, span: u64, v: u64) -> bool {
	let t = t % 1000;
	let mut c = Cache::<String, u64>::new(4, 100);
	c.insert(key.clone(), t, v);
	let fresh = c.get(&key, t + (span % 101)) == Some(v);
	c.insert(key.clone(), t, v.wrapping_add(1));
	fresh && c.get(&key, t) == Some(v.wrapping_add(1)) && c.len() == 1
}

/// An entry older than the TTL is a miss ↔ `ImplProofs.get-stale`
/// (`(now ∸ t ≤ᵇ ttl) ≡ false`).  `t + 101` exceeds the TTL of 100.
#[quickcheck]
fn cache_expired_entry_is_a_miss(key: String, t: u64) -> bool {
	let t = t % 1000;
	let mut c = Cache::<String, u64>::new(4, 100);
	c.insert(key.clone(), t, 7);
	c.get(&key, t + 101).is_none()
}

/// The cache never holds more than `max_entries` entries ↔ `ImplProofs.length-bounded`
/// (`length (evict max c) ≤ max`); every insert composes the bound.
#[quickcheck]
fn cache_len_never_exceeds_max(max: u8, inserts: u8) -> bool {
	let max = max as usize;
	let mut c = Cache::<String, u64>::new(max, 100);
	for i in 0..inserts {
		c.insert(format!("k{i}"), i as u64, i as u64);
	}
	c.len() <= max
}

/// Over the bound the oldest-inserted entries are evicted and the newest
/// `max` remain ↔ `ImplProofs.evict-head` (the head goes first), `find-insert`
/// (the new entry survives) and `find-remove` (the evicted keys no longer
/// resolve).  All entries stay fresh: the TTL is far larger than the times.
#[quickcheck]
fn cache_evicts_oldest_first(max: u8, extra: u8) -> bool {
	let max = 1 + (max % 8) as usize;
	let total = max + 1 + (extra % 8) as usize;
	let now = (total - 1) as u64;
	let mut c = Cache::<String, u64>::new(max, 1_000_000);
	for i in 0..total {
		c.insert(format!("k{i}"), i as u64, i as u64);
	}
	(0..total).all(|i| {
		let k = format!("k{i}");
		if i < total - max {
			c.get(&k, now).is_none()
		} else {
			c.get(&k, now) == Some(i as u64)
		}
	}) && c.len() == max
}

/// A disabled cache (`max_entries == 0`) stores nothing and misses every key
/// ↔ `ImplProofs.insert-zero` / `get-disabled`.
#[quickcheck]
fn cache_disabled_stores_nothing(key: String, v: u64) -> bool {
	let mut c = Cache::<String, u64>::new(0, 100);
	c.insert(key.clone(), 0, v);
	c.is_empty() && c.get(&key, 0).is_none()
}

/// `Cache::clear` empties the cache, so every key misses again ↔ `ImplProofs.get-empty`.
#[quickcheck]
fn cache_clear_empties(key: String, v: u64) -> bool {
	let mut c = Cache::<String, u64>::new(4, 100);
	c.insert(key.clone(), 0, v);
	c.clear();
	c.is_empty() && c.get(&key, 0).is_none()
}

/// One entry of the reference cache: `ImplProofs`'s `mk-entry` record
/// (`key`, `at`, `value`), fixed to `String` keys and `u64` values.
#[derive(Clone, Debug)]
struct RefEntry {
	key: String,
	at: u64,
	value: u64,
}

/// A naive transcription of the §14 list model (`Cache V = List (CacheEntry V)`
/// as a list of entries, oldest inserted first), kept as a `Vec`.  Test-only
/// reference for the differential property below; not part of the crate.
#[derive(Clone, Debug)]
struct RefCache {
	entries: Vec<RefEntry>, // oldest first
	max: usize,
	ttl: u64,
}

impl RefCache {
	/// `ImplProofs.get` via `find`/`fresh`: the first entry with this key;
	/// `Some(value)` iff `now ∸ at ≤ ttl` (truncated subtraction, as in Rust),
	/// else `None` — `get-after-insert` for the fresh case, `get-stale`/
	/// `get-miss` for the stale/absent cases.  Unlike the pure model, an
	/// expired entry is dropped, mirroring `Cache::get`: the drop only removes
	/// entries that would be misses anyway (`get-stale`), so `get` results
	/// still match the model, and it keeps this cache's `len` in sync with the
	/// Rust cache while the differential property probes both after every op.
	fn get(&mut self, key: &str, now: u64) -> Option<u64> {
		match self.entries.iter().position(|e| e.key == key) {
			None => None,
			Some(i) if now.saturating_sub(self.entries[i].at) <= self.ttl => {
				Some(self.entries[i].value)
			}
			Some(i) => {
				self.entries.remove(i);
				None
			}
		}
	}

	/// `ImplProofs.insert` = `evict max (remove k c ++ (mk-entry k t v ∷ []))`:
	/// drop any old entry for `k` (`remove`), append the new one at the tail
	/// (newest position), then drop the oldest (head) entries while over the
	/// bound (`evict`).  With `max == 0` the reference pushes and evicts
	/// everything, which `ImplProofs.insert-zero`/`evict-zero` show is
	/// observationally identical to the Rust early return: both hold nothing.
	fn insert(&mut self, key: &str, at: u64, value: u64) {
		self.entries.retain(|e| e.key != key);
		self.entries.push(RefEntry {
			key: key.to_string(),
			at,
			value,
		});
		while self.entries.len() > self.max {
			self.entries.remove(0);
		}
	}

	/// `ImplProofs`'s `[]`: every entry dropped.
	fn clear(&mut self) {
		self.entries.clear();
	}

	/// `ImplProofs.length`.
	fn len(&self) -> usize {
		self.entries.len()
	}
}

/// Differential property: random op sequences run against both the real
/// `Cache` and the naive reference transcription of the §14 model above,
/// comparing observable behaviour after every operation.  The Agda backing is
/// §14 as a whole — `get-miss`/`get-after-insert`/`get-stale` (get results),
/// `length-bounded`/`evict-head`/`find-insert`/`find-remove` (order, bound,
/// replacement) — conjoined over the op sequence, so this is a
/// cross-implementation equivalence check, not a new semantic claim.  The
/// `hits`/`misses` counters are not model semantics (the integration tests
/// observe them over HTTP), so they are not compared.
///
/// Protocol: each `Insert` sets `now = at` (random `at` values naturally
/// exercise a backwards clock, where `now ∸ at` saturates to 0); `Clear`
/// leaves `now` alone.  After each op, first compare `len` — before probing,
/// while both caches still hold identical entries, since the previous round's
/// probes dropped expired entries identically — then probe every pool key
/// plus one never-inserted ghost key, which also keeps both caches in sync.
#[quickcheck]
fn cache_matches_reference_model(max: u8, ttl: u32, ops: ArbCacheOps) -> bool {
	let max = (max % 12) as usize;
	let ttl = (ttl % 50) as u64;
	let mut cache = Cache::<String, u64>::new(max, ttl);
	let mut reference = RefCache {
		entries: Vec::new(),
		max,
		ttl,
	};
	let mut now: u64 = 0;
	for op in &ops.0 {
		match op {
			CacheOp::Insert { key, at, value } => {
				cache.insert(key.clone(), *at, *value);
				reference.insert(key, *at, *value);
				now = *at;
			}
			CacheOp::Clear => {
				cache.clear();
				reference.clear();
			}
		}
		if cache.len() != reference.len() {
			return false;
		}
		let keys = (0..8)
			.map(|i| format!("k{i}"))
			.chain(std::iter::once(String::from("ghost")));
		for key in keys {
			if cache.get(&key, now) != reference.get(&key, now) {
				return false;
			}
		}
	}
	true
}
