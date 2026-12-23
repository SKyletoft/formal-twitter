//! Unit tests and QuickCheck properties for the shared fixtures of
//! `tests/common/mod.rs`: **the fixture produces the modelled world**.
//!
//! The fixtures build users, follow edges and posts of each visibility
//! level through the production [`Command`]s and [`step`], so what they
//! leave behind is exactly what the spec's `Step` constructors prescribe.
//! Each property here drives a fixture over generated input and compares
//! the stored state — through the production [`World`] accessors, plus raw
//! reads for the two relations the accessors cannot enumerate (accounts
//! and follow edges) — against a model written straight from the
//! `Step` constructors of `spec/Twitter.agda` (`new-post`, `new-reply`,
//! `follow-user`, `unfollow-user`, `like-post`, `unlike-post`,
//! `delete-post`, `create-account`, `login`), never from the
//! implementation.
//!
//! Every property names the theorem of `backend/ImplProofs.agda` that
//! proves the same equation: the single-step ones are section 8.6, the
//! accessor laws are section 7.4, the schema invariants are section 2, and
//! the restart/re-seed properties are section 1 (`boot-preserves-data`,
//! `boot-db-idem`).  The
//! fixture layer adds no new spec facts: it composes those equations.  The
//! one fact it needs that is not an instance of them — a reply to a
//! `followers-only` parent is `followers-only` whatever the replier's
//! default — is section 21.1, and the one direct write, the
//! `followers-only` default flip, is a pre-state fixture no `Step` produces
//! (`create-account` always stores `everyone`, `spec/Twitter.agda:470-483`),
//! the same convention as `make_followers_only` in `src/step.rs:588`.
//!
//! Ids are numbered from one: `AUTOINCREMENT` starts at one, so on a fresh
//! database the first [`Fixture::post`] gets id 1 and the first
//! [`Fixture::login`] issues session 1 — the model's `next_pid`/`next_sid`
//! mirror the stored ids one-for-one.

mod common;

use std::collections::{BTreeMap, BTreeSet};

use diesel::QueryableByName;
use diesel::prelude::*;
use diesel::sql_query;
use diesel::sql_types::{Integer, Text};
use quickcheck::{Arbitrary, Gen, quickcheck};

use common::{Fixture, open_db, seed_private_account};
use formal_twitter::db::connect;
use formal_twitter::world::{Account, Post, PostStatus, SessionStatus, Visibility};

// ---------------------------------------------------------------------------
// Raw reads of the two relations the `World` accessors cannot enumerate
// ---------------------------------------------------------------------------

#[derive(QueryableByName)]
struct AccRow {
	#[diesel(sql_type = Text)]
	username: String,
	#[diesel(sql_type = Text)]
	password: String,
	#[diesel(sql_type = Integer)]
	default_visibility: i32,
}

#[derive(QueryableByName)]
struct FolRow {
	#[diesel(sql_type = Text)]
	follower: String,
	#[diesel(sql_type = Text)]
	followee: String,
}

/// Every stored account, as `(username, (password, default-visibility))` —
/// the `account-at` law of section 7.4 reads one name at a time; this pins
/// that no account exists outside the model.
fn stored_accounts(conn: &mut SqliteConnection) -> BTreeMap<String, (String, i32)> {
	let rows: Vec<AccRow> =
		sql_query("SELECT username, password, default_visibility FROM accounts ORDER BY username")
			.load(conn)
			.expect("accounts are readable");
	rows.into_iter()
		.map(|row| (row.username, (row.password, row.default_visibility)))
		.collect()
}

/// Every stored follow edge, as a set — the `World.follows` law of section
/// 7.6 answers one pair at a time; this pins that no edge exists outside the
/// model.
fn stored_follows(conn: &mut SqliteConnection) -> BTreeSet<(String, String)> {
	let rows: Vec<FolRow> =
		sql_query("SELECT follower, followee FROM follows ORDER BY follower, followee")
			.load(conn)
			.expect("follows are readable");
	rows.into_iter()
		.map(|row| (row.follower, row.followee))
		.collect()
}

// ---------------------------------------------------------------------------
// The model of the `Step` constructors the fixture drives
// ---------------------------------------------------------------------------

/// A modelled post: every field of the spec's `Post`, with the like set and
/// the newest-first reply list the accessors derive.
#[derive(Clone, Debug)]
struct FPost {
	author: String,
	text: String,
	visibility: Visibility,
	status: PostStatus,
	likes: BTreeSet<String>,
	replies: Vec<i32>,
	parent: Option<i32>,
}

/// The modelled world of a fixture script: accounts, sessions, posts,
/// follow edges and the timeline, with the id counters the schema's
/// `AUTOINCREMENT` hands out from one.  The fixture never revokes a session
/// and never deletes an account, so a session is its active user.
#[derive(Clone, Debug, Default)]
struct FModel {
	accounts: BTreeMap<String, (String, Visibility)>,
	sessions: BTreeMap<i32, String>,
	posts: BTreeMap<i32, FPost>,
	follows: BTreeSet<(String, String)>,
	timeline: Vec<i32>,
	next_pid: i32,
	next_sid: i32,
}

impl FModel {
	fn new() -> Self {
		Self {
			next_pid: 1,
			next_sid: 1,
			..Self::default()
		}
	}

	/// The session's user: every session the fixture issues is active.
	fn session_user(&self, sid: i32) -> Option<&str> {
		self.sessions.get(&sid).map(String::as_str)
	}

	/// `can-read-post` (`spec/Twitter.agda:285-340`): a live post,
	/// `everyone` visible or `followers-only` with the session's user
	/// following the author — no author exemption.  Proof: `t-can-read-post?`.
	fn can_read(&self, sid: i32, pid: i32) -> bool {
		let Some(user) = self.session_user(sid) else {
			return false;
		};
		let Some(post) = self.posts.get(&pid) else {
			return false;
		};
		post.status == PostStatus::Live
			&& (post.visibility == Visibility::Everyone
				|| self
					.follows
					.contains(&(user.to_string(), post.author.clone())))
	}

	/// `create-account` / the pre-state flip: the stored account is
	/// `account password default-visibility`.  Proof: `t-register-fresh`
	/// (the `everyone` default), section 2 for the flag's shape.
	fn register(&mut self, name: &str, password: &str, visibility: Visibility) {
		self.accounts
			.insert(name.to_string(), (password.to_string(), visibility));
	}

	/// `login`: a fresh session id, active for the user.
	/// Proof: `t-login-success`.
	fn login(&mut self, name: &str) -> i32 {
		let sid = self.next_sid;
		self.next_sid += 1;
		self.sessions.insert(sid, name.to_string());
		sid
	}

	/// `follow-user` / `unfollow-user`: one edge of the relation, as a set.
	/// Proofs: `t-follow`, `t-unfollow`.
	fn follow(&mut self, sid: i32, followee: &str) {
		let user = self
			.session_user(sid)
			.expect("the session is valid")
			.to_string();
		self.follows.insert((user, followee.to_string()));
	}

	fn unfollow(&mut self, sid: i32, followee: &str) {
		let user = self
			.session_user(sid)
			.expect("the session is valid")
			.to_string();
		self.follows.remove(&(user, followee.to_string()));
	}

	/// `publish`: the post takes `new-post`'s visibility for a top-level post
	/// (the author's default) or `new-reply`'s for a reply (the parent's rule,
	/// `t-reply-vis`), lands at the head of the timeline, and its id is issued.
	/// Proofs: `t-publish-post`, `t-publish-reply`.
	fn publish(&mut self, sid: i32, text: &str, parent: Option<i32>) -> i32 {
		let user = self
			.session_user(sid)
			.expect("the session is valid")
			.to_string();
		let default = self
			.accounts
			.get(&user)
			.map(|(_, vis)| *vis)
			.expect("the account exists");
		let visibility = match parent {
			None => default,
			Some(ppid) => match self
				.posts
				.get(&ppid)
				.expect("the parent is readable")
				.visibility
			{
				Visibility::Everyone => default,
				Visibility::FollowersOnly => Visibility::FollowersOnly,
			},
		};
		let pid = self.next_pid;
		self.next_pid += 1;
		self.posts.insert(
			pid,
			FPost {
				author: user,
				text: text.to_string(),
				visibility,
				status: PostStatus::Live,
				likes: BTreeSet::new(),
				replies: Vec::new(),
				parent,
			},
		);
		self.timeline.insert(0, pid);
		if let Some(ppid) = parent {
			self.posts
				.get_mut(&ppid)
				.expect("the parent exists")
				.replies
				.insert(0, pid);
		}
		pid
	}

	/// `like-post` / `unlike-post`: the like set gains or loses the session's
	/// user, as a set.  Proofs: `t-like`, `t-unlike`.
	fn like(&mut self, sid: i32, pid: i32) {
		let user = self
			.session_user(sid)
			.expect("the session is valid")
			.to_string();
		self.posts
			.get_mut(&pid)
			.expect("the post is readable")
			.likes
			.insert(user);
	}

	fn unlike(&mut self, sid: i32, pid: i32) {
		let user = self
			.session_user(sid)
			.expect("the session is valid")
			.to_string();
		self.posts
			.get_mut(&pid)
			.expect("the post is readable")
			.likes
			.remove(&user);
	}

	/// `delete-post`: the author's post becomes a tombstone; the row and its
	/// timeline entry stay.  Proof: `t-delete`.
	fn delete(&mut self, sid: i32, pid: i32) {
		let user = self
			.session_user(sid)
			.expect("the session is valid")
			.to_string();
		let post = self.posts.get_mut(&pid).expect("the post exists");
		assert_eq!(post.author, user, "only the author deletes its own post");
		post.status = PostStatus::Deleted;
	}

	/// The stored post the accessors must answer for `pid`.
	fn stored_post(&self, pid: i32) -> Post {
		let post = &self.posts[&pid];
		Post {
			author: post.author.clone(),
			text: post.text.clone(),
			visibility: post.visibility,
			status: post.status,
			likes: post.likes.iter().cloned().collect(),
			replies: post.replies.clone(),
			parent: post.parent,
		}
	}
}

/// Compare the fixture's stored world against the model: the two relations
/// the accessors cannot enumerate raw-read in full, and everything else
/// through the production accessors — `account-at`, `session-at`, `post-at`
/// (likes ascending, replies newest first), `follows`, `newest-first`, and
/// both used-id lists.  Proofs: the section 7.4 accessor laws, composed with
/// the section 8.6 step equations the script ran.
fn check_world(f: &mut Fixture<'_>, model: &FModel, names: &[&str]) -> Result<(), String> {
	let stored = stored_accounts(f.conn());
	let modelled: BTreeMap<String, (String, i32)> = model
		.accounts
		.iter()
		.map(|(u, (p, v))| (u.clone(), (p.clone(), *v as i32)))
		.collect();
	if stored != modelled {
		return Err(format!(
			"accounts disagree:\nstored {stored:?}\nmodel {modelled:?}"
		));
	}
	let stored_fols = stored_follows(f.conn());
	if stored_fols != model.follows {
		return Err(format!(
			"follow edges disagree:\nstored {stored_fols:?}\nmodel {:?}",
			model.follows
		));
	}
	let mut world = f.world();
	let post_ids: Vec<i32> = model.posts.keys().copied().collect();
	if world.used_post_ids() != post_ids {
		return Err(format!(
			"used post ids disagree: stored {:?}, model {post_ids:?}",
			world.used_post_ids()
		));
	}
	let session_ids: Vec<i32> = model.sessions.keys().copied().collect();
	if world.used_session_ids() != session_ids {
		return Err(format!(
			"used session ids disagree: stored {:?}, model {session_ids:?}",
			world.used_session_ids()
		));
	}
	for (pid, expected) in model
		.posts
		.keys()
		.map(|pid| (*pid, model.stored_post(*pid)))
	{
		match world.post_at(pid) {
			Some(stored) if stored == expected => {}
			other => {
				return Err(format!(
					"post {pid} disagrees:\nstored {other:?}\nmodel {expected:?}"
				));
			}
		}
	}
	for (sid, user) in &model.sessions {
		match world.session_at(*sid) {
			SessionStatus::Active(stored) if &stored == user => {}
			other => {
				return Err(format!(
					"session {sid} disagrees: stored {other:?}, model active {user}"
				));
			}
		}
	}
	for (name, (password, visibility)) in &model.accounts {
		let expected = Account {
			password: password.clone(),
			default_visibility: *visibility,
		};
		match world.account_at(name) {
			Some(stored) if stored == expected => {}
			other => {
				return Err(format!(
					"account {name} disagrees:\nstored {other:?}\nmodel {expected:?}"
				));
			}
		}
	}
	for follower in names {
		for followee in names {
			let expected = model
				.follows
				.contains(&((*follower).to_string(), (*followee).to_string()));
			if world.follows(follower, followee) != expected {
				return Err(format!(
					"follows {follower} {followee}: stored {}, model {expected}",
					world.follows(follower, followee)
				));
			}
		}
	}
	if world.newest_first() != model.timeline {
		return Err(format!(
			"timeline disagrees: stored {:?}, model {:?}",
			world.newest_first(),
			model.timeline
		));
	}
	Ok(())
}

// ---------------------------------------------------------------------------
// The properties
// ---------------------------------------------------------------------------

quickcheck! {
	/// The fixture's users are the modelled accounts: every registered name
	/// stores `account password everyone` (`create-account`), and no account
	/// exists outside the script — a duplicate name would answer
	/// `signup-failed`, so the script's repeats are skipped, exactly as the
	/// fixture's `user` refuses a held name.
	/// Proof: `t-register-fresh`, `t-register-duplicate`, section 8.6.
	fn prop_fixture_users_store_the_modelled_accounts(users: Vec<(u8, u8)>) -> bool {
		let (_db, mut conn) = open_db("fixtures-users");
		let mut f = Fixture::new(&mut conn);
		let mut model = FModel::new();
		for (n, p) in &users {
			let name = format!("user{n}");
			let password = format!("pw{p}");
			if model.accounts.contains_key(&name) {
				continue;
			}
			f.user(&name, &password);
			model.register(&name, &password, Visibility::Everyone);
		}
		let names: Vec<&str> = model.accounts.keys().map(String::as_str).collect();
		check_world(&mut f, &model, &names).unwrap_or_else(|e| panic!("{e}"));
		true
	}

	/// A post of the fixture's private pre-state is `followers-only`: the
	/// `private_user` default flip is the pre-state no `Step` produces, and
	/// every post the session publishes takes that default (`new-post`).
	/// Proof: `t-publish-post` with the `followers-only` default, section
	/// 8.6.
	fn prop_fixture_private_user_posts_are_followers_only(texts: Vec<u8>) -> bool {
		let (_db, mut conn) = open_db("fixtures-private");
		let mut f = Fixture::new(&mut conn);
		f.private_user("carol", "pw0");
		let mut model = FModel::new();
		model.register("carol", "pw0", Visibility::FollowersOnly);
		let sid = f.login("carol", "pw0");
		model.login("carol");
		let mut pids = Vec::new();
		for t in &texts {
			let text = format!("txt{t}");
			let pid = f.post(sid, &text);
			model.publish(sid, &text, None);
			pids.push(pid);
		}
		check_world(&mut f, &model, &["carol"]).unwrap_or_else(|e| panic!("{e}"));
		let mut world = f.world();
		assert_eq!(
			world.newest_first(),
			pids.iter().rev().copied().collect::<Vec<_>>(),
			"the newest post heads the timeline"
		);
		true
	}

	/// One helper, both visibility levels: a post takes the author's default
	/// visibility (`new-post`) — `everyone` from a `user`, `followers-only`
	/// from a `private_user` — and lands live at the head of the timeline.
	/// Proof: `t-publish-post`, section 8.6.
	fn prop_fixture_post_visibility_is_the_author_default(script: Vec<(bool, u8)>) -> bool {
		let (_db, mut conn) = open_db("fixtures-default");
		let mut f = Fixture::new(&mut conn);
		f.user("alice", "pw-alice");
		f.private_user("carol", "pw-carol");
		let mut model = FModel::new();
		model.register("alice", "pw-alice", Visibility::Everyone);
		model.register("carol", "pw-carol", Visibility::FollowersOnly);
		let alice = f.login("alice", "pw-alice");
		let carol = f.login("carol", "pw-carol");
		model.login("alice");
		model.login("carol");
		for (is_private, t) in &script {
			let text = format!("txt{t}");
			let sid = if *is_private { carol } else { alice };
			f.post(sid, &text);
			model.publish(sid, &text, None);
		}
		let mut world = f.world();
		for (pid, post) in model.posts.iter() {
			let stored = world.post_at(*pid).expect("the post is stored");
			assert_eq!(
				stored.visibility, post.visibility,
				"the post takes the author's default visibility"
			);
			assert_eq!(stored.status, PostStatus::Live);
			assert_eq!(stored.author, post.author);
			assert_eq!(stored.text, post.text);
		}
		check_world(&mut f, &model, &["alice", "carol"]).unwrap_or_else(|e| panic!("{e}"));
		true
	}

	/// A reply inherits the parent's visibility (`new-reply`): a
	/// `followers-only` parent forces `followers-only` whatever the replier's
	/// default, an `everyone` parent passes the replier's default through
	/// (`t-reply-vis`).  The replier follows the author when the parent is
	/// private, so the reply is readable (`can-read-post`, no author
	/// exemption).
	/// Proofs: `t-publish-reply`, `t-reply-vis`, section 8.6, and
	/// `fx-reply-private-parent`, section 21.1.
	fn prop_fixture_reply_inherits_the_parent_visibility(parent_private: bool, replier_private: bool, t: u8) -> bool {
		let (_db, mut conn) = open_db("fixtures-reply");
		let mut f = Fixture::new(&mut conn);
		if parent_private {
			f.private_user("author", "pw-a");
		} else {
			f.user("author", "pw-a");
		}
		if replier_private {
			f.private_user("replier", "pw-r");
		} else {
			f.user("replier", "pw-r");
		}
		let mut model = FModel::new();
		model.register(
			"author",
			"pw-a",
			if parent_private { Visibility::FollowersOnly } else { Visibility::Everyone },
		);
		model.register(
			"replier",
			"pw-r",
			if replier_private { Visibility::FollowersOnly } else { Visibility::Everyone },
		);
		let author = f.login("author", "pw-a");
		let replier = f.login("replier", "pw-r");
		model.login("author");
		model.login("replier");
		let ppid = f.post(author, "parent");
		model.publish(author, "parent", None);
		if parent_private {
			f.follow(replier, "author");
			model.follow(replier, "author");
		}
		let text = format!("answer{t}");
		let rid = f.reply(replier, &text, ppid);
		model.publish(replier, &text, Some(ppid));
		let expected = if parent_private || replier_private {
			Visibility::FollowersOnly
		} else {
			Visibility::Everyone
		};
		let mut world = f.world();
		let reply = world.post_at(rid).expect("the reply is stored");
		assert_eq!(reply.visibility, expected, "the reply takes `t-reply-vis` of the parent");
		assert_eq!(reply.parent, Some(ppid));
		assert_eq!(world.post_at(ppid).expect("the parent is stored").replies, vec![rid]);
		check_world(&mut f, &model, &["author", "replier"]).unwrap_or_else(|e| panic!("{e}"));
		true
	}

	/// The follow edges are the model's edge set: every `follow` adds one
	/// edge and every `unfollow` removes one, as a set (`add-follower`,
	/// `remove-follower`, idempotent in both directions), and no edge exists
	/// outside the script.  Self-follow is an edge like any other — the spec
	/// has no premise against it.
	/// Proofs: `t-follow`, `t-unfollow`, section 8.6; section 7.6.
	fn prop_fixture_follow_edges_match_the_model(edges: Vec<(bool, u8)>) -> bool {
		let (_db, mut conn) = open_db("fixtures-follows");
		let mut f = Fixture::new(&mut conn);
		f.user("alice", "pw-a");
		f.user("bob", "pw-b");
		let mut model = FModel::new();
		model.register("alice", "pw-a", Visibility::Everyone);
		model.register("bob", "pw-b", Visibility::Everyone);
		let alice = f.login("alice", "pw-a");
		let _bob = f.login("bob", "pw-b");
		model.login("alice");
		model.login("bob");
		for (is_follow, target) in &edges {
			let followee = if *target == 0 { "alice" } else { "bob" };
			if *is_follow {
				f.follow(alice, followee);
				model.follow(alice, followee);
			} else {
				f.unfollow(alice, followee);
				model.unfollow(alice, followee);
			}
		}
		check_world(&mut f, &model, &["alice", "bob"]).unwrap_or_else(|e| panic!("{e}"));
		true
	}

	/// The whole fixture over a random script: register and log in the cast
	/// (one `private_user` among them), then follow, post, reply, like,
	/// unlike and delete over generated operations — every one of them
	/// through the fixture helpers, and every stored table compared against
	/// the model at the end.  An operation the model knows the fixture would
	/// refuse (an unreadable parent, a post that is not the session's own) is
	/// skipped on both sides, so the fixture's assertions and the model stay
	/// in lockstep.
	/// Proofs: the section 8.6 equations of every operation (`t-register-fresh`,
	/// `t-login-success`, `t-follow`, `t-unfollow`, `t-publish-post`,
	/// `t-publish-reply`, `t-reply-vis`, `t-like`, `t-unlike`, `t-delete`),
	/// composed with the section 7.4 accessor laws.
	fn prop_fixture_produces_the_modelled_world(script: FScript) -> bool {
		let (_db, mut conn) = open_db("fixtures-world");
		let mut f = Fixture::new(&mut conn);
		let names = ["alice", "bob", "carol"];
		f.user("alice", "pw-alice");
		f.user("bob", "pw-bob");
		f.private_user("carol", "pw-carol");
		let mut model = FModel::new();
		model.register("alice", "pw-alice", Visibility::Everyone);
		model.register("bob", "pw-bob", Visibility::Everyone);
		model.register("carol", "pw-carol", Visibility::FollowersOnly);
		let sids: Vec<i32> = names
			.iter()
			.map(|name| f.login(name, &format!("pw-{name}")))
			.collect();
		for name in &names {
			model.login(name);
		}
		for op in &script.ops {
			apply_op(&mut f, &mut model, op, &sids, &names);
		}
		check_world(&mut f, &model, &names).unwrap_or_else(|e| panic!("{e}"));
		true
	}
}

/// One fixture operation over the cast.  The session indices name the three
/// logged-in users, the target indices name the cast; the post ids are
/// resolved against the model at apply time (an operation the model knows
/// the fixture would refuse is skipped, so both sides stay in lockstep).
#[derive(Clone, Debug)]
enum FOp {
	Follow(usize, usize),
	Unfollow(usize, usize),
	Post(usize, u8),
	Reply(usize, u8, i32),
	Like(usize, i32),
	Unlike(usize, i32),
	Delete(usize, i32),
}

/// A generated post id: half the time a plausible one in the range the
/// script could have reached, half the time one the store never issued.
fn gen_pid(g: &mut Gen) -> i32 {
	if i64::arbitrary(g).rem_euclid(2) == 0 {
		(usize::arbitrary(g) % 12) as i32 + 1
	} else {
		9999
	}
}

impl Arbitrary for FOp {
	fn arbitrary(g: &mut Gen) -> Self {
		let sid = usize::arbitrary(g) % 3;
		match usize::arbitrary(g) % 7 {
			0 => FOp::Follow(sid, usize::arbitrary(g) % 3),
			1 => FOp::Unfollow(sid, usize::arbitrary(g) % 3),
			2 => FOp::Post(sid, (usize::arbitrary(g) % 6) as u8),
			3 => FOp::Reply(sid, (usize::arbitrary(g) % 6) as u8, gen_pid(g)),
			4 => FOp::Like(sid, gen_pid(g)),
			5 => FOp::Unlike(sid, gen_pid(g)),
			_ => FOp::Delete(sid, gen_pid(g)),
		}
	}
}

#[derive(Clone, Debug)]
struct FScript {
	ops: Vec<FOp>,
}

impl Arbitrary for FScript {
	fn arbitrary(g: &mut Gen) -> Self {
		FScript {
			ops: (0..usize::arbitrary(g) % 14)
				.map(|_| FOp::arbitrary(g))
				.collect(),
		}
	}
}

/// Run one operation through the fixture and the model in lockstep.  The
/// fixture helpers assert their own success, so the operations that could
/// fail are the ones the model refuses first: a reply or a like of an
/// unreadable post (`failed-reply`, `failed-like-post`), a delete of a post
/// that is not the session's own (`failed-delete-not-author`).
fn apply_op(f: &mut Fixture<'_>, model: &mut FModel, op: &FOp, sids: &[i32], names: &[&str]) {
	match op {
		FOp::Follow(s, t) => {
			f.follow(sids[*s], names[*t]);
			model.follow(sids[*s], names[*t]);
		}
		FOp::Unfollow(s, t) => {
			f.unfollow(sids[*s], names[*t]);
			model.unfollow(sids[*s], names[*t]);
		}
		FOp::Post(s, t) => {
			let text = format!("txt{t}");
			f.post(sids[*s], &text);
			model.publish(sids[*s], &text, None);
		}
		FOp::Reply(s, t, ppid) => {
			if !model.can_read(sids[*s], *ppid) {
				return;
			}
			let text = format!("txt{t}");
			f.reply(sids[*s], &text, *ppid);
			model.publish(sids[*s], &text, Some(*ppid));
		}
		FOp::Like(s, pid) => {
			if !model.can_read(sids[*s], *pid) {
				return;
			}
			f.like(sids[*s], *pid);
			model.like(sids[*s], *pid);
		}
		FOp::Unlike(s, pid) => {
			if !model.can_read(sids[*s], *pid) {
				return;
			}
			f.unlike(sids[*s], *pid);
			model.unlike(sids[*s], *pid);
		}
		FOp::Delete(s, pid) => {
			let user = model.session_user(sids[*s]).expect("the session is valid");
			match model.posts.get(pid) {
				Some(post) if post.author == user && post.status == PostStatus::Live => {
					f.delete(sids[*s], *pid);
					model.delete(sids[*s], *pid);
				}
				_ => {}
			}
		}
	}
}

// ---------------------------------------------------------------------------
// Unit tests: the fixture, end to end
// ---------------------------------------------------------------------------

/// The fixture opens (and migrates) a fresh file, hands out ids from one in
/// call order, and its rows live in the file: reopening the same path
/// applies nothing new and preserves every row — the reentrancy the loop
/// requires (`src/db.rs:1-11`).
/// Proof: `boot-preserves-data`, `boot-db-idem`, section 1;
/// `t-register-fresh`, `t-login-success`, `t-publish-post`, section 8.6.
#[test]
fn fixture_open_migrates_and_persists() {
	let (db, mut conn) = open_db("fixtures-persist");
	let sid;
	let pid;
	{
		let mut f = Fixture::new(&mut conn);
		f.user("alice", "pw");
		sid = f.login("alice", "pw");
		pid = f.post(sid, "hello");
		assert_eq!(
			(sid, pid),
			(1, 1),
			"ids are handed out from one, in call order"
		);
	}
	drop(conn);
	let mut conn2 = connect(&db.path).expect("the file reopens");
	let mut f = Fixture::new(&mut conn2);
	let mut world = f.world();
	assert_eq!(
		world.account_at("alice"),
		Some(Account {
			password: "pw".to_string(),
			default_visibility: Visibility::Everyone,
		})
	);
	assert_eq!(
		world.session_at(1),
		SessionStatus::Active("alice".to_string())
	);
	assert_eq!(world.post_at(1).map(|p| p.text), Some("hello".to_string()));
}

/// The `followers-only` seed is idempotent: a reopened database re-seeds to
/// the same state — the register half answers `signup-failed` and stores
/// nothing (`failed-create-account`), and the flip sets the same value
/// again — so the restart paths of the flow tests can re-run it freely.
/// Proof: `t-register-duplicate`, section 8.6; section 2 for the flag's
/// shape; the pre-state convention of `src/step.rs:588`.
#[test]
fn fixture_private_user_seed_is_idempotent() {
	let (db, mut conn) = open_db("fixtures-reseed");
	{
		let mut f = Fixture::new(&mut conn);
		f.private_user("carol", "pw0");
	}
	drop(conn);
	let mut conn2 = connect(&db.path).expect("the file reopens");
	let mut f = Fixture::new(&mut conn2);
	f.private_user("carol", "pw0");
	let mut world = f.world();
	assert_eq!(
		world.account_at("carol"),
		Some(Account {
			password: "pw0".to_string(),
			default_visibility: Visibility::FollowersOnly,
		})
	);
	assert!(
		world.used_session_ids().is_empty(),
		"the seed writes no session"
	);
	assert!(world.used_post_ids().is_empty(), "the seed writes no post");
}

/// The seed will not rewrite an account it did not create: the register half
/// answers `signup-failed` on a held name (`t-register-duplicate`, §8.6), and
/// the flip is only a no-op for the password it seeded with — a name held
/// under *another* password panics instead of silently taking it over.
/// Proof: `t-register-duplicate`, section 8.6; section 2 for the stored
/// account's shape.
#[test]
#[should_panic(expected = "held under another password")]
fn fixture_private_user_seed_refuses_a_held_name_under_another_password() {
	let (_db, mut conn) = open_db("fixtures-reseed-mismatch");
	Fixture::new(&mut conn).user("carol", "pw0");
	seed_private_account(&mut conn, "carol", "pw1");
}

/// The fixture's intended shape, end to end: two users of each visibility
/// level, a follow edge, a post of each level from one helper, and a reply
/// to each — the reply to the `everyone` parent takes the replier's default,
/// the reply to the `followers-only` parent is forced to `followers-only`
/// (`new-reply`), and the timeline is the publication order, newest first.
/// Proofs: `t-register-fresh`, `t-login-success`, `t-follow`,
/// `t-publish-post`, `t-publish-reply`, `t-reply-vis`, section 8.6.
#[test]
fn fixture_builds_users_follows_and_posts_of_each_level() {
	let (_db, mut conn) = open_db("fixtures-hand");
	let mut f = Fixture::new(&mut conn);
	f.user("alice", "pw-a");
	f.private_user("carol", "pw-c");
	let alice = f.login("alice", "pw-a");
	let carol = f.login("carol", "pw-c");
	let public = f.post(alice, "public");
	let private = f.post(carol, "private");
	f.follow(alice, "carol");
	// alice follows carol, so she can read her private post; the reply to the
	// private parent is forced to `followers-only` whatever alice's default.
	let reply_public = f.reply(alice, "on-public", public);
	let reply_private = f.reply(alice, "on-private", private);
	let mut world = f.world();
	assert_eq!(
		world.post_at(public).expect("the post").visibility,
		Visibility::Everyone
	);
	assert_eq!(
		world.post_at(private).expect("the post").visibility,
		Visibility::FollowersOnly
	);
	assert_eq!(
		world.post_at(reply_public).expect("the reply").visibility,
		Visibility::Everyone,
		"an `everyone` parent passes the replier's default through"
	);
	assert_eq!(
		world.post_at(reply_private).expect("the reply").visibility,
		Visibility::FollowersOnly,
		"a `followers-only` parent forces `followers-only`"
	);
	assert_eq!(
		world.post_at(public).expect("the post").replies,
		vec![reply_public]
	);
	assert_eq!(
		world.post_at(private).expect("the post").replies,
		vec![reply_private]
	);
	assert!(world.follows("alice", "carol"));
	assert!(
		!world.follows("carol", "alice"),
		"the spec has no reciprocal edge"
	);
	assert_eq!(
		world.newest_first(),
		vec![reply_private, reply_public, private, public],
		"the timeline is the publication order, newest first"
	);
}
