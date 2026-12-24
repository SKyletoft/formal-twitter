//! QuickCheck properties for the `Step` transitions of
//! [`formal_twitter::step`].
//!
//! Each property drives a random sequence of commands through `step` and an
//! in-test model of `spec/Twitter.agda` in lockstep, then compares the
//! outcomes and the final stored state. The model is written straight from
//! the spec's `Step` constructors (not from the implementation), and every
//! property names the theorems of `backend/ImplProofs.agda` section 8 that
//! prove the same equations.
//!
//! Ids are numbered from one: `AUTOINCREMENT` starts at one, so the model's
//! `next_pid`/`next_sid` mirror the stored ids one-for-one.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};

use diesel::QueryableByName;
use diesel::prelude::*;
use diesel::sql_query;
use diesel::sql_types::{Integer, Nullable, Text};
use diesel::sqlite::SqliteConnection;
use quickcheck::{Arbitrary, Gen, quickcheck};

use formal_twitter::db::connect;
use formal_twitter::step::{Command, Outcome, step};
use formal_twitter::world::{PostStatus, Visibility};

/// A database file that removes itself (and its WAL sidecars) on drop.
/// Integration tests are separate crates and cannot see the crate's
/// `#[cfg(test)]` `testutil::TempDb`, so this is a deliberate copy.
struct TempDb {
	path: PathBuf,
}

impl TempDb {
	fn new(tag: &str) -> Self {
		static COUNTER: AtomicUsize = AtomicUsize::new(0);
		let n = COUNTER.fetch_add(1, Ordering::SeqCst);
		let path = std::env::temp_dir().join(format!(
			"formal-twitter-step-qc-{tag}-{}-{n}.sqlite3",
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

// ---------------------------------------------------------------------------
// The model of `spec/Twitter.agda`, written from the `Step` constructors
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
struct MPost {
	author: String,
	text: String,
	visibility: Visibility,
	status: PostStatus,
	likes: BTreeSet<String>,
	replies: Vec<i32>,
	parent: Option<i32>,
}

#[derive(Clone, Debug, Default)]
struct MWorld {
	accounts: BTreeMap<String, (String, Visibility)>,
	posts: BTreeMap<i32, MPost>,
	sessions: BTreeMap<i32, (String, bool)>,
	follows: BTreeSet<(String, String)>,
	timeline: Vec<i32>,
	next_pid: i32,
	next_sid: i32,
}

impl MWorld {
	fn new() -> Self {
		Self {
			next_pid: 1,
			next_sid: 1,
			..Self::default()
		}
	}

	/// `can-have-valid-session`: the session is active and its user has an
	/// account.
	fn session_user(&self, sid: i32) -> Option<String> {
		match self.sessions.get(&sid) {
			Some((user, false)) => Some(user.clone()),
			_ => None,
		}
	}

	/// `can-read-post`: a valid session, a live post, and either `everyone`
	/// visibility or `followers-only` with the session's user following the
	/// author (no author exemption).
	fn can_read(&self, sid: i32, pid: i32) -> bool {
		let Some(user) = self.session_user(sid) else {
			return false;
		};
		let Some(post) = self.posts.get(&pid) else {
			return false;
		};
		post.status == PostStatus::Live
			&& (post.visibility == Visibility::Everyone
				|| self.follows.contains(&(user, post.author.clone())))
	}

	fn is_public(&self, pid: i32) -> bool {
		self.posts.get(&pid).is_some_and(|post| {
			post.visibility == Visibility::Everyone && post.status == PostStatus::Live
		})
	}

	/// `create-account` / `failed-create-account`.
	fn register(&mut self, username: &str, password: &str) -> Outcome {
		if self.accounts.contains_key(username) {
			return Outcome::SignupFailed;
		}
		self.accounts.insert(
			username.to_string(),
			(password.to_string(), Visibility::Everyone),
		);
		Outcome::Success
	}

	/// `login` / `failed-login-1` / `failed-login-2`.
	fn authenticate(&mut self, username: &str, password: &str) -> Outcome {
		match self.accounts.get(username) {
			None => Outcome::LoginFailed,
			Some((stored, _)) if stored != password => Outcome::LoginFailed,
			Some(_) => {
				let sid = self.next_sid;
				self.next_sid += 1;
				self.sessions.insert(sid, (username.to_string(), false));
				Outcome::IssuedSession(sid)
			}
		}
	}

	/// `logout` / `failed-access`.
	fn revoke(&mut self, sid: i32) -> Outcome {
		match self.sessions.get_mut(&sid) {
			Some((_, false)) => {
				self.sessions.get_mut(&sid).unwrap().1 = true;
				Outcome::Success
			}
			_ => Outcome::Expired,
		}
	}

	/// `successful-post` / `successful-reply` / `failed-reply` /
	/// `failed-access`.
	fn publish(&mut self, sid: i32, text: &str, parent: Option<i32>) -> Outcome {
		let Some(user) = self.session_user(sid) else {
			return Outcome::Expired;
		};
		let default = match self.accounts.get(&user) {
			Some((_, vis)) => *vis,
			None => return Outcome::Expired,
		};
		let visibility = match parent {
			None => default,
			Some(ppid) => {
				if !self.can_read(sid, ppid) {
					return Outcome::Denied;
				}
				match self.posts.get(&ppid).unwrap().visibility {
					Visibility::Everyone => default,
					Visibility::FollowersOnly => Visibility::FollowersOnly,
				}
			}
		};
		let pid = self.next_pid;
		self.next_pid += 1;
		self.posts.insert(
			pid,
			MPost {
				author: user,
				text: text.to_string(),
				visibility,
				status: PostStatus::Live,
				likes: BTreeSet::new(),
				replies: vec![],
				parent,
			},
		);
		self.timeline.insert(0, pid);
		if let Some(ppid) = parent {
			self.posts.get_mut(&ppid).unwrap().replies.insert(0, pid);
		}
		Outcome::CreatedPost(pid)
	}

	/// `delete-post` / `failed-delete-*` / `failed-access`.
	fn delete(&mut self, sid: i32, pid: i32) -> Outcome {
		let Some(user) = self.session_user(sid) else {
			return Outcome::Expired;
		};
		match self.posts.get(&pid) {
			None => Outcome::Denied,
			Some(post) if post.author != user => Outcome::Denied,
			Some(_) => {
				self.posts.get_mut(&pid).unwrap().status = PostStatus::Deleted;
				Outcome::Success
			}
		}
	}

	/// `like-post` / `failed-like-post` / `failed-access`.
	fn like(&mut self, sid: i32, pid: i32) -> Outcome {
		let Some(user) = self.session_user(sid) else {
			return Outcome::Expired;
		};
		if !self.can_read(sid, pid) {
			return Outcome::Denied;
		}
		self.posts.get_mut(&pid).unwrap().likes.insert(user);
		Outcome::Success
	}

	/// `unlike-post` / `failed-unlike-post` / `failed-access`.
	fn unlike(&mut self, sid: i32, pid: i32) -> Outcome {
		let Some(user) = self.session_user(sid) else {
			return Outcome::Expired;
		};
		if !self.can_read(sid, pid) {
			return Outcome::Denied;
		}
		self.posts.get_mut(&pid).unwrap().likes.remove(&user);
		Outcome::Success
	}

	/// `follow-user` / `unfollow-user` / `failed-access`, plus the documented
	/// foreign-key deviation: an unregistered followee is `Denied`.
	fn follow(&mut self, sid: i32, followee: &str) -> Outcome {
		let Some(user) = self.session_user(sid) else {
			return Outcome::Expired;
		};
		if !self.accounts.contains_key(followee) {
			return Outcome::Denied;
		}
		self.follows.insert((user, followee.to_string()));
		Outcome::Success
	}

	fn unfollow(&mut self, sid: i32, followee: &str) -> Outcome {
		let Some(user) = self.session_user(sid) else {
			return Outcome::Expired;
		};
		self.follows.remove(&(user, followee.to_string()));
		Outcome::Success
	}

	/// `read-post-*` / `cant-read-post-*` / `failed-access`, plus the
	/// documented gap: an anonymous read of anything that is not public and
	/// live is `Denied`.
	fn read_post(&self, sid: Option<i32>, pid: i32) -> Outcome {
		let returned = |post: &MPost| Outcome::ReturnedPost {
			author: post.author.clone(),
			text: post.text.clone(),
			likes: post.likes.len(),
			replies: post.replies.clone(),
		};
		match sid {
			Some(sid) => {
				let Some(user) = self.session_user(sid) else {
					return Outcome::Expired;
				};
				match self.posts.get(&pid) {
					None => Outcome::Denied,
					Some(post) => {
						if post.status != PostStatus::Live
							|| (post.visibility == Visibility::FollowersOnly
								&& !self.follows.contains(&(user, post.author.clone())))
						{
							Outcome::Denied
						} else {
							returned(post)
						}
					}
				}
			}
			None => match self.posts.get(&pid) {
				Some(post)
					if post.visibility == Visibility::Everyone
						&& post.status == PostStatus::Live =>
				{
					returned(post)
				}
				_ => Outcome::Denied,
			},
		}
	}

	/// `get-personal-timeline` / `failed-access`: `take n` of the
	/// `follows-post-author` filter over the `can-read-post` filter of
	/// `newest-first`.
	fn personal_timeline(&self, sid: i32, n: usize) -> Outcome {
		let Some(user) = self.session_user(sid) else {
			return Outcome::Expired;
		};
		Outcome::ReturnedTimeline(
			self.timeline
				.iter()
				.copied()
				.filter(|pid| {
					self.can_read(sid, *pid)
						&& self.posts.get(pid).is_some_and(|post| {
							self.follows.contains(&(user.clone(), post.author.clone()))
						})
				})
				.take(n)
				.collect(),
		)
	}

	/// `get-private-global-timeline` / `get-public-global-timeline` /
	/// `failed-access`.
	fn global_timeline(&self, sid: Option<i32>, n: usize) -> Outcome {
		match sid {
			Some(sid) => {
				if self.session_user(sid).is_none() {
					return Outcome::Expired;
				}
				Outcome::ReturnedTimeline(
					self.timeline
						.iter()
						.copied()
						.filter(|pid| self.can_read(sid, *pid))
						.take(n)
						.collect(),
				)
			}
			None => Outcome::ReturnedTimeline(
				self.timeline
					.iter()
					.copied()
					.filter(|pid| self.is_public(*pid))
					.take(n)
					.collect(),
			),
		}
	}
}

// ---------------------------------------------------------------------------
// Driving both worlds in lockstep
// ---------------------------------------------------------------------------

/// A random command over a small cast. `sid`/`pid` are indices into the
/// sessions/posts created so far; a negative index, or one past the end,
/// resolves to the invalid id `9999` (an `unused` session / a missing post).
/// `u`/`f` index the cast names, `p`/`t`/`n` are small payloads.
#[derive(Clone, Debug)]
enum Cmd {
	Register(usize, usize),
	Authenticate(usize, usize),
	Revoke(i32),
	Publish(i32, usize, Option<i32>),
	Delete(i32, i32),
	Like(i32, i32),
	Unlike(i32, i32),
	Follow(i32, usize),
	Unfollow(i32, usize),
	ReadPost(Option<i32>, i32),
	Personal(i32, usize),
	Global(Option<i32>, usize),
}

/// The cast: four names. The setup registers user `u` with `pw{u + 1}` and
/// logs them in, so `Authenticate(u, u + 1)` is a successful login and
/// `Authenticate(u, p)` with `p != u + 1` is a failed one (`p == 0` is the
/// always-wrong password).
const NAMES: [&str; 4] = ["alice", "bob", "carol", "dave"];

/// Id resolution: an index that is negative or past the end of the ids
/// created so far is the invalid id `9999`.
fn sid_of(index: i32, sids: &[i32]) -> i32 {
	if index < 0 || index as usize >= sids.len() {
		9999
	} else {
		sids[index as usize]
	}
}

fn pid_of(index: i32, posts: &[i32]) -> i32 {
	if index < 0 || index as usize >= posts.len() {
		9999
	} else {
		posts[index as usize]
	}
}

fn gen_id(g: &mut Gen) -> i32 {
	if i64::arbitrary(g).rem_euclid(10) < 2 {
		-1
	} else {
		(usize::arbitrary(g) % 20) as i32
	}
}

fn gen_msid(g: &mut Gen) -> Option<i32> {
	if bool::arbitrary(g) {
		None
	} else {
		Some(gen_id(g))
	}
}

impl Cmd {
	/// The spec command this index command resolves to against the ids
	/// created so far.
	fn to_command(&self, sids: &[i32], posts: &[i32]) -> Command {
		match self {
			Cmd::Register(u, p) => Command::Register {
				username: NAMES[*u].to_string(),
				password: format!("pw{p}"),
			},
			Cmd::Authenticate(u, p) => Command::Authenticate {
				username: NAMES[*u].to_string(),
				password: if *p == 0 {
					format!("pw{}", u + 100)
				} else {
					format!("pw{p}")
				},
			},
			Cmd::Revoke(sid) => Command::RevokeToken {
				sid: sid_of(*sid, sids),
			},
			Cmd::Publish(sid, t, parent) => Command::Publish {
				sid: sid_of(*sid, sids),
				text: format!("post{t}"),
				parent: parent.map(|p| pid_of(p, posts)),
			},
			Cmd::Delete(sid, pid) => Command::Delete {
				sid: sid_of(*sid, sids),
				pid: pid_of(*pid, posts),
			},
			Cmd::Like(sid, pid) => Command::Like {
				sid: sid_of(*sid, sids),
				pid: pid_of(*pid, posts),
			},
			Cmd::Unlike(sid, pid) => Command::Unlike {
				sid: sid_of(*sid, sids),
				pid: pid_of(*pid, posts),
			},
			Cmd::Follow(sid, f) => Command::Follow {
				sid: sid_of(*sid, sids),
				followee: NAMES[*f].to_string(),
			},
			Cmd::Unfollow(sid, f) => Command::Unfollow {
				sid: sid_of(*sid, sids),
				followee: NAMES[*f].to_string(),
			},
			Cmd::ReadPost(sid, pid) => Command::ReadPost {
				sid: sid.map(|s| sid_of(s, sids)),
				pid: pid_of(*pid, posts),
			},
			Cmd::Personal(sid, n) => Command::ReadPersonalTimeline {
				sid: sid_of(*sid, sids),
				n: *n,
			},
			Cmd::Global(sid, n) => Command::ReadGlobalTimeline {
				sid: sid.map(|s| sid_of(s, sids)),
				n: *n,
			},
		}
	}

	/// The same resolved command through the in-test model of the spec's
	/// `Step` — one arm per [`Command`], mirroring the implementation's
	/// dispatch.
	fn apply_model(&self, model: &mut MWorld, cmd: &Command) -> Outcome {
		match cmd {
			Command::Publish { sid, text, parent } => model.publish(*sid, text, *parent),
			Command::Delete { sid, pid } => model.delete(*sid, *pid),
			Command::ReadPost { sid, pid } => model.read_post(*sid, *pid),
			Command::ReadPersonalTimeline { sid, n } => model.personal_timeline(*sid, *n),
			Command::ReadGlobalTimeline { sid, n } => model.global_timeline(*sid, *n),
			Command::Authenticate { username, password } => model.authenticate(username, password),
			Command::RevokeToken { sid } => model.revoke(*sid),
			Command::Register { username, password } => model.register(username, password),
			Command::Follow { sid, followee } => model.follow(*sid, followee),
			Command::Unfollow { sid, followee } => model.unfollow(*sid, followee),
			Command::Like { sid, pid } => model.like(*sid, *pid),
			Command::Unlike { sid, pid } => model.unlike(*sid, *pid),
		}
	}
}

impl Arbitrary for Cmd {
	fn arbitrary(g: &mut Gen) -> Self {
		match usize::arbitrary(g) % 12 {
			0 => Cmd::Register(usize::arbitrary(g) % 4, usize::arbitrary(g) % 6),
			1 => Cmd::Authenticate(usize::arbitrary(g) % 4, usize::arbitrary(g) % 6),
			2 => Cmd::Revoke(gen_id(g)),
			3 => Cmd::Publish(gen_id(g), usize::arbitrary(g) % 8, gen_msid(g)),
			4 => Cmd::Delete(gen_id(g), gen_id(g)),
			5 => Cmd::Like(gen_id(g), gen_id(g)),
			6 => Cmd::Unlike(gen_id(g), gen_id(g)),
			7 => Cmd::Follow(gen_id(g), usize::arbitrary(g) % 4),
			8 => Cmd::Unfollow(gen_id(g), usize::arbitrary(g) % 4),
			9 => Cmd::ReadPost(gen_msid(g), gen_id(g)),
			10 => Cmd::Personal(gen_id(g), usize::arbitrary(g) % 6),
			_ => Cmd::Global(gen_msid(g), usize::arbitrary(g) % 6),
		}
	}
}

/// A generated scenario: a setup phase, a random action sequence, and the
/// action index the restart variants cut at (`None` when there is no action
/// to cut at).
#[derive(Clone, Debug)]
struct Scenario {
	setup_users: usize,
	setup_posts: usize,
	actions: Vec<Cmd>,
	cut: Option<usize>,
}

impl Arbitrary for Scenario {
	fn arbitrary(g: &mut Gen) -> Self {
		let actions: Vec<Cmd> = (0..usize::arbitrary(g) % 13)
			.map(|_| Cmd::arbitrary(g))
			.collect();
		let cut = match actions.is_empty() {
			true => None,
			false => Some(usize::arbitrary(g) % actions.len()),
		};
		Scenario {
			setup_users: 1 + usize::arbitrary(g) % 4,
			setup_posts: usize::arbitrary(g) % 5,
			actions,
			cut,
		}
	}
}

// ---------------------------------------------------------------------------
// The full stored state, in a shape the model can be compared against
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq, Eq)]
struct DPost {
	author: String,
	text: String,
	visibility: i32,
	status: i32,
	parent: Option<i32>,
	likes: BTreeSet<String>,
	replies: Vec<i32>,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct State {
	accounts: BTreeMap<String, (String, i32)>,
	sessions: BTreeMap<i32, (String, bool)>,
	posts: BTreeMap<i32, DPost>,
	follows: BTreeSet<(String, String)>,
	timeline: Vec<i32>,
}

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
struct PostRow {
	#[diesel(sql_type = Integer)]
	id: i32,
	#[diesel(sql_type = Text)]
	author: String,
	#[diesel(sql_type = Text)]
	text: String,
	#[diesel(sql_type = Integer)]
	visibility: i32,
	#[diesel(sql_type = Integer)]
	status: i32,
	#[diesel(sql_type = Nullable<Integer>)]
	parent: Option<i32>,
}

#[derive(QueryableByName)]
struct LikeRow {
	#[diesel(sql_type = Integer)]
	post_id: i32,
	#[diesel(sql_type = Text)]
	username: String,
}

#[derive(QueryableByName)]
struct ReplyRow {
	#[diesel(sql_type = Integer)]
	parent: i32,
	#[diesel(sql_type = Integer)]
	id: i32,
}

#[derive(QueryableByName)]
struct SessRow {
	#[diesel(sql_type = Integer)]
	id: i32,
	#[diesel(sql_type = Text)]
	username: String,
	#[diesel(sql_type = Integer)]
	revoked: i32,
}

#[derive(QueryableByName)]
struct FolRow {
	#[diesel(sql_type = Text)]
	follower: String,
	#[diesel(sql_type = Text)]
	followee: String,
}

#[derive(QueryableByName)]
struct TlRow {
	#[diesel(sql_type = Integer)]
	post_id: i32,
}

/// The stored state, read off the tables with raw queries. Replies are the
/// `posts.parent` pairs in descending id order (the derived view of
/// `post-at`), the timeline is `timelines` by `seq` descending.
fn state_from_db(conn: &mut SqliteConnection) -> State {
	let accounts: Vec<AccRow> =
		sql_query("SELECT username, password, default_visibility FROM accounts ORDER BY username")
			.load(conn)
			.expect("accounts are readable");
	let post_rows: Vec<PostRow> =
		sql_query("SELECT id, author, text, visibility, status, parent FROM posts ORDER BY id")
			.load(conn)
			.expect("posts are readable");
	let like_rows: Vec<LikeRow> =
		sql_query("SELECT post_id, username FROM likes ORDER BY post_id, username")
			.load(conn)
			.expect("likes are readable");
	let reply_rows: Vec<ReplyRow> = sql_query(
		"SELECT parent, id FROM posts WHERE parent IS NOT NULL ORDER BY parent ASC, id DESC",
	)
	.load(conn)
	.expect("replies are readable");
	let session_rows: Vec<SessRow> =
		sql_query("SELECT id, username, revoked FROM sessions ORDER BY id")
			.load(conn)
			.expect("sessions are readable");
	let follow_rows: Vec<FolRow> =
		sql_query("SELECT follower, followee FROM follows ORDER BY follower, followee")
			.load(conn)
			.expect("follows are readable");
	let timeline: Vec<i32> =
		sql_query("SELECT post_id FROM timelines ORDER BY seq DESC, post_id ASC")
			.load::<TlRow>(conn)
			.expect("timelines are readable")
			.into_iter()
			.map(|row| row.post_id)
			.collect();

	let mut posts: BTreeMap<i32, DPost> = BTreeMap::new();
	for row in post_rows {
		posts.insert(
			row.id,
			DPost {
				author: row.author,
				text: row.text,
				visibility: row.visibility,
				status: row.status,
				parent: row.parent,
				likes: BTreeSet::new(),
				replies: Vec::new(),
			},
		);
	}
	for row in like_rows {
		if let Some(post) = posts.get_mut(&row.post_id) {
			post.likes.insert(row.username);
		}
	}
	for row in reply_rows {
		if let Some(post) = posts.get_mut(&row.parent) {
			post.replies.push(row.id);
		}
	}
	State {
		accounts: accounts
			.into_iter()
			.map(|row| (row.username, (row.password, row.default_visibility)))
			.collect(),
		sessions: session_rows
			.into_iter()
			.map(|row| (row.id, (row.username, row.revoked != 0)))
			.collect(),
		posts,
		follows: follow_rows
			.into_iter()
			.map(|row| (row.follower, row.followee))
			.collect(),
		timeline,
	}
}

fn state_from_model(model: &MWorld) -> State {
	State {
		accounts: model
			.accounts
			.iter()
			.map(|(u, (p, v))| (u.clone(), (p.clone(), *v as i32)))
			.collect(),
		sessions: model
			.sessions
			.iter()
			.map(|(id, (u, r))| (*id, (u.clone(), *r)))
			.collect(),
		posts: model
			.posts
			.iter()
			.map(|(pid, p)| {
				(
					*pid,
					DPost {
						author: p.author.clone(),
						text: p.text.clone(),
						visibility: p.visibility as i32,
						status: p.status as i32,
						parent: p.parent,
						likes: p.likes.clone(),
						replies: p.replies.clone(),
					},
				)
			})
			.collect(),
		follows: model.follows.clone(),
		timeline: model.timeline.clone(),
	}
}

// ---------------------------------------------------------------------------
// The lockstep runner
// ---------------------------------------------------------------------------

/// One step through both worlds, checked against each other: the outcomes
/// must agree, a command whose `extract-sid` is an invalid session must
/// answer `expired` (`failed-access`), and the model's state must equal the
/// stored one — which is also what makes every `failed-*` constructor's
/// "world unchanged" clause hold, since the model never changes it.
fn apply_one(
	conn: &mut SqliteConnection,
	model: &mut MWorld,
	sids: &mut Vec<i32>,
	posts: &mut Vec<i32>,
	cmd: &Cmd,
	ctx: &str,
) -> Result<Outcome, String> {
	let command = cmd.to_command(sids, posts);
	// `failed-access` reads the `before` world: a session that the command
	// itself revokes is still valid for this step.
	let expired_sid = match command.extract_sid() {
		Some(sid) if model.session_user(sid).is_none() => Some(sid),
		_ => None,
	};
	let outcome = step(conn, command.clone()).unwrap_or_else(|e| panic!("{ctx}: {command:?}: {e}"));
	let modelled = cmd.apply_model(model, &command);
	if outcome != modelled {
		return Err(format!(
			"{ctx}: {command:?}: stored {outcome:?}, model {modelled:?}"
		));
	}
	if let Some(sid) = expired_sid
		&& outcome != Outcome::Expired
	{
		return Err(format!(
			"{ctx}: {command:?}: invalid session {sid} answered {outcome:?}, not expired"
		));
	}
	match outcome {
		Outcome::IssuedSession(sid) => sids.push(sid),
		Outcome::CreatedPost(pid) => posts.push(pid),
		_ => {}
	}
	let stored = state_from_db(conn);
	let modelled_state = state_from_model(model);
	if stored != modelled_state {
		return Err(format!(
			"{ctx}: {command:?} answered {outcome:?} but the worlds disagree:\nstored {stored:?}\nmodel {modelled_state:?}"
		));
	}
	Ok(outcome)
}

/// Drive a whole scenario: the setup phase (register and log in the cast,
/// publish the initial posts as user 0), then the actions the family keeps.
fn run_scenario(sc: &Scenario, keep: Option<fn(&Cmd) -> bool>) -> Result<(), String> {
	let db = TempDb::new("step");
	let mut conn = connect(&db.path).unwrap();
	let mut model = MWorld::new();
	let mut sids: Vec<i32> = Vec::new();
	let mut posts: Vec<i32> = Vec::new();

	for u in 0..sc.setup_users {
		let cmd = Cmd::Register(u, u + 1);
		apply_one(
			&mut conn,
			&mut model,
			&mut sids,
			&mut posts,
			&cmd,
			"setup register",
		)?;
		let cmd = Cmd::Authenticate(u, u + 1);
		apply_one(
			&mut conn,
			&mut model,
			&mut sids,
			&mut posts,
			&cmd,
			"setup login",
		)?;
	}
	for i in 0..sc.setup_posts {
		let cmd = Cmd::Publish(0, i, None);
		apply_one(
			&mut conn,
			&mut model,
			&mut sids,
			&mut posts,
			&cmd,
			"setup post",
		)?;
	}
	for (i, cmd) in sc.actions.iter().enumerate() {
		if keep.is_some_and(|k| !k(cmd)) {
			continue;
		}
		apply_one(
			&mut conn,
			&mut model,
			&mut sids,
			&mut posts,
			cmd,
			&format!("action {i}"),
		)?;
	}
	Ok(())
}

/// Drive a scenario of the auth flow, checking the account-lookup invariant
/// after every step: the stored accounts table is exactly the set of records
/// `create-account` stored — a successful signup adds `(password, everyone)`
/// under its name, and every other step (a duplicate signup, a login, a
/// logout) leaves every answer unchanged — and every `active` stored session
/// is owned by a created name (`only-valid-sessions`).
/// Proof: `wf-accs-persist`, `wf-created-persists`, `wf-duplicate-inert-accs`
/// and the `wf-valid-sessions` family in ImplProofs.agda section 11.5; the
/// single-step shapes are `t-create-account-frame` and
/// `t-register-duplicate-inert`.
fn run_account_scenario(sc: &Scenario, restart: bool) -> Result<(), String> {
	let db = TempDb::new("step");
	let mut conn = connect(&db.path).unwrap();
	let mut model = MWorld::new();
	let mut sids: Vec<i32> = Vec::new();
	let mut posts: Vec<i32> = Vec::new();
	let mut created: BTreeMap<String, (String, i32)> = BTreeMap::new();

	for (u, name) in NAMES.iter().enumerate().take(sc.setup_users) {
		let outcome = apply_one(
			&mut conn,
			&mut model,
			&mut sids,
			&mut posts,
			&Cmd::Register(u, u + 1),
			"setup register",
		)?;
		if outcome == Outcome::Success {
			created.insert(
				name.to_string(),
				(format!("pw{}", u + 1), Visibility::Everyone as i32),
			);
		}
		apply_one(
			&mut conn,
			&mut model,
			&mut sids,
			&mut posts,
			&Cmd::Authenticate(u, u + 1),
			"setup login",
		)?;
	}
	for (i, cmd) in sc.actions.iter().enumerate() {
		if restart && sc.cut == Some(i) {
			// Close the database and open it again: the file holds exactly
			// what the flow stored, and the steps after the restart behave
			// as if it had not happened (the reentrancy contract).
			drop(conn);
			conn = connect(&db.path).unwrap();
			let reopened = state_from_db(&mut conn);
			if reopened != state_from_model(&model) {
				return Err(format!(
					"restart at {i}: the reopened database disagrees:\nstored {reopened:?}\nmodel {:?}",
					state_from_model(&model)
				));
			}
		}
		if !is_register_logout(cmd) {
			continue;
		}
		let outcome = apply_one(
			&mut conn,
			&mut model,
			&mut sids,
			&mut posts,
			cmd,
			&format!("action {i}"),
		)?;
		if let Cmd::Register(u, p) = cmd
			&& outcome == Outcome::Success
		{
			created.insert(
				NAMES[*u].to_string(),
				(format!("pw{p}"), Visibility::Everyone as i32),
			);
		}
		let stored = state_from_db(&mut conn);
		if stored.accounts != created {
			return Err(format!(
				"action {i}: {cmd:?}: accounts {:?} are not the created records {:?}",
				stored.accounts, created
			));
		}
		// `only-valid-sessions`: an `active` session is owned by a name
		// `create-account` stored.
		for (sid, (owner, revoked)) in &stored.sessions {
			if !revoked && !created.contains_key(owner) {
				return Err(format!(
					"action {i}: {cmd:?}: session {sid} is active for {owner}, which has no account"
				));
			}
		}
	}
	Ok(())
}

/// The setup phase shared by the account-creation runners: register and log
/// in the cast, recording the names that were actually created.
fn setup_cast(
	conn: &mut SqliteConnection,
	model: &mut MWorld,
	sids: &mut Vec<i32>,
	posts: &mut Vec<i32>,
	sc: &Scenario,
	registered: &mut BTreeSet<String>,
) -> Result<(), String> {
	for (u, name) in NAMES.iter().enumerate().take(sc.setup_users) {
		let outcome = apply_one(
			conn,
			model,
			sids,
			posts,
			&Cmd::Register(u, u + 1),
			"setup register",
		)?;
		if outcome == Outcome::Success {
			registered.insert(name.to_string());
		}
		apply_one(
			conn,
			model,
			sids,
			posts,
			&Cmd::Authenticate(u, u + 1),
			"setup login",
		)?;
	}
	Ok(())
}

/// Drive a scenario checking the `create-account` frame at every *fresh*
/// signup: the stored world gains exactly the account row `(name,
/// (password, everyone))` — sessions, posts, follows and the timeline are
/// identical before and after.  Duplicate signups belong to
/// `run_account_duplicate`.  With `restart`, the database is closed and
/// reopened at the scenario's cut, and the signups after it frame exactly
/// their account rows as before.
fn run_account_frame(sc: &Scenario, restart: bool) -> Result<(), String> {
	let db = TempDb::new("step");
	let mut conn = connect(&db.path).unwrap();
	let mut model = MWorld::new();
	let mut sids: Vec<i32> = Vec::new();
	let mut posts: Vec<i32> = Vec::new();
	let mut registered: BTreeSet<String> = BTreeSet::new();
	setup_cast(
		&mut conn,
		&mut model,
		&mut sids,
		&mut posts,
		sc,
		&mut registered,
	)?;
	for (i, cmd) in sc.actions.iter().enumerate() {
		if restart && sc.cut == Some(i) {
			drop(conn);
			conn = connect(&db.path).unwrap();
			let reopened = state_from_db(&mut conn);
			if reopened != state_from_model(&model) {
				return Err(format!(
					"restart at {i}: the reopened database disagrees:\nstored {reopened:?}\nmodel {:?}",
					state_from_model(&model)
				));
			}
		}
		let before = if matches!(cmd, Cmd::Register(..)) {
			Some(state_from_db(&mut conn))
		} else {
			None
		};
		apply_one(
			&mut conn,
			&mut model,
			&mut sids,
			&mut posts,
			cmd,
			&format!("action {i}"),
		)?;
		if let (Some(before), Cmd::Register(u, p)) = (before, cmd)
			&& !registered.contains(NAMES[*u])
		{
			let after = state_from_db(&mut conn);
			let name = NAMES[*u].to_string();
			let mut expected = before.clone();
			expected.accounts.insert(
				name.clone(),
				(format!("pw{p}"), Visibility::Everyone as i32),
			);
			if after != expected {
				return Err(format!(
					"action {i}: the fresh signup of {name} changed more than its account row:\nbefore {before:?}\nafter {after:?}"
				));
			}
			registered.insert(name);
		}
	}
	Ok(())
}

/// Drive a scenario checking `failed-create-account` at every *duplicate*
/// signup: the whole stored world — every accessor and the store itself — is
/// identical before and after the step.  Fresh signups belong to
/// `run_account_frame`.  With `restart`, the database is closed and reopened
/// at the scenario's cut, and the duplicate signups after it stay inert as
/// before.
fn run_account_duplicate(sc: &Scenario, restart: bool) -> Result<(), String> {
	let db = TempDb::new("step");
	let mut conn = connect(&db.path).unwrap();
	let mut model = MWorld::new();
	let mut sids: Vec<i32> = Vec::new();
	let mut posts: Vec<i32> = Vec::new();
	let mut registered: BTreeSet<String> = BTreeSet::new();
	setup_cast(
		&mut conn,
		&mut model,
		&mut sids,
		&mut posts,
		sc,
		&mut registered,
	)?;
	for (i, cmd) in sc.actions.iter().enumerate() {
		if restart && sc.cut == Some(i) {
			drop(conn);
			conn = connect(&db.path).unwrap();
			let reopened = state_from_db(&mut conn);
			if reopened != state_from_model(&model) {
				return Err(format!(
					"restart at {i}: the reopened database disagrees:\nstored {reopened:?}\nmodel {:?}",
					state_from_model(&model)
				));
			}
		}
		let before = if matches!(cmd, Cmd::Register(..)) {
			Some(state_from_db(&mut conn))
		} else {
			None
		};
		apply_one(
			&mut conn,
			&mut model,
			&mut sids,
			&mut posts,
			cmd,
			&format!("action {i}"),
		)?;
		if let (Some(before), Cmd::Register(u, _)) = (before, cmd)
			&& registered.contains(NAMES[*u])
		{
			let after = state_from_db(&mut conn);
			if before != after {
				return Err(format!(
					"action {i}: the duplicate signup of {} changed the world:\nbefore {before:?}\nafter {after:?}",
					NAMES[*u]
				));
			}
		}
	}
	Ok(())
}

/// Post statuses as a `pid`-ordered map; the deleted set is the ids whose
/// status is `deleted` (`PostStatus::Deleted`, stored as `1`).
fn status_map(state: &State) -> BTreeMap<i32, i32> {
	state
		.posts
		.iter()
		.map(|(pid, post)| (*pid, post.status))
		.collect()
}

fn deleted_set(statuses: &BTreeMap<i32, i32>) -> BTreeSet<i32> {
	statuses
		.iter()
		.filter(|(_, status)| **status == PostStatus::Deleted as i32)
		.map(|(pid, _)| *pid)
		.collect()
}

/// Drive a whole scenario checking the post-status invariants after every
/// step: the deleted set only grows — by at most one id, and only on a
/// `Delete` that answered `Success` as the post's author — no other command
/// moves any status, a post a step creates enters `live`, and a tombstone
/// stays a stored row (every id the deleted set held is still in the `posts`
/// table, `deleted`).
/// Proof: `wf-delete-status-flip`, `wf-delete-status-frame`,
/// `wf-delete-row-idem`, `wf-like-status-frame`, `wf-unlike-status-frame`,
/// `wf-publish-post-live`, `wf-publish-reply-live`,
/// `wf-publish-post-status-frame` and `wf-publish-reply-status-frame` in
/// ImplProofs.agda section 22; the per-step stored/model agreement
/// `apply_one` checks is §8.6's post-state equations, and a failed or
/// expired step leaves the whole store untouched (`wf-publish-expired-inert`,
/// `wf-publish-denied-inert`, `wf-delete-expired-inert`,
/// `wf-delete-missing-inert`, `t-delete-failed`, §13's like/unlike
/// inertness).
fn run_status_scenario(sc: &Scenario, restart: bool) -> Result<(), String> {
	let db = TempDb::new("step");
	let mut conn = connect(&db.path).unwrap();
	let mut model = MWorld::new();
	let mut sids: Vec<i32> = Vec::new();
	let mut posts: Vec<i32> = Vec::new();

	for u in 0..sc.setup_users {
		apply_one(
			&mut conn,
			&mut model,
			&mut sids,
			&mut posts,
			&Cmd::Register(u, u + 1),
			"setup register",
		)?;
		apply_one(
			&mut conn,
			&mut model,
			&mut sids,
			&mut posts,
			&Cmd::Authenticate(u, u + 1),
			"setup login",
		)?;
	}
	for i in 0..sc.setup_posts {
		apply_one(
			&mut conn,
			&mut model,
			&mut sids,
			&mut posts,
			&Cmd::Publish(0, i, None),
			"setup post",
		)?;
	}

	for (i, cmd) in sc.actions.iter().enumerate() {
		if restart && sc.cut == Some(i) {
			// Close the database and open it again: every status the flow
			// stored — tombstones included — is in the file.
			drop(conn);
			conn = connect(&db.path).unwrap();
			let reopened = status_map(&state_from_db(&mut conn));
			let modelled = status_map(&state_from_model(&model));
			if reopened != modelled {
				return Err(format!(
					"restart at {i}: the post statuses did not survive:\nstored {reopened:?}\nmodel {modelled:?}"
				));
			}
		}

		// Resolve the step's targets before it runs — the same ids
		// `apply_one` resolves against — so the checks below can name them.
		let command = cmd.to_command(&sids, &posts);
		let (del_pid, del_user, del_author) = match &command {
			Command::Delete { sid, pid } => (
				Some(*pid),
				model.session_user(*sid),
				model.posts.get(pid).map(|post| post.author.clone()),
			),
			_ => (None, None, None),
		};

		let before = status_map(&state_from_db(&mut conn));
		let outcome = apply_one(
			&mut conn,
			&mut model,
			&mut sids,
			&mut posts,
			cmd,
			&format!("action {i}"),
		)?;
		let after = status_map(&state_from_db(&mut conn));

		// The deleted set only grows: nothing stops being deleted — a
		// tombstone stays a stored row.
		let before_deleted = deleted_set(&before);
		let after_deleted = deleted_set(&after);
		let removed: BTreeSet<i32> = before_deleted.difference(&after_deleted).copied().collect();
		if !removed.is_empty() {
			return Err(format!(
				"action {i}: {cmd:?}: {:?} stopped being deleted",
				removed
			));
		}
		// ... and grows by at most one id, only on the author's successful
		// Delete.
		let added: BTreeSet<i32> = after_deleted.difference(&before_deleted).copied().collect();
		if !added.is_empty() {
			let pid = match del_pid {
				Some(pid) => pid,
				None => {
					return Err(format!(
						"action {i}: {cmd:?}: {:?} became deleted without a Delete",
						added
					));
				}
			};
			if outcome != Outcome::Success {
				return Err(format!(
					"action {i}: {cmd:?}: {:?} became deleted but the step answered {outcome:?}",
					added
				));
			}
			if added.len() != 1 || !added.contains(&pid) {
				return Err(format!(
					"action {i}: {cmd:?}: the deleted set grew by {:?}, not by the Delete's post {pid}",
					added
				));
			}
			if del_user != del_author {
				return Err(format!(
					"action {i}: {cmd:?}: post {pid} became deleted by a non-author"
				));
			}
		}
		// No other command moves a status, and a post a step creates enters
		// `live`.
		if !matches!(cmd, Cmd::Delete(..)) {
			for (pid, status) in &before {
				if after.get(pid) != Some(status) {
					return Err(format!(
						"action {i}: {cmd:?}: post {pid}'s status moved from {status} to {:?}",
						after.get(pid)
					));
				}
			}
			for (pid, status) in &after {
				if !before.contains_key(pid) && *status != PostStatus::Live as i32 {
					return Err(format!(
						"action {i}: {cmd:?}: the post {pid} a step created is not live"
					));
				}
			}
		}
	}
	Ok(())
}

// ---------------------------------------------------------------------------
// Seeding the store directly
// ---------------------------------------------------------------------------

/// Insert an account row directly and mirror it in the model.  The `register`
/// command stores `everyone`; the schema also admits `followers-only`
/// (`CHECK (default_visibility IN (0, 1))`), and the unit tests in
/// `src/step.rs` seed it that way, so an account whose default visibility the
/// commands cannot produce is seeded here.
fn seed_account(
	conn: &mut SqliteConnection,
	model: &mut MWorld,
	username: &str,
	password: &str,
	visibility: Visibility,
) {
	model
		.accounts
		.insert(username.to_string(), (password.to_string(), visibility));
	sql_query("INSERT INTO accounts (username, password, default_visibility) VALUES (?, ?, ?)")
		.bind::<Text, _>(username)
		.bind::<Text, _>(password)
		.bind::<Integer, _>(visibility as i32)
		.execute(conn)
		.expect("seeding an account satisfies the schema");
}

/// Insert a post row directly and mirror it in the model: the row, the
/// timeline entry (`seq = pid`, the way `publish` stores it) and the model's
/// counter.  The `step` commands can only publish `everyone` posts —
/// `register` stores `everyone` and a reply inherits the parent's visibility
/// — so a post shape the commands cannot produce is seeded here, the way the
/// unit tests in `src/step.rs` seed it.
fn seed_post(
	conn: &mut SqliteConnection,
	model: &mut MWorld,
	author: &str,
	text: &str,
	visibility: Visibility,
	status: PostStatus,
	parent: Option<i32>,
) -> i32 {
	let pid = model.next_pid;
	model.next_pid += 1;
	model.posts.insert(
		pid,
		MPost {
			author: author.to_string(),
			text: text.to_string(),
			visibility,
			status,
			likes: BTreeSet::new(),
			replies: Vec::new(),
			parent,
		},
	);
	if let Some(ppid) = parent {
		model.posts.get_mut(&ppid).unwrap().replies.insert(0, pid);
	}
	model.timeline.insert(0, pid);
	sql_query(
		"INSERT INTO posts (id, author, text, visibility, status, parent) VALUES (?, ?, ?, ?, ?, ?)",
	)
	.bind::<Integer, _>(pid)
	.bind::<Text, _>(author)
	.bind::<Text, _>(text)
	.bind::<Integer, _>(visibility as i32)
	.bind::<Integer, _>(status as i32)
	.bind::<Nullable<Integer>, _>(parent)
	.execute(conn)
	.expect("seeding a post satisfies the schema");
	sql_query("INSERT INTO timelines (post_id, seq) VALUES (?, ?)")
		.bind::<Integer, _>(pid)
		.bind::<Integer, _>(pid)
		.execute(conn)
		.expect("seeding a timeline entry satisfies the schema");
	pid
}

/// Insert a like row directly and mirror it in the model.
fn seed_like(conn: &mut SqliteConnection, model: &mut MWorld, pid: i32, username: &str) {
	model
		.posts
		.get_mut(&pid)
		.unwrap()
		.likes
		.insert(username.to_string());
	sql_query("INSERT INTO likes (post_id, username) VALUES (?, ?)")
		.bind::<Integer, _>(pid)
		.bind::<Text, _>(username)
		.execute(conn)
		.expect("seeding a like satisfies the schema");
}

/// Insert a session row directly and mirror it in the model: a used session
/// id for `username` with its revoked flag.  The `step` commands only create
/// sessions through `login` and flip them through `logout`, so a session
/// shape the commands cannot produce — a revoked row, or one for an id the
/// counter has not reached — is seeded here, the way the unit tests in
/// `src/step.rs` seed it.
fn seed_session(
	conn: &mut SqliteConnection,
	model: &mut MWorld,
	username: &str,
	revoked: bool,
) -> i32 {
	let sid = model.next_sid;
	model.next_sid += 1;
	model.sessions.insert(sid, (username.to_string(), revoked));
	sql_query("INSERT INTO sessions (id, username, revoked) VALUES (?, ?, ?)")
		.bind::<Integer, _>(sid)
		.bind::<Text, _>(username)
		.bind::<Integer, _>(revoked as i32)
		.execute(conn)
		.expect("seeding a session satisfies the schema");
	sid
}

/// Insert a follow edge directly and mirror it in the model: the edge set is
/// a set (`add-follower` collapses a repeat), and both endpoints are
/// registered accounts by the schema's foreign keys.
fn seed_follow(conn: &mut SqliteConnection, model: &mut MWorld, follower: &str, followee: &str) {
	model
		.follows
		.insert((follower.to_string(), followee.to_string()));
	sql_query("INSERT INTO follows (follower, followee) VALUES (?, ?)")
		.bind::<Text, _>(follower)
		.bind::<Text, _>(followee)
		.execute(conn)
		.expect("seeding a follow edge satisfies the schema");
}

/// The payload of the anonymous-shape property: the public post's text
/// length, its like count and reply count, and the tombstone's visibility.
#[derive(Clone, Debug)]
struct ShapeSeed {
	text: usize,
	likers: usize,
	replies: usize,
	tomb_visibility: usize,
}

impl Arbitrary for ShapeSeed {
	fn arbitrary(g: &mut Gen) -> Self {
		ShapeSeed {
			text: usize::arbitrary(g) % 5,
			likers: usize::arbitrary(g) % 4,
			replies: usize::arbitrary(g) % 3,
			tomb_visibility: usize::arbitrary(g) % 2,
		}
	}
}

/// The payload of the logged-in-shape property: the public post's text
/// length, its like count and reply count, the tombstone's visibility,
/// whether the reader follows the author, and the reader session's state
/// (`0`: active, `1`: revoked, `2`: never-issued id).
#[derive(Clone, Debug)]
struct LoggedInShapeSeed {
	text: usize,
	likers: usize,
	replies: usize,
	tomb_visibility: usize,
	follows: bool,
	session: usize,
}

impl Arbitrary for LoggedInShapeSeed {
	fn arbitrary(g: &mut Gen) -> Self {
		LoggedInShapeSeed {
			text: usize::arbitrary(g) % 5,
			likers: usize::arbitrary(g) % 4,
			replies: usize::arbitrary(g) % 3,
			tomb_visibility: usize::arbitrary(g) % 2,
			follows: bool::arbitrary(g),
			session: usize::arbitrary(g) % 3,
		}
	}
}

/// The world the anonymous-shape property reads: one post of every shape the
/// anonymous read decides on — a public live post (with its like count and
/// reply list), a `followers-only` live post and a tombstone — plus a
/// never-issued id.  Returns the public post, the `followers-only` post, the
/// tombstone and the public post's reply list, newest first.
fn seed_shape_world(
	conn: &mut SqliteConnection,
	model: &mut MWorld,
	seed: &ShapeSeed,
) -> (i32, i32, i32, Vec<i32>) {
	seed_account(conn, model, "alice", "pwalice", Visibility::Everyone);
	let public = seed_post(
		conn,
		model,
		"alice",
		&format!("public{}", seed.text),
		Visibility::Everyone,
		PostStatus::Live,
		None,
	);
	let private = seed_post(
		conn,
		model,
		"alice",
		"private",
		Visibility::FollowersOnly,
		PostStatus::Live,
		None,
	);
	let tomb_visibility = if seed.tomb_visibility == 0 {
		Visibility::Everyone
	} else {
		Visibility::FollowersOnly
	};
	let tomb = seed_post(
		conn,
		model,
		"alice",
		"tomb",
		tomb_visibility,
		PostStatus::Deleted,
		None,
	);
	let mut replies = Vec::new();
	for i in 0..seed.replies {
		let rid = seed_post(
			conn,
			model,
			"alice",
			&format!("reply{i}"),
			Visibility::Everyone,
			PostStatus::Live,
			Some(public),
		);
		replies.push(rid);
	}
	replies.reverse();
	for i in 0..seed.likers {
		let name = format!("liker{i}");
		seed_account(
			conn,
			model,
			&name,
			&format!("pw{name}"),
			Visibility::Everyone,
		);
		seed_like(conn, model, public, &name);
	}
	(public, private, tomb, replies)
}

/// Read every id of the shape world anonymously — the public live post, the
/// `followers-only` post, the tombstone and a never-issued id — and check
/// each answer against the model and the shape it lands in: the public live
/// post answers `returned-post` with its author, text, like count and reply
/// list; the rest answer `denied`; the answer is a post exactly when the
/// model's `is_public` says so — the decision `is-post-public` makes; and
/// the whole stored world is identical before and after — the read is inert.
fn run_read_post_anonymous_shapes(seed: &ShapeSeed) -> Result<(), String> {
	let db = TempDb::new("step");
	let mut conn = connect(&db.path).unwrap();
	let mut model = MWorld::new();
	let (public, private, tomb, replies) = seed_shape_world(&mut conn, &mut model, seed);
	let missing = 9999;

	let seeded = state_from_model(&model);
	let stored = state_from_db(&mut conn);
	if stored != seeded {
		return Err(format!(
			"the seeded store disagrees with the model:\nstored {stored:?}\nmodel {seeded:?}"
		));
	}

	let expected = [
		(
			public,
			Outcome::ReturnedPost {
				author: "alice".to_string(),
				text: format!("public{}", seed.text),
				likes: seed.likers,
				replies: replies.clone(),
			},
		),
		(private, Outcome::Denied),
		(tomb, Outcome::Denied),
		(missing, Outcome::Denied),
	];
	for (pid, want) in expected {
		let before = state_from_db(&mut conn);
		let outcome =
			step(&mut conn, Command::ReadPost { sid: None, pid }).unwrap_or_else(|e| panic!("{e}"));
		let modelled = model.read_post(None, pid);
		if outcome != modelled {
			return Err(format!(
				"anonymous read of {pid}: stored {outcome:?}, model {modelled:?}"
			));
		}
		if outcome != want {
			return Err(format!(
				"anonymous read of {pid}: stored {outcome:?}, expected {want:?}"
			));
		}
		// `is-post-public`: the answer is a post exactly when the model's
		// `is_public` says the post is public and live.
		if matches!(outcome, Outcome::ReturnedPost { .. }) != model.is_public(pid) {
			return Err(format!(
				"anonymous read of {pid}: answered {outcome:?}, but is_public is {}",
				model.is_public(pid)
			));
		}
		// The read is inert: the whole stored world is identical before and
		// after, and equal to the model's.
		let after = state_from_db(&mut conn);
		if after != before {
			return Err(format!(
				"anonymous read of {pid} changed the store:\nbefore {before:?}\nafter {after:?}"
			));
		}
		if after != seeded {
			return Err(format!(
				"anonymous read of {pid} left the store unequal to the model:\nafter {after:?}\nmodel {seeded:?}"
			));
		}
	}
	Ok(())
}

/// The world the logged-in-shape property reads: one post of every shape the
/// logged-in read decides on — a public live post (with its like count and
/// reply list), a `followers-only` live post and a tombstone — plus a
/// never-issued post id, an author account with a session of its own, and a
/// reader account whose session the seed leaves active, revoked or
/// never-issued.  The follow edge (reader follows author) is the seed's.
/// Returns the reader's session id, the author's session id, the public
/// post, the `followers-only` post, the tombstone, the public post's reply
/// list (newest first) and the missing post id.
fn seed_logged_in_shape_world(
	conn: &mut SqliteConnection,
	model: &mut MWorld,
	seed: &LoggedInShapeSeed,
) -> (i32, i32, i32, i32, i32, Vec<i32>, i32) {
	seed_account(conn, model, "alice", "pwalice", Visibility::Everyone);
	seed_account(conn, model, "bob", "pwbob", Visibility::Everyone);
	// The author's session is always valid; the reader's is the seed's.
	let author_sid = seed_session(conn, model, "alice", false);
	let reader_sid = match seed.session {
		0 => seed_session(conn, model, "bob", false),
		1 => seed_session(conn, model, "bob", true),
		_ => 9999,
	};
	let public = seed_post(
		conn,
		model,
		"alice",
		&format!("public{}", seed.text),
		Visibility::Everyone,
		PostStatus::Live,
		None,
	);
	let private = seed_post(
		conn,
		model,
		"alice",
		"private",
		Visibility::FollowersOnly,
		PostStatus::Live,
		None,
	);
	let tomb_visibility = if seed.tomb_visibility == 0 {
		Visibility::Everyone
	} else {
		Visibility::FollowersOnly
	};
	let tomb = seed_post(
		conn,
		model,
		"alice",
		"tomb",
		tomb_visibility,
		PostStatus::Deleted,
		None,
	);
	let mut replies = Vec::new();
	for i in 0..seed.replies {
		let rid = seed_post(
			conn,
			model,
			"alice",
			&format!("reply{i}"),
			Visibility::Everyone,
			PostStatus::Live,
			Some(public),
		);
		replies.push(rid);
	}
	replies.reverse();
	for i in 0..seed.likers {
		let name = format!("liker{i}");
		seed_account(
			conn,
			model,
			&name,
			&format!("pw{name}"),
			Visibility::Everyone,
		);
		seed_like(conn, model, public, &name);
	}
	if seed.follows {
		seed_follow(conn, model, "bob", "alice");
	}
	(reader_sid, author_sid, public, private, tomb, replies, 9999)
}

/// Read every shape the logged-in read decides on, logged in: the public
/// live post, the `followers-only` post — with and without the follow edge,
/// and by the author herself without self-follow — the tombstone and a
/// never-issued id, each under the reader's session (active, revoked or
/// never-issued), and check each answer against the model and the shape it
/// lands in: a readable post answers `returned-post` with its author, text,
/// like count and reply list; the unreadable ones answer `denied`; an
/// invalid session answers `expired` whatever the post; the answer is a post
/// exactly when the model's `can_read` says so — the decision
/// `can-read-post` makes; and the whole stored world is identical before and
/// after — the read is inert.
fn run_read_post_logged_in_shapes(seed: &LoggedInShapeSeed) -> Result<(), String> {
	let db = TempDb::new("step");
	let mut conn = connect(&db.path).unwrap();
	let mut model = MWorld::new();
	let (reader, author, public, private, tomb, replies, missing) =
		seed_logged_in_shape_world(&mut conn, &mut model, seed);

	let seeded = state_from_model(&model);
	let stored = state_from_db(&mut conn);
	if stored != seeded {
		return Err(format!(
			"the seeded store disagrees with the model:\nstored {stored:?}\nmodel {seeded:?}"
		));
	}

	let valid = seed.session == 0;
	let public_post = Outcome::ReturnedPost {
		author: "alice".to_string(),
		text: format!("public{}", seed.text),
		likes: seed.likers,
		replies: replies.clone(),
	};
	let private_post = Outcome::ReturnedPost {
		author: "alice".to_string(),
		text: "private".to_string(),
		likes: 0,
		replies: vec![],
	};
	// An invalid session is decided first (`failed-access`): whatever the
	// post, the answer is `expired`.
	let gated = |want: Outcome| if valid { want } else { Outcome::Expired };

	let expected = [
		// `read-post-logged-in`: the public post, to the reader when the
		// session is valid ...
		(reader, public, gated(public_post.clone())),
		// ... and to the author herself, whose session is always valid.
		(author, public, public_post.clone()),
		// `cant-read-post-private`: the followers-only post unlocks for the
		// reader only with the follow edge ...
		(
			reader,
			private,
			gated(if seed.follows {
				private_post.clone()
			} else {
				Outcome::Denied
			}),
		),
		// ... and never to the author without self-follow (no exemption).
		(author, private, Outcome::Denied),
		// `cant-read-post-private-deleted`: the tombstone, any visibility.
		(reader, tomb, gated(Outcome::Denied)),
		// `cant-read-post-public`: the missing post.
		(reader, missing, gated(Outcome::Denied)),
	];
	for (sid, pid, want) in expected {
		let before = state_from_db(&mut conn);
		let outcome = step(
			&mut conn,
			Command::ReadPost {
				sid: Some(sid),
				pid,
			},
		)
		.unwrap_or_else(|e| panic!("{e}"));
		let modelled = model.read_post(Some(sid), pid);
		if outcome != modelled {
			return Err(format!(
				"logged-in read of {pid} with {sid}: stored {outcome:?}, model {modelled:?}"
			));
		}
		if outcome != want {
			return Err(format!(
				"logged-in read of {pid} with {sid}: stored {outcome:?}, expected {want:?}"
			));
		}
		// `can-read-post`: the answer is a post exactly when the model's
		// `can_read` says the session can read it.
		if matches!(outcome, Outcome::ReturnedPost { .. }) != model.can_read(sid, pid) {
			return Err(format!(
				"logged-in read of {pid} with {sid}: answered {outcome:?}, but can_read is {}",
				model.can_read(sid, pid)
			));
		}
		// The read is inert: the whole stored world is identical before and
		// after, and equal to the model's.
		let after = state_from_db(&mut conn);
		if after != before {
			return Err(format!(
				"logged-in read of {pid} with {sid} changed the store:\nbefore {before:?}\nafter {after:?}"
			));
		}
		if after != seeded {
			return Err(format!(
				"logged-in read of {pid} with {sid} left the store unequal to the model:\nafter {after:?}\nmodel {seeded:?}"
			));
		}
	}
	Ok(())
}

/// Drive a scenario of anonymous reads over a world that carries every shape
/// the anonymous read denies: the setup publishes `everyone` posts, the
/// seeder adds `followers-only` posts (the `step` commands cannot produce
/// them), and the `Delete` actions tombstone posts.  Every answer is compared
/// with the model and the whole stored world with it after every step — a
/// read never changes the store, so the comparison is also the inertness
/// check.  With `restart`, the database is closed and reopened at the cut,
/// and the reads after it answer as before.
fn run_anon_read_scenario(sc: &Scenario, restart: bool) -> Result<(), String> {
	let db = TempDb::new("step");
	let mut conn = connect(&db.path).unwrap();
	let mut model = MWorld::new();
	let mut sids: Vec<i32> = Vec::new();
	let mut posts: Vec<i32> = Vec::new();

	for u in 0..sc.setup_users {
		apply_one(
			&mut conn,
			&mut model,
			&mut sids,
			&mut posts,
			&Cmd::Register(u, u + 1),
			"setup register",
		)?;
		apply_one(
			&mut conn,
			&mut model,
			&mut sids,
			&mut posts,
			&Cmd::Authenticate(u, u + 1),
			"setup login",
		)?;
	}
	for i in 0..sc.setup_posts {
		apply_one(
			&mut conn,
			&mut model,
			&mut sids,
			&mut posts,
			&Cmd::Publish(0, i, None),
			"setup post",
		)?;
	}
	// Seed `followers-only` posts — the shape the anonymous read denies that
	// the commands cannot produce — so the denial branches are hit often.
	for i in 0..sc.setup_posts % 3 {
		let pid = seed_post(
			&mut conn,
			&mut model,
			NAMES[0],
			&format!("private{i}"),
			Visibility::FollowersOnly,
			PostStatus::Live,
			None,
		);
		posts.push(pid);
	}

	for (i, cmd) in sc.actions.iter().enumerate() {
		if restart && sc.cut == Some(i) {
			// Close the database and open it again: the file holds exactly
			// what the flow stored, and the reads after the restart answer
			// as if it had not happened (the reentrancy contract).
			drop(conn);
			conn = connect(&db.path).unwrap();
			let reopened = state_from_db(&mut conn);
			if reopened != state_from_model(&model) {
				return Err(format!(
					"restart at {i}: the reopened database disagrees:\nstored {reopened:?}\nmodel {:?}",
					state_from_model(&model)
				));
			}
		}
		if !is_read_post_anon(cmd) && !is_delete(cmd) {
			continue;
		}
		// The id this step reads anonymously, resolved the way `apply_one`
		// resolves it, so the decision can be checked against the model.
		let read_pid = match cmd {
			Cmd::ReadPost(None, index) => Some(pid_of(*index, &posts)),
			_ => None,
		};
		let outcome = apply_one(
			&mut conn,
			&mut model,
			&mut sids,
			&mut posts,
			cmd,
			&format!("action {i}"),
		)?;
		// `is-post-public`: an anonymous read answers a post exactly when the
		// model's `is_public` says the post exists, is `everyone` and is live.
		if let Some(pid) = read_pid {
			let is_public = model.is_public(pid);
			if matches!(outcome, Outcome::ReturnedPost { .. }) != is_public {
				return Err(format!(
					"action {i}: anonymous read of {pid} answered {outcome:?}, but is_public is {is_public}"
				));
			}
		}
	}
	Ok(())
}

/// Drive a scenario of logged-in reads over a world that carries every shape
/// the logged-in read decides on: the setup registers and logs in the cast
/// and publishes `everyone` posts, the seeder adds `followers-only` posts
/// (the `step` commands cannot produce them), and the kept actions flip the
/// follow edges and tombstone posts.  Every answer is compared with the
/// model, a logged-in read answers a post exactly when the model's
/// `can_read` says the session can read it, and the whole stored world
/// tracks the model after every step — a read never changes the store, so
/// the comparison is also the inertness check.  With `restart`, the database
/// is closed and reopened at the cut, and the reads after it answer as
/// before.
fn run_logged_in_read_scenario(sc: &Scenario, restart: bool) -> Result<(), String> {
	let db = TempDb::new("step");
	let mut conn = connect(&db.path).unwrap();
	let mut model = MWorld::new();
	let mut sids: Vec<i32> = Vec::new();
	let mut posts: Vec<i32> = Vec::new();

	for u in 0..sc.setup_users {
		apply_one(
			&mut conn,
			&mut model,
			&mut sids,
			&mut posts,
			&Cmd::Register(u, u + 1),
			"setup register",
		)?;
		apply_one(
			&mut conn,
			&mut model,
			&mut sids,
			&mut posts,
			&Cmd::Authenticate(u, u + 1),
			"setup login",
		)?;
	}
	for i in 0..sc.setup_posts {
		apply_one(
			&mut conn,
			&mut model,
			&mut sids,
			&mut posts,
			&Cmd::Publish(0, i, None),
			"setup post",
		)?;
	}
	// Seed `followers-only` posts — the shape the logged-in read decides on
	// by the follow edge, which no command produces — so the unlock and the
	// re-lock branches are hit.
	for i in 0..sc.setup_posts % 3 {
		let pid = seed_post(
			&mut conn,
			&mut model,
			NAMES[0],
			&format!("private{i}"),
			Visibility::FollowersOnly,
			PostStatus::Live,
			None,
		);
		posts.push(pid);
	}

	for (i, cmd) in sc.actions.iter().enumerate() {
		if restart && sc.cut == Some(i) {
			// Close the database and open it again: the file holds exactly
			// what the flow stored, and the reads after the restart answer
			// as if it had not happened (the reentrancy contract).
			drop(conn);
			conn = connect(&db.path).unwrap();
			let reopened = state_from_db(&mut conn);
			if reopened != state_from_model(&model) {
				return Err(format!(
					"restart at {i}: the reopened database disagrees:\nstored {reopened:?}\nmodel {:?}",
					state_from_model(&model)
				));
			}
		}
		if !is_read_post_logged_in(cmd) && !is_follow(cmd) && !is_delete(cmd) {
			continue;
		}
		// The ids this step reads logged in, resolved the way `apply_one`
		// resolves them, so the decision can be checked against the model.
		let read = match cmd {
			Cmd::ReadPost(Some(sid), pid) => Some((sid_of(*sid, &sids), pid_of(*pid, &posts))),
			_ => None,
		};
		let outcome = apply_one(
			&mut conn,
			&mut model,
			&mut sids,
			&mut posts,
			cmd,
			&format!("action {i}"),
		)?;
		// `can-read-post`: a logged-in read answers a post exactly when the
		// model's `can_read` says the session can read it.
		if let Some((sid, pid)) = read {
			let can_read = model.can_read(sid, pid);
			if matches!(outcome, Outcome::ReturnedPost { .. }) != can_read {
				return Err(format!(
					"action {i}: logged-in read of {pid} with {sid} answered {outcome:?}, but can_read is {can_read}"
				));
			}
		}
	}
	Ok(())
}

// ---------------------------------------------------------------------------
// Timeline read invariants
// ---------------------------------------------------------------------------

/// `sub` is `xs` read in order, skipping elements — the `Sublist` relation
/// of ImplProofs.agda, the shape a timeline read has to the stored
/// newest-first list.  The same shape as the `is_sublist` in the `src/step.rs`
/// unit tests.
fn is_sublist(sub: &[i32], xs: &[i32]) -> bool {
	let mut rest = xs;
	for &n in sub {
		match rest.iter().position(|&h| h == n) {
			Some(i) => rest = &rest[i + 1..],
			None => return false,
		}
	}
	true
}

/// `pre` is an initial segment of `xs` — the `Prefix` relation of
/// ImplProofs.agda, the shape two reads of one world take between them.
fn is_prefix(pre: &[i32], xs: &[i32]) -> bool {
	xs.starts_with(pre)
}

/// Apply a timeline read, require a `returned-timeline` answer and an
/// untouched store, and hand back the ids it returned.
fn read_timeline(
	conn: &mut SqliteConnection,
	model: &mut MWorld,
	sids: &mut Vec<i32>,
	posts: &mut Vec<i32>,
	cmd: &Cmd,
	ctx: &str,
) -> Result<Vec<i32>, String> {
	let before = state_from_db(conn);
	let outcome = apply_one(conn, model, sids, posts, cmd, ctx)?;
	let xs = match outcome {
		Outcome::ReturnedTimeline(xs) => xs,
		other => return Err(format!("{ctx}: answered {other:?}, not a timeline")),
	};
	if state_from_db(conn) != before {
		return Err(format!("{ctx}: the read changed the stored world"));
	}
	Ok(xs)
}

/// The shape invariants of a returned timeline: at most `n` ids, a sublist
/// of the stored newest-first list, no duplicate id.
fn check_timeline_shape(model: &MWorld, xs: &[i32], n: usize, ctx: &str) -> Result<(), String> {
	if xs.len() > n {
		return Err(format!("{ctx}: returned {} ids for n = {n}", xs.len()));
	}
	if !is_sublist(xs, &model.timeline) {
		return Err(format!(
			"{ctx}: {xs:?} is not a sublist of the stored newest-first list {:?}",
			model.timeline
		));
	}
	let mut seen = BTreeSet::new();
	for pid in xs {
		if !seen.insert(*pid) {
			return Err(format!("{ctx}: {xs:?} repeats {pid}"));
		}
	}
	Ok(())
}

/// The membership invariant of a returned timeline: every id it keeps is one
/// its filter keeps — public for the anonymous read, readable for the
/// logged-in one, readable and by a followed author for the personal one.
fn check_timeline_membership(
	model: &MWorld,
	kind: &str,
	sid: i32,
	xs: &[i32],
	ctx: &str,
) -> Result<(), String> {
	match kind {
		"personal" => {
			let Some(user) = model.session_user(sid) else {
				return Err(format!(
					"{ctx}: the personal read with invalid session {sid} returned a timeline"
				));
			};
			for pid in xs {
				if !model.can_read(sid, *pid) {
					return Err(format!(
						"{ctx}: the personal read kept {pid}, which session {sid} cannot read"
					));
				}
				let followed = model.posts.get(pid).is_some_and(|post| {
					model.follows.contains(&(user.clone(), post.author.clone()))
				});
				if !followed {
					return Err(format!(
						"{ctx}: the personal read kept {pid}, whose author {user} does not follow"
					));
				}
			}
		}
		"global-in" => {
			for pid in xs {
				if !model.can_read(sid, *pid) {
					return Err(format!(
						"{ctx}: the logged-in read kept {pid}, which session {sid} cannot read"
					));
				}
			}
		}
		_ => {
			for pid in xs {
				if !model.is_public(*pid) {
					return Err(format!(
						"{ctx}: the anonymous read kept {pid}, which is not public and live"
					));
				}
			}
		}
	}
	Ok(())
}

/// A `take`/`filter` composition seed: the number of posts a generated
/// world holds, the keep flags deciding which pass the filter, and the two
/// truncation sizes.
#[derive(Clone, Debug)]
struct ComposeSeed {
	count: usize,
	keep: Vec<bool>,
	m: usize,
	n: usize,
}

impl Arbitrary for ComposeSeed {
	fn arbitrary(g: &mut Gen) -> Self {
		let count = usize::arbitrary(g) % 9;
		ComposeSeed {
			count,
			keep: (0..count).map(|_| bool::arbitrary(g)).collect(),
			m: usize::arbitrary(g) % 10,
			n: usize::arbitrary(g) % 10,
		}
	}
}

/// Drive a timeline scenario and check the read invariants at every step:
/// the setup registers and logs in the cast and publishes `everyone` posts,
/// the seeder adds `followers-only` posts (the `step` commands cannot
/// produce them) together with a follow edge and the posts behind it, so
/// that every read kind has a non-empty answer, then the three read kinds
/// are probed at growing `n` in one world — each answer a prefix of the
/// next, the monotonicity in `n` — read in full (`n = 1000`, past every
/// post the scenario can hold), and finally driven by the kept actions.
/// Every answer is compared with the model; every returned timeline is at
/// most `n` long, a sublist of the stored newest-first list, free of
/// duplicate ids, and keeps only ids its filter keeps; a read never changes
/// the stored world.  With `restart`, the database is closed and reopened
/// at the cut, and the stored world still tracks the model.
/// Proof: `t-take-length`, `t-take-sublist`, `t-take-mono`, `t-take-uniq`,
/// `t-filter?-sublist`, `t-filter?-∈⁺`, `t-filter?-∈⁻`, `t-filter?-uniq`,
/// `t-take-filter-sublist`, `t-take-filter²-sub`,
/// `t-timelines-anon⊑global-in`, `t-timelines-personal⊑global-in`,
/// `t-personal-timeline-∈⇒`, `t-is-public?-⇒-can-read?`,
/// `t-filter?-is-pub⊑can-read`, `t-timelines-expired`, and for the inertness
/// of the three read forms, valid or expired, `wf-global-anon-inert`,
/// `wf-global-in-inert`, `wf-global-expired-inert`, `wf-personal-inert`,
/// `wf-personal-expired-inert` and `t-access-inert`, ImplProofs.agda
/// "timeline read invariants", §15.2 and §16.2.
fn run_timeline_scenario(sc: &Scenario, restart: bool) -> Result<(), String> {
	let db = TempDb::new("step");
	let mut conn = connect(&db.path).unwrap();
	let mut model = MWorld::new();
	let mut sids: Vec<i32> = Vec::new();
	let mut posts: Vec<i32> = Vec::new();

	for u in 0..sc.setup_users {
		apply_one(
			&mut conn,
			&mut model,
			&mut sids,
			&mut posts,
			&Cmd::Register(u, u + 1),
			"setup register",
		)?;
		apply_one(
			&mut conn,
			&mut model,
			&mut sids,
			&mut posts,
			&Cmd::Authenticate(u, u + 1),
			"setup login",
		)?;
	}
	for i in 0..sc.setup_posts {
		apply_one(
			&mut conn,
			&mut model,
			&mut sids,
			&mut posts,
			&Cmd::Publish(0, i, None),
			"setup post",
		)?;
	}
	// Seed `followers-only` posts — the shape the personal read decides on by
	// the follow edge, which no command produces — so the locked and the
	// unlocked branches are both hit.
	for i in 0..sc.setup_posts % 3 {
		let pid = seed_post(
			&mut conn,
			&mut model,
			NAMES[0],
			&format!("private{i}"),
			Visibility::FollowersOnly,
			PostStatus::Live,
			None,
		);
		posts.push(pid);
	}
	// The personal read decides on the follow edge, and no setup command
	// produces one, so without an edge the personal read would answer `[]`
	// in every scenario and its invariants would be checked vacuously.
	// Seed the edge and the posts behind it: user 0 follows user 1 —
	// registered here when the scenario kept the cast to one user — and
	// user 1 authors one `everyone` post and one seeded `followers-only`
	// post, so all three read kinds have a non-empty answer in every
	// scenario.
	if sc.setup_users < 2 {
		apply_one(
			&mut conn,
			&mut model,
			&mut sids,
			&mut posts,
			&Cmd::Register(1, 2),
			"setup register",
		)?;
		apply_one(
			&mut conn,
			&mut model,
			&mut sids,
			&mut posts,
			&Cmd::Authenticate(1, 2),
			"setup login",
		)?;
	}
	apply_one(
		&mut conn,
		&mut model,
		&mut sids,
		&mut posts,
		&Cmd::Follow(0, 1),
		"setup follow",
	)?;
	apply_one(
		&mut conn,
		&mut model,
		&mut sids,
		&mut posts,
		&Cmd::Publish(1, 100, None),
		"setup post",
	)?;
	let pid = seed_post(
		&mut conn,
		&mut model,
		NAMES[1],
		"followed-private",
		Visibility::FollowersOnly,
		PostStatus::Live,
		None,
	);
	posts.push(pid);

	// The reading session: user 0's, valid since the setup and untouched so
	// far — no revocation runs before the probe.
	let reader = sid_of(0, &sids);

	// Monotone probe: for each read kind, read at `n = 0..=6` back to back in
	// one world — each answer a prefix of the next (`t-take-mono`).
	for kind in ["personal", "global-anon", "global-in"] {
		let mut prev: Option<Vec<i32>> = None;
		for n in 0..=6usize {
			let cmd = match kind {
				"personal" => Cmd::Personal(0, n),
				"global-anon" => Cmd::Global(None, n),
				_ => Cmd::Global(Some(0), n),
			};
			let ctx = format!("probe {kind} n={n}");
			let xs = read_timeline(&mut conn, &mut model, &mut sids, &mut posts, &cmd, &ctx)?;
			check_timeline_shape(&model, &xs, n, &ctx)?;
			check_timeline_membership(&model, kind, reader, &xs, &ctx)?;
			if let Some(p) = &prev
				&& !is_prefix(p, &xs)
			{
				return Err(format!(
					"probe {kind}: the read at {n} returned {xs:?}, which does not extend the read at {} {p:?}",
					n - 1
				));
			}
			prev = Some(xs);
		}
	}

	// Full reads: `n = 1000` is past every post the scenario can hold (at
	// most 4 setup posts, 4 seeded, 12 published), so each full read is its
	// read kind's whole filtered list.  The anonymous one is a sublist of
	// the logged-in one — every public post is readable — and so is the
	// personal one — its inner filter is the logged-in one's.
	const FULL_N: usize = 1000;
	let anon_full = read_timeline(
		&mut conn,
		&mut model,
		&mut sids,
		&mut posts,
		&Cmd::Global(None, FULL_N),
		"full anonymous read",
	)?;
	let logged_full = read_timeline(
		&mut conn,
		&mut model,
		&mut sids,
		&mut posts,
		&Cmd::Global(Some(0), FULL_N),
		"full logged-in read",
	)?;
	let personal_full = read_timeline(
		&mut conn,
		&mut model,
		&mut sids,
		&mut posts,
		&Cmd::Personal(0, FULL_N),
		"full personal read",
	)?;
	// Non-vacuity: the seeded follow edge and the followed author's posts
	// guarantee every full read returns something, so the membership and
	// subset checks below run on non-empty lists — the personal one in
	// particular would be empty without the edge, and its invariants
	// vacuous.
	if anon_full.is_empty() || logged_full.is_empty() || personal_full.is_empty() {
		return Err(format!(
			"full reads: the seeded world left a read vacuous: anon {anon_full:?}, logged {logged_full:?}, personal {personal_full:?}"
		));
	}
	if !is_sublist(&anon_full, &logged_full) {
		return Err(format!(
			"full reads: the anonymous one {anon_full:?} is not a sublist of the logged-in one {logged_full:?}"
		));
	}
	if !is_sublist(&personal_full, &logged_full) {
		return Err(format!(
			"full reads: the personal one {personal_full:?} is not a sublist of the logged-in one {logged_full:?}"
		));
	}
	for (kind, xs) in [
		("global-anon", &anon_full),
		("global-in", &logged_full),
		("personal", &personal_full),
	] {
		let ctx = format!("full {kind} read");
		check_timeline_shape(&model, xs, FULL_N, &ctx)?;
		check_timeline_membership(&model, kind, reader, xs, &ctx)?;
	}

	for (i, cmd) in sc.actions.iter().enumerate() {
		if restart && sc.cut == Some(i) {
			// Close the database and open it again: the file holds exactly
			// what the flow stored, and the reads after the restart answer
			// as if it had not happened (the reentrancy contract).
			drop(conn);
			conn = connect(&db.path).unwrap();
			let reopened = state_from_db(&mut conn);
			if reopened != state_from_model(&model) {
				return Err(format!(
					"restart at {i}: the reopened database disagrees:\nstored {reopened:?}\nmodel {:?}",
					state_from_model(&model)
				));
			}
		}
		if !(is_publish(cmd) || is_follow(cmd) || is_delete(cmd) || is_timelines(cmd)) {
			continue;
		}
		if !is_timelines(cmd) {
			apply_one(
				&mut conn,
				&mut model,
				&mut sids,
				&mut posts,
				cmd,
				&format!("action {i}"),
			)?;
			continue;
		}
		// A timeline read: resolve the ids the way `apply_one` does, then
		// check the shape and membership invariants of the answer.
		let (kind, sid, n) = match cmd {
			Cmd::Personal(sid, n) => ("personal", sid_of(*sid, &sids), *n),
			Cmd::Global(Some(sid), n) => ("global-in", sid_of(*sid, &sids), *n),
			Cmd::Global(None, n) => ("global-anon", 0, *n),
			_ => unreachable!("filtered to the timeline reads"),
		};
		let before = state_from_db(&mut conn);
		let outcome = apply_one(
			&mut conn,
			&mut model,
			&mut sids,
			&mut posts,
			cmd,
			&format!("action {i}"),
		)?;
		let xs = match outcome {
			Outcome::ReturnedTimeline(xs) => xs,
			// `t-timelines-expired`: the session is invalid; `apply_one`
			// already checked the expired contract.
			Outcome::Expired => continue,
			other => return Err(format!("action {i}: the timeline read answered {other:?}")),
		};
		let ctx = format!("action {i} {kind} read");
		check_timeline_shape(&model, &xs, n, &ctx)?;
		check_timeline_membership(&model, kind, sid, &xs, &ctx)?;
		if state_from_db(&mut conn) != before {
			return Err(format!("{ctx}: the read changed the stored world"));
		}
	}
	Ok(())
}

// ---------------------------------------------------------------------------
// The properties
// ---------------------------------------------------------------------------

fn is_register_logout(cmd: &Cmd) -> bool {
	matches!(
		cmd,
		Cmd::Register(..) | Cmd::Authenticate(..) | Cmd::Revoke(..)
	)
}

fn is_publish(cmd: &Cmd) -> bool {
	matches!(cmd, Cmd::Publish(..))
}

fn is_delete(cmd: &Cmd) -> bool {
	matches!(cmd, Cmd::Delete(..))
}

fn is_like_unlike(cmd: &Cmd) -> bool {
	matches!(cmd, Cmd::Like(..) | Cmd::Unlike(..))
}

fn is_follow(cmd: &Cmd) -> bool {
	matches!(cmd, Cmd::Follow(..) | Cmd::Unfollow(..))
}

fn is_timelines(cmd: &Cmd) -> bool {
	matches!(cmd, Cmd::Personal(..) | Cmd::Global(..))
}

fn is_read_post(cmd: &Cmd) -> bool {
	matches!(cmd, Cmd::ReadPost(..))
}

fn is_read_post_anon(cmd: &Cmd) -> bool {
	matches!(cmd, Cmd::ReadPost(None, _))
}

fn is_read_post_logged_in(cmd: &Cmd) -> bool {
	matches!(cmd, Cmd::ReadPost(Some(_), _))
}

// ---------------------------------------------------------------------------
// The reply list: growth and preservation
// ---------------------------------------------------------------------------

/// The payload of the reply-growth property: how many replies to publish,
/// how many of the first ones answer to the first parent (the rest to the
/// second), and whether the first parent is deleted before the final read.
#[derive(Clone, Debug)]
struct ReplyGrowthSeed {
	replies: usize,
	to_first: usize,
	delete_first: bool,
}

impl Arbitrary for ReplyGrowthSeed {
	fn arbitrary(g: &mut Gen) -> Self {
		let replies = 1 + usize::arbitrary(g) % 9;
		ReplyGrowthSeed {
			replies,
			to_first: usize::arbitrary(g) % (replies + 1),
			delete_first: bool::arbitrary(g),
		}
	}
}

/// Check the stored reply list of `pid` against the raw stored rows and the
/// ids the flow issued to it: free of the post's own id and of duplicates,
/// strictly descending — hence duplicate-free (`no-duplicate-replies`) —
/// exactly the stored children of `pid` newest first (`only-valid-replies`,
/// the soundness and the completeness half), and the issued ids newest first
/// (`successful-reply`'s prepending over an empty old list,
/// `wf-reply-growth`).
fn check_reply_list(state: &State, pid: i32, issued: &[i32], ctx: &str) -> Result<(), String> {
	let post = state
		.posts
		.get(&pid)
		.ok_or_else(|| format!("{ctx}: post {pid} is not stored"))?;
	let replies = &post.replies;
	if replies.contains(&pid) {
		return Err(format!(
			"{ctx}: the reply list of {pid} contains the post itself: {replies:?}"
		));
	}
	for w in replies.windows(2) {
		if w[0] <= w[1] {
			return Err(format!(
				"{ctx}: the reply list of {pid} is not strictly descending: {replies:?}"
			));
		}
	}
	let mut seen = BTreeSet::new();
	for rid in replies {
		if !seen.insert(*rid) {
			return Err(format!(
				"{ctx}: the reply list of {pid} repeats {rid}: {replies:?}"
			));
		}
	}
	// Sound and complete: the list is exactly the stored children of `pid`,
	// newest first — every listed reply is a stored child whose `parent` is
	// `pid`, and every stored child is listed.
	let mut children: Vec<i32> = state
		.posts
		.iter()
		.filter(|(_, p)| p.parent == Some(pid))
		.map(|(id, _)| *id)
		.collect();
	children.sort_unstable();
	children.reverse();
	if *replies != children {
		return Err(format!(
			"{ctx}: the reply list of {pid} is {replies:?}, but its stored children newest-first are {children:?}"
		));
	}
	// Growth: the ids the flow issued to this parent, newest first — the
	// parents of this flow are fresh top-level posts, so their old list is
	// empty and `reverse (wf-iota-from n k) ++ []` is all there is.
	let expected: Vec<i32> = issued.iter().rev().copied().collect();
	if *replies != expected {
		return Err(format!(
			"{ctx}: the reply list of {pid} is {replies:?}, but the flow issued {expected:?} newest first"
		));
	}
	Ok(())
}

/// The reply list grows one prepended id at a time: over two `everyone`
/// parents of alice's, publish a seed's replies split between them (the
/// first `to_first` to the first parent, the rest to the second, the authors
/// alternating), and after every publish check the stored rows: each parent's
/// reply list is the ids issued to it newest first — strictly descending,
/// hence duplicate-free — complete over the stored children, and the same
/// list a logged-in read of the parent carries.  When the seed deletes the
/// first parent, the delete flips its status and keeps the list — the
/// children stay stored and live with the tombstone as their parent — and the
/// read of the tombstone is denied.
/// Proof: `wf-reply-growth`, `wf-sord-uniq`, `wf-reply-parent-row-after`,
/// `wf-delete-replies-kept`, `t-read-post` and `t-return` in
/// ImplProofs.agda section 23.
fn run_reply_growth(seed: &ReplyGrowthSeed) -> Result<(), String> {
	let db = TempDb::new("step");
	let mut conn = connect(&db.path).unwrap();
	let mut model = MWorld::new();
	let mut sids: Vec<i32> = Vec::new();
	let mut posts: Vec<i32> = Vec::new();

	for u in 0..2 {
		let cmd = Cmd::Register(u, u + 1);
		apply_one(
			&mut conn,
			&mut model,
			&mut sids,
			&mut posts,
			&cmd,
			"setup register",
		)?;
		let cmd = Cmd::Authenticate(u, u + 1);
		apply_one(
			&mut conn,
			&mut model,
			&mut sids,
			&mut posts,
			&cmd,
			"setup login",
		)?;
	}
	// Two `everyone` parents of alice's, at index 0 and 1 of `posts`.
	let pa = match apply_one(
		&mut conn,
		&mut model,
		&mut sids,
		&mut posts,
		&Cmd::Publish(0, 100, None),
		"setup parent a",
	)? {
		Outcome::CreatedPost(pid) => pid,
		other => return Err(format!("setup parent a: answered {other:?}")),
	};
	let pb = match apply_one(
		&mut conn,
		&mut model,
		&mut sids,
		&mut posts,
		&Cmd::Publish(0, 101, None),
		"setup parent b",
	)? {
		Outcome::CreatedPost(pid) => pid,
		other => return Err(format!("setup parent b: answered {other:?}")),
	};

	let mut issued_a: Vec<i32> = Vec::new();
	let mut issued_b: Vec<i32> = Vec::new();
	for i in 0..seed.replies {
		let to_first = i < seed.to_first;
		let author = if i % 2 == 0 { 0 } else { 1 };
		// `posts` index: 0 is the first parent, 1 the second.
		let parent = if to_first { 0 } else { 1 };
		let rid = match apply_one(
			&mut conn,
			&mut model,
			&mut sids,
			&mut posts,
			&Cmd::Publish(author, i, Some(parent)),
			&format!("reply {i}"),
		)? {
			Outcome::CreatedPost(pid) => pid,
			other => return Err(format!("reply {i}: answered {other:?}, expected a post")),
		};
		if to_first {
			issued_a.push(rid);
		} else {
			issued_b.push(rid);
		}
		// After every publish: both parents' stored lists.
		let state = state_from_db(&mut conn);
		check_reply_list(&state, pa, &issued_a, &format!("after reply {i} (a)"))?;
		check_reply_list(&state, pb, &issued_b, &format!("after reply {i} (b)"))?;
		// A logged-in read of each parent carries the same list.
		for (pid, idx) in [(pa, 0), (pb, 1)] {
			let stored = state.posts[&pid].replies.clone();
			match apply_one(
				&mut conn,
				&mut model,
				&mut sids,
				&mut posts,
				&Cmd::ReadPost(Some(1), idx),
				&format!("read {pid}"),
			)? {
				Outcome::ReturnedPost { replies, .. } if replies == stored => {}
				Outcome::ReturnedPost { replies, .. } => {
					return Err(format!(
						"read of {pid}: answered {replies:?}, stored {stored:?}"
					));
				}
				other => {
					return Err(format!(
						"read of {pid}: answered {other:?}, expected the post"
					));
				}
			}
		}
	}

	if seed.delete_first {
		let before = state_from_db(&mut conn);
		match apply_one(
			&mut conn,
			&mut model,
			&mut sids,
			&mut posts,
			&Cmd::Delete(0, 0),
			"delete parent a",
		)? {
			Outcome::Success => {}
			other => {
				return Err(format!(
					"delete parent a: answered {other:?}, expected success"
				));
			}
		}
		let after = state_from_db(&mut conn);
		if after.posts[&pa].status != PostStatus::Deleted as i32 {
			return Err(format!(
				"delete parent a: status is {}, not deleted",
				after.posts[&pa].status
			));
		}
		// `delete-post` keeps the reply list: the tombstone carries exactly
		// the list it had, and the children stay stored and live with the
		// tombstone as their parent.
		if after.posts[&pa].replies != before.posts[&pa].replies {
			return Err(format!(
				"delete parent a: the reply list changed — before {:?}, after {:?}",
				before.posts[&pa].replies, after.posts[&pa].replies
			));
		}
		let children_of = |state: &State| -> BTreeSet<i32> {
			state
				.posts
				.iter()
				.filter(|(_, p)| p.parent == Some(pa))
				.map(|(id, _)| *id)
				.collect()
		};
		let children_before = children_of(&before);
		let children_after = children_of(&after);
		if children_before != children_after {
			return Err(format!(
				"delete parent a: the children changed — {children_before:?} became {children_after:?}"
			));
		}
		for id in &children_after {
			if after.posts[id].status != PostStatus::Live as i32 {
				return Err(format!("delete parent a: child {id} is not live anymore"));
			}
		}
		// The read of the tombstone is denied — no list is carried out.
		match apply_one(
			&mut conn,
			&mut model,
			&mut sids,
			&mut posts,
			&Cmd::ReadPost(Some(1), 0),
			"read tombstone",
		)? {
			Outcome::Denied => {}
			other => {
				return Err(format!(
					"read tombstone: answered {other:?}, expected denied"
				));
			}
		}
	}
	Ok(())
}

quickcheck! {
	/// Register, login and logout over a random sequence: a fresh name is
	/// stored with `everyone` visibility, a duplicate answers `signup-failed`
	/// and stores nothing, a matching password issues a fresh session, an
	/// unknown user or a wrong password answers `login-failed` and stores no
	/// session, and revoking flips the session to `revoked` while keeping its
	/// id used.
	/// Proof: `t-register-fresh`, `t-register-duplicate`, `t-login-success`,
	/// `t-login-failed`, `t-logout`, `t-access-inert` in ImplProofs.agda.
	fn prop_register_logout(sc: Scenario) -> bool {
		run_scenario(&sc, Some(is_register_logout)).unwrap_or_else(|e| panic!("{e}"));
		true
	}

	/// The `create-account` frame over a random sequence: every fresh signup
	/// stores `(password, everyone)` under its name and changes no other
	/// accessor — the accounts table gains exactly that row, while sessions,
	/// posts, follows and the timeline stay identical.
	/// Proof: `t-create-account-frame` and its frame clause
	/// `t-accs-lookup-cons-no`, ImplProofs.agda section 8.6.
	fn prop_create_account_frame(sc: Scenario) -> bool {
		run_account_frame(&sc, false).unwrap_or_else(|e| panic!("{e}"));
		true
	}

	/// The same flow with the database closed and reopened at the cut: the
	/// reopened file holds exactly what the flow stored, and the signups after
	/// the restart frame exactly their account rows as before.
	/// Proof: `t-create-account-frame` and its frame clause
	/// `t-accs-lookup-cons-no`, ImplProofs.agda section 8.6; the restart
	/// checks the reentrancy contract `boot-preserves-data` (section 1).
	fn prop_create_account_frame_restarts(sc: Scenario) -> bool {
		run_account_frame(&sc, true).unwrap_or_else(|e| panic!("{e}"));
		true
	}

	/// `failed-create-account` over a random sequence: a duplicate signup
	/// answers `signup-failed` and leaves the whole stored world — every
	/// accessor and the store itself — identical before and after.
	/// Proof: `t-register-duplicate-inert`, ImplProofs.agda section 8.6.
	fn prop_create_account_duplicate(sc: Scenario) -> bool {
		run_account_duplicate(&sc, false).unwrap_or_else(|e| panic!("{e}"));
		true
	}

	/// The same flow with the database closed and reopened at the cut: the
	/// reopened file holds exactly what the flow stored, and the duplicate
	/// signups after the restart stay inert as before.
	/// Proof: `t-register-duplicate-inert`, ImplProofs.agda section 8.6; the
	/// restart checks the reentrancy contract `boot-preserves-data`
	/// (section 1).
	fn prop_create_account_duplicate_restarts(sc: Scenario) -> bool {
		run_account_duplicate(&sc, true).unwrap_or_else(|e| panic!("{e}"));
		true
	}

	/// Publish over a random sequence: a valid session creates the post at the
	/// head of the timeline with the account's default visibility; a reply to a
	/// readable post extends its parent and takes `followers-only` from a
	/// `followers-only` parent; an unreadable parent answers `denied`; an
	/// invalid session answers `expired` and changes nothing.
	/// Proof: `t-publish-post`, `t-publish-reply`, `t-publish-reply-denied`,
	/// `t-publish-expired` in ImplProofs.agda.
	fn prop_publish(sc: Scenario) -> bool {
		run_scenario(&sc, Some(is_publish)).unwrap_or_else(|e| panic!("{e}"));
		true
	}

	/// Delete over a random sequence: the author's post becomes a tombstone
	/// (row and timeline entry kept); a missing post or a different author
	/// answers `denied`; an invalid session answers `expired`.
	/// Proof: `t-delete`, `t-delete-failed` in ImplProofs.agda.
	fn prop_delete(sc: Scenario) -> bool {
		run_scenario(&sc, Some(is_delete)).unwrap_or_else(|e| panic!("{e}"));
		true
	}

	/// Like and unlike over a random sequence: both need a readable post, are
	/// idempotent (a set), and an invalid session answers `expired`.
	/// Proof: `t-like`, `t-unlike`, `t-like-failed` in ImplProofs.agda.
	fn prop_like_unlike(sc: Scenario) -> bool {
		run_scenario(&sc, Some(is_like_unlike)).unwrap_or_else(|e| panic!("{e}"));
		true
	}

	/// Follow and unfollow over a random sequence: the edge set gains or loses
	/// one edge idempotently; following an unregistered name answers `denied`
	/// (the schema's foreign keys); an invalid session answers `expired`.
	/// Proof: `t-follow`, `t-unfollow`, `t-follow-deviation` in
	/// ImplProofs.agda.
	fn prop_follow(sc: Scenario) -> bool {
		run_scenario(&sc, Some(is_follow)).unwrap_or_else(|e| panic!("{e}"));
		true
	}

	/// Both timelines over a random sequence: the personal timeline is
	/// `take n` of the `follows-post-author` filter over the `can-read-post`
	/// filter of `newest-first`; the global one drops the author filter
	/// (anonymous reads keep only public live posts); an invalid session
	/// answers `expired`.
	/// Proof: `t-timelines`, `t-timelines-expired` in ImplProofs.agda.
	fn prop_timelines(sc: Scenario) -> bool {
		run_scenario(&sc, Some(is_timelines)).unwrap_or_else(|e| panic!("{e}"));
		true
	}

	/// The timeline read invariants over a random sequence that keeps the
	/// publishes, the follow edges, the deletes and the reads: the setup
	/// seeds a follow edge and the followed author's posts, so the three read
	/// kinds are probed at growing `n` in one world — each answer a prefix of
	/// the next — read in full, and driven by the actions; every answer is
	/// compared with the model, is at most `n` long, a sublist of the stored
	/// newest-first list, free of duplicate ids, keeps only ids its filter
	/// keeps, and leaves the stored world untouched.
	/// Proof: `t-take-length`, `t-take-sublist`, `t-take-mono`, `t-take-uniq`,
	/// `t-filter?-sublist`, `t-filter?-∈⁺`, `t-filter?-∈⁻`, `t-filter?-uniq`,
	/// `t-take-filter-sublist`, `t-take-filter²-sub`,
	/// `t-timelines-anon⊑global-in`, `t-timelines-personal⊑global-in`,
	/// `t-personal-timeline-∈⇒`, `t-is-public?-⇒-can-read?`,
	/// `t-filter?-is-pub⊑can-read`, `t-timelines-expired`, and for the
	/// inertness of the three read forms, valid or expired,
	/// `wf-global-anon-inert`, `wf-global-in-inert`,
	/// `wf-global-expired-inert`, `wf-personal-inert`,
	/// `wf-personal-expired-inert` and `t-access-inert`, ImplProofs.agda.
	fn prop_timeline_invariants(sc: Scenario) -> bool {
		run_timeline_scenario(&sc, false).unwrap_or_else(|e| panic!("{e}"));
		true
	}

	/// The same invariants over a database that is closed and reopened at the
	/// cut: the reopened file holds exactly what the flow stored, and the
	/// reads after the restart answer as before.
	/// Proof: as above, plus the reentrancy contract `boot-preserves-data`
	/// (ImplProofs.agda section 1).
	fn prop_timeline_invariants_restarts(sc: Scenario) -> bool {
		run_timeline_scenario(&sc, true).unwrap_or_else(|e| panic!("{e}"));
		true
	}

	/// The `take`/`filter` composition on a generated world's stored
	/// newest-first timeline: truncating a truncated filtered list to `n` is
	/// truncating the whole filtered list to `n`, whenever the composed read
	/// fits — the identity `t-filter?-compose-take` proves for the timeline
	/// expressions, checked here on the model's own stored list with a random
	/// keep predicate.
	/// Proof: `t-filter?-compose-take`, via `t-filter?-take-prefix`,
	/// `prefix-append` and `t-take-append`, ImplProofs.agda "timeline read
	/// invariants".
	fn prop_timeline_composition(seed: ComposeSeed) -> bool {
		let ComposeSeed { count, keep, m, n } = seed;
		// The base list is a generated world's stored newest-first timeline —
		// the same list the timeline expressions read.
		let mut model = MWorld::new();
		model.register("alice", "pw");
		let sid = match model.authenticate("alice", "pw") {
			Outcome::IssuedSession(sid) => sid,
			_ => unreachable!("a fresh account authenticates"),
		};
		for i in 0..count {
			model.publish(sid, &format!("post{i}"), None);
		}
		let posts = model.timeline.clone();
		let kept = |i: usize| keep[i];
		let inner: Vec<i32> = posts
			.iter()
			.copied()
			.take(m)
			.enumerate()
			.filter_map(|(i, p)| kept(i).then_some(p))
			.collect();
		let left: Vec<i32> = inner.iter().copied().take(n).collect();
		let right: Vec<i32> = posts
			.iter()
			.copied()
			.enumerate()
			.filter_map(|(i, p)| kept(i).then_some(p))
			.take(n)
			.collect();
		if n > inner.len() {
			return true;
		}
		if left != right {
			panic!("take {n} (filter (take {m})) = {left:?}, but take {n} (filter) = {right:?}");
		}
		true
	}

	/// Read-post over a random sequence: a logged-in read answers
	/// `returned-post` exactly for readable posts; an anonymous read only for
	/// public live ones; everything else answers `denied` or `expired` and
	/// changes nothing.
	/// Proof: `t-read-post`, `t-read-post-anonymous`, `t-read-post-failed` in
	/// ImplProofs.agda.
	fn prop_read_post(sc: Scenario) -> bool {
		run_scenario(&sc, Some(is_read_post)).unwrap_or_else(|e| panic!("{e}"));
		true
	}

	/// The anonymous read over every shape it decides on: a public live post
	/// answers `returned-post` with its author, text, like count and reply
	/// list, while the `followers-only` post, the tombstone and a never-issued
	/// id answer `denied`; the answer is a post exactly when the model's
	/// `is_public` says so, and the read leaves the whole stored world
	/// untouched.
	/// Proof: `t-read-anon-cases`, `t-read-post-anonymous`,
	/// `t-read-post-anonymous-missing` and `t-read-post-anonymous-denied` for
	/// the branches; `t-is-public-post?-iff` and the `t-is-public-post?-…`
	/// lemmas for the decision; `wf-read-anon-inert` for the inertness,
	/// ImplProofs.agda.
	fn prop_read_post_anonymous_shapes(seed: ShapeSeed) -> bool {
		run_read_post_anonymous_shapes(&seed).unwrap_or_else(|e| panic!("{e}"));
		true
	}

	/// The anonymous read over a random sequence that keeps only the
	/// anonymous reads and the deletes: every answer matches the model, the
	/// reads answer a post exactly when `is_public` says so, and the stored
	/// world tracks the model after every step.
	/// Proof: `t-read-anon-cases`, `t-read-post-anonymous`,
	/// `t-read-post-anonymous-denied`, `t-read-post-anonymous-missing` and
	/// `wf-read-anon-inert`, ImplProofs.agda.
	fn prop_read_post_anonymous(sc: Scenario) -> bool {
		run_anon_read_scenario(&sc, false).unwrap_or_else(|e| panic!("{e}"));
		true
	}

	/// The anonymous-read sequence over a database that is closed and
	/// reopened mid-scenario: the reads after the restart answer exactly as
	/// before it — the reentrancy contract over the anonymous read.
	/// Proof: `t-read-anon-cases`, `t-read-post-anonymous`,
	/// `t-read-post-anonymous-denied`, `t-read-post-anonymous-missing`,
	/// `wf-read-anon-inert` and `boot-preserves-data`, ImplProofs.agda.
	fn prop_read_post_anonymous_restarts(sc: Scenario) -> bool {
		run_anon_read_scenario(&sc, true).unwrap_or_else(|e| panic!("{e}"));
		true
	}

	/// The logged-in read over every shape it decides on: the public live
	/// post answers `returned-post` with its author, text, like count and
	/// reply list — to the reader with the follow edge on a followers-only
	/// post, and never to the author without self-follow; the tombstone, the
	/// missing post and the unreadable private one answer `denied`; an
	/// invalid session answers `expired` whatever the post; the answer is a
	/// post exactly when the model's `can_read` says so, and the read leaves
	/// the whole stored world untouched.
	/// Proof: `t-read-post-cases`, `t-read-post`, `t-read-post-failed`,
	/// `t-read-post-failed-missing` and `t-access-inert` for the branches;
	/// `t-can-read-post?-iff` for the decision; `wf-read-auth-inert` for the
	/// inertness, ImplProofs.agda.  The same branches over the wire are
	/// `tests/private_read_flow.rs`'s flow.
	fn prop_read_post_logged_in_shapes(seed: LoggedInShapeSeed) -> bool {
		run_read_post_logged_in_shapes(&seed).unwrap_or_else(|e| panic!("{e}"));
		true
	}

	/// The logged-in read over a random sequence that keeps the logged-in
	/// reads, the follow edges and the deletes: every answer matches the
	/// model, the reads answer a post exactly when `can_read` says so, and
	/// the stored world tracks the model after every step.
	/// Proof: `t-read-post-cases`, `t-read-post`, `t-read-post-failed`,
	/// `t-read-post-failed-missing`, `t-access-inert`, `t-can-read-post?-iff`
	/// and `wf-read-auth-inert`, ImplProofs.agda.  The same branches over the
	/// wire are `tests/private_read_flow.rs`'s flow.
	fn prop_read_post_logged_in(sc: Scenario) -> bool {
		run_logged_in_read_scenario(&sc, false).unwrap_or_else(|e| panic!("{e}"));
		true
	}

	/// The logged-in-read sequence over a database that is closed and
	/// reopened mid-scenario: the reads after the restart answer exactly as
	/// before it — the reentrancy contract over the logged-in read.
	/// Proof: `t-read-post-cases`, `t-read-post`, `t-read-post-failed`,
	/// `t-read-post-failed-missing`, `t-access-inert`, `t-can-read-post?-iff`,
	/// `wf-read-auth-inert` and `boot-preserves-data`, ImplProofs.agda.  The
	/// same branches over the wire are `tests/private_read_flow.rs`'s flow.
	fn prop_read_post_logged_in_restarts(sc: Scenario) -> bool {
		run_logged_in_read_scenario(&sc, true).unwrap_or_else(|e| panic!("{e}"));
		true
	}

	/// The whole action mix over a random sequence, with the `failed-access`
	/// invariant checked per step: every command whose `extract-sid` is an
	/// invalid session answers `expired`, and no non-mutating answer ever
	/// changes the stored state.
	/// Proof: `t-access-inert` in ImplProofs.agda.
	fn prop_expired_inert(sc: Scenario) -> bool {
		run_scenario(&sc, None).unwrap_or_else(|e| panic!("{e}"));
		true
	}

	/// Account creation and lookup invariants over a random auth sequence
	/// (signup, login, logout), checked after every step: the stored accounts
	/// table is exactly the records `create-account` stored — a fresh signup
	/// adds `(password, everyone)` under its name, a duplicate answers
	/// `signup-failed` and changes no answer, and no later step loses or
	/// alters an account — and every `active` stored session is owned by a
	/// created name (`only-valid-sessions`).
	/// Proof: `wf-accs-persist`, `wf-created-persists`,
	/// `wf-duplicate-inert-accs` and the `wf-valid-sessions` family in
	/// ImplProofs.agda section 11.5; the single-step shapes are
	/// `t-create-account-frame` and `t-register-duplicate-inert`.
	fn prop_account_persistence(sc: Scenario) -> bool {
		run_account_scenario(&sc, false).unwrap_or_else(|e| panic!("{e}"));
		true
	}

	/// The same flow with the database closed and reopened at the cut: the
	/// reopened file holds exactly what the flow stored — accounts and active
	/// sessions alike — and the invariants after the restart are the ones the
	/// steps keep proving.
	/// Proof: the `wf-valid-sessions` family and `wf-accs-persist`,
	/// ImplProofs.agda section 11.5; the restart checks the reentrancy
	/// contract `boot-preserves-data` (section 1).
	fn prop_account_persistence_restarts(sc: Scenario) -> bool {
		run_account_scenario(&sc, true).unwrap_or_else(|e| panic!("{e}"));
		true
	}

	/// Post-status invariants over a random sequence, checked after every
	/// step: the deleted set only grows — by at most one id, and only on a
	/// `Delete` that answered `Success` as the post's author — no other
	/// command moves a status, a created post enters `live`, and a tombstone
	/// stays a stored row.
	/// Proof: `wf-delete-status-flip`, `wf-delete-status-frame`,
	/// `wf-delete-row-idem`, `wf-like-status-frame`, `wf-unlike-status-frame`,
	/// `wf-publish-post-live`, `wf-publish-reply-live`,
	/// `wf-publish-post-status-frame` and `wf-publish-reply-status-frame` in
	/// ImplProofs.agda section 22; the per-step agreement is §8.6's
	/// post-state equations, and a failed or expired step is inert
	/// (`wf-publish-expired-inert`, `wf-delete-expired-inert`,
	/// `t-delete-failed`, §13's like/unlike inertness).
	fn prop_post_status_invariants(sc: Scenario) -> bool {
		run_status_scenario(&sc, false).unwrap_or_else(|e| panic!("{e}"));
		true
	}

	/// The same invariants with the database closed and reopened at the cut:
	/// the reopened file holds every status the flow stored — tombstones
	/// included — and the steps after the restart keep proving them.
	/// Proof: ImplProofs.agda section 22 as above; the restart checks the
	/// reentrancy contract `boot-preserves-data` (section 1).
	fn prop_post_status_persistence_restarts(sc: Scenario) -> bool {
		run_status_scenario(&sc, true).unwrap_or_else(|e| panic!("{e}"));
		true
	}

	/// The reply list grows one prepended id at a time: over two `everyone`
	/// parents, publish a seed's replies split between them and check the
	/// stored rows after every publish — each parent's list is the ids issued
	/// to it newest first, strictly descending and duplicate-free, complete
	/// over the stored children, and the same list a logged-in read carries —
	/// and when the seed deletes the first parent, the delete keeps the list
	/// and the children while the read of the tombstone is denied.
	/// Proof: `wf-reply-growth`, `wf-sord-uniq`, `wf-reply-parent-row-after`,
	/// `wf-delete-replies-kept`, `t-read-post` and `t-return`, ImplProofs.agda
	/// section 23.
	fn prop_reply_list_growth(seed: ReplyGrowthSeed) -> bool {
		run_reply_growth(&seed).unwrap_or_else(|e| panic!("{e}"));
		true
	}
}
