//! Each test samples the theorem of the same name in `ImplProofs.agda`: from an
//! arbitrary world, an arbitrary command must take a step that the
//! specification's `Step` relation allows.  `is_step` transcribes that relation.

use std::collections::{BTreeMap, BTreeSet};

use quickcheck::{Arbitrary, Gen};
use quickcheck_macros::quickcheck;

use super::*;

#[derive(Clone, Debug, PartialEq, Eq)]
struct Account {
	password: String,
	default_followers_only: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct Post {
	author: String,
	text: String,
	followers_only: bool,
	deleted: bool,
	likes: BTreeSet<String>,
	replies: Vec<PostId>,
	parent: Option<PostId>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Session {
	Active(String),
	Revoked,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct World {
	accounts: BTreeMap<String, Account>,
	/// The owner of a revoked session is of no concern to the specification.
	sessions: BTreeMap<SessionId, Session>,
	posts: BTreeMap<PostId, Post>,
	follows: BTreeSet<(String, String)>,
	newest_first: Vec<PostId>,
}

fn chance(g: &mut Gen, percent: u32) -> bool {
	u32::arbitrary(g) % 100 < percent
}

impl Arbitrary for World {
	fn arbitrary(g: &mut Gen) -> Self {
		let mut world = Self::default();
		for _ in 0..=u8::arbitrary(g) % 4 {
			let account = Account {
				password: String::arbitrary(g),
				default_followers_only: bool::arbitrary(g),
			};
			world.accounts.insert(String::arbitrary(g), account);
		}
		let users: Vec<_> = world.accounts.keys().cloned().collect();
		for _ in 0..u8::arbitrary(g) % 6 {
			let session = if chance(g, 80) {
				Session::Active(g.choose(&users).unwrap().clone())
			} else {
				Session::Revoked
			};
			world
				.sessions
				.insert(SessionId(u128::arbitrary(g)), session);
		}
		for follower in &users {
			for followee in &users {
				if bool::arbitrary(g) {
					world.follows.insert((follower.clone(), followee.clone()));
				}
			}
			if chance(g, 20) {
				let unregistered = String::arbitrary(g);
				world.follows.insert((follower.clone(), unregistered));
			}
		}
		let mut id = 0;
		for _ in 0..u8::arbitrary(g) % 12 {
			id += 1 + u64::from(u8::arbitrary(g) % 3);
			let parent = if bool::arbitrary(g) {
				g.choose(&world.newest_first).copied()
			} else {
				None
			};
			if let Some(parent) = parent {
				let parent = world.posts.get_mut(&parent).unwrap();
				parent.replies.insert(0, PostId(id));
			}
			let post = Post {
				author: g.choose(&users).unwrap().clone(),
				text: String::arbitrary(g),
				followers_only: bool::arbitrary(g),
				deleted: chance(g, 25),
				likes: users.iter().filter(|_| chance(g, 40)).cloned().collect(),
				replies: vec![],
				parent,
			};
			world.posts.insert(PostId(id), post);
			world.newest_first.insert(0, PostId(id));
		}
		world
	}
}

/// Stands for "any x", with those that exist in the world being likely.
#[derive(Clone, Debug)]
struct Any<T> {
	index: Option<usize>,
	other: T,
}

impl<T: Arbitrary> Arbitrary for Any<T> {
	fn arbitrary(g: &mut Gen) -> Self {
		Self {
			index: chance(g, 85).then(|| usize::arbitrary(g)),
			other: T::arbitrary(g),
		}
	}
}

impl<T: Clone> Any<T> {
	fn pick<'a>(&self, existing: impl Iterator<Item = &'a T>) -> T
	where
		T: 'a,
	{
		let existing: Vec<_> = existing.collect();
		match self.index {
			Some(i) if !existing.is_empty() => existing[i % existing.len()].clone(),
			_ => self.other.clone(),
		}
	}
}

impl Any<u128> {
	fn sid(&self, world: &World) -> SessionId {
		let ids: Vec<_> = world.sessions.keys().map(|sid| sid.0).collect();
		SessionId(self.pick(ids.iter()))
	}
}

impl Any<u64> {
	fn pid(&self, world: &World) -> PostId {
		let ids: Vec<_> = world.posts.keys().map(|pid| pid.0).collect();
		PostId(self.pick(ids.iter()))
	}
}

impl Any<String> {
	fn user(&self, world: &World) -> String {
		self.pick(world.accounts.keys())
	}
}

fn key(pid: PostId) -> i64 {
	i64::try_from(pid.0).unwrap()
}

/// A database that already holds the given world.
fn database(world: &World) -> SqliteConnection {
	let mut conn = open(":memory:").unwrap();
	for (name, account) in &world.accounts {
		insert_into(accounts::table)
			.values((
				accounts::username.eq(name),
				accounts::password.eq(&account.password),
				accounts::default_followers_only.eq(account.default_followers_only),
			))
			.execute(&mut conn)
			.unwrap();
	}
	for (sid, session) in &world.sessions {
		let (owner, revoked) = match session {
			Session::Active(owner) => (owner, false),
			Session::Revoked => (world.accounts.keys().next().unwrap(), true),
		};
		insert_into(sessions::table)
			.values((
				sessions::token.eq(sid.0.to_string()),
				sessions::username.eq(owner),
				sessions::revoked.eq(revoked),
			))
			.execute(&mut conn)
			.unwrap();
	}
	for (follower, followee) in &world.follows {
		insert_into(follows::table)
			.values((
				follows::follower.eq(follower),
				follows::followee.eq(followee),
			))
			.execute(&mut conn)
			.unwrap();
	}
	for (pid, post) in &world.posts {
		insert_into(posts::table)
			.values((
				posts::id.eq(key(*pid)),
				posts::author.eq(&post.author),
				posts::text.eq(&post.text),
				posts::followers_only.eq(post.followers_only),
				posts::deleted.eq(post.deleted),
				posts::parent.eq(post.parent.map(key)),
			))
			.execute(&mut conn)
			.unwrap();
		for user in &post.likes {
			insert_into(likes::table)
				.values((likes::post.eq(key(*pid)), likes::username.eq(user)))
				.execute(&mut conn)
				.unwrap();
		}
	}
	conn
}

/// The world that a database represents: `db` in the proofs.
fn world(conn: &mut SqliteConnection) -> World {
	let mut world = World::default();
	for (name, password, default_followers_only) in accounts::table
		.load::<(String, String, bool)>(conn)
		.unwrap()
	{
		let account = Account {
			password,
			default_followers_only,
		};
		world.accounts.insert(name, account);
	}
	for (token, owner, revoked) in sessions::table
		.load::<(String, String, bool)>(conn)
		.unwrap()
	{
		let session = if revoked {
			Session::Revoked
		} else {
			Session::Active(owner)
		};
		let sid = SessionId(token.parse().unwrap());
		world.sessions.insert(sid, session);
	}
	type Row = (i64, String, String, bool, bool, Option<i64>);
	for (id, author, text, followers_only, deleted, parent) in
		posts::table.order(posts::id).load::<Row>(conn).unwrap()
	{
		let parent = parent.map(post_id);
		if let Some(parent) = parent {
			let parent = world.posts.get_mut(&parent).unwrap();
			parent.replies.insert(0, post_id(id));
		}
		let post = Post {
			author,
			text,
			followers_only,
			deleted,
			likes: BTreeSet::new(),
			replies: vec![],
			parent,
		};
		world.posts.insert(post_id(id), post);
		world.newest_first.insert(0, post_id(id));
	}
	for (id, user) in likes::table.load::<(i64, String)>(conn).unwrap() {
		let post = world.posts.get_mut(&post_id(id)).unwrap();
		post.likes.insert(user);
	}
	world.follows = follows::table
		.load::<(String, String)>(conn)
		.unwrap()
		.into_iter()
		.collect();
	world
}

impl World {
	/// `ValidSession`
	fn user(&self, sid: SessionId) -> Option<&String> {
		match self.sessions.get(&sid) {
			Some(Session::Active(user)) if self.accounts.contains_key(user) => Some(user),
			_ => None,
		}
	}

	fn follows(&self, follower: &str, followee: &str) -> bool {
		self.follows
			.contains(&(follower.to_owned(), followee.to_owned()))
	}

	/// `CanReadPost`
	fn can_read(&self, sid: SessionId, pid: PostId) -> bool {
		let (Some(user), Some(post)) = (self.user(sid), self.posts.get(&pid)) else {
			return false;
		};
		!post.deleted && (!post.followers_only || self.follows(user, &post.author))
	}

	/// `is-post-public`
	fn is_public(&self, pid: PostId) -> bool {
		self.posts
			.get(&pid)
			.is_some_and(|post| !post.deleted && !post.followers_only)
	}

	/// `return-post`
	fn returned(&self, pid: PostId) -> Outcome {
		let post = &self.posts[&pid];
		Outcome::ReturnedPost {
			author: post.author.clone(),
			text: post.text.clone(),
			likes: post.likes.len() as u64,
			replies: post.replies.clone(),
		}
	}

	fn newest(&self, len: u64, keep: impl Fn(PostId) -> bool) -> Vec<PostId> {
		let kept = self.newest_first.iter().copied().filter(|pid| keep(*pid));
		kept.take(usize::try_from(len).unwrap()).collect()
	}

	/// This world with one thing changed about it.
	fn with(&self, change: impl FnOnce(&mut Self)) -> Self {
		let mut world = self.clone();
		change(&mut world);
		world
	}
}

/// `extract-sid`
fn extract_sid(command: &Command) -> Option<SessionId> {
	match command {
		Command::Publish(sid, _, _)
		| Command::Delete(sid, _)
		| Command::ReadPersonalTimeline(sid, _)
		| Command::RevokeToken(sid)
		| Command::Follow(sid, _)
		| Command::Unfollow(sid, _)
		| Command::Like(sid, _)
		| Command::Unlike(sid, _) => Some(*sid),
		Command::ReadPost(sid, _) | Command::ReadGlobalTimeline(sid, _) => *sid,
		Command::Authenticate(..) | Command::Register(..) | Command::TimePasses => None,
	}
}

/// `Step before command after outcome`
fn is_step(before: &World, command: &Command, after: &World, outcome: &Outcome) -> bool {
	let unchanged = before == after;
	// failed-access
	if *outcome == Outcome::Expired {
		return unchanged && extract_sid(command).is_none_or(|sid| before.user(sid).is_none());
	}
	// Every other step that involves a session needs it to be valid.
	let user = match extract_sid(command) {
		None => "",
		Some(sid) => match before.user(sid) {
			None => return false,
			Some(user) => user,
		},
	};
	match (command, outcome) {
		(Command::Publish(sid, text, parent), Outcome::CreatedPost(new)) => {
			let private_parent = parent.is_some_and(|pid| {
				before
					.posts
					.get(&pid)
					.is_some_and(|post| post.followers_only)
			});
			let post = Post {
				author: user.to_owned(),
				text: text.clone(),
				followers_only: private_parent || before.accounts[user].default_followers_only,
				deleted: false,
				likes: BTreeSet::new(),
				replies: vec![],
				parent: *parent,
			};
			!before.posts.contains_key(new)
				&& parent.is_none_or(|pid| before.can_read(*sid, pid))
				&& *after
					== before.with(|w| {
						w.posts.insert(*new, post);
						w.newest_first.insert(0, *new);
						if let Some(parent) = parent {
							let parent = w.posts.get_mut(parent).unwrap();
							parent.replies.insert(0, *new);
						}
					})
		}
		(Command::Publish(sid, _, Some(parent)), Outcome::Denied) => {
			unchanged && !before.can_read(*sid, *parent)
		}
		(Command::Delete(_, pid), Outcome::Success) => {
			before.posts.get(pid).is_some_and(|p| p.author == user)
				&& *after == before.with(|w| w.posts.get_mut(pid).unwrap().deleted = true)
		}
		(Command::Delete(_, pid), Outcome::Denied) => {
			unchanged && before.posts.get(pid).is_none_or(|p| p.author != user)
		}
		(Command::ReadPost(Some(sid), pid), Outcome::Denied) => {
			unchanged && !before.can_read(*sid, *pid)
		}
		(Command::ReadPost(Some(sid), pid), Outcome::ReturnedPost { .. }) => {
			unchanged && before.can_read(*sid, *pid) && *outcome == before.returned(*pid)
		}
		(Command::ReadPost(None, pid), Outcome::ReturnedPost { .. }) => {
			unchanged && before.is_public(*pid) && *outcome == before.returned(*pid)
		}
		(Command::ReadPersonalTimeline(sid, len), Outcome::ReturnedTimeline(ids)) => {
			unchanged
				&& *ids
					== before.newest(*len, |pid| {
						before.can_read(*sid, pid)
							&& before.follows(user, &before.posts[&pid].author)
					})
		}
		(Command::ReadGlobalTimeline(Some(sid), len), Outcome::ReturnedTimeline(ids)) => {
			unchanged && *ids == before.newest(*len, |pid| before.can_read(*sid, pid))
		}
		(Command::ReadGlobalTimeline(None, len), Outcome::ReturnedTimeline(ids)) => {
			unchanged && *ids == before.newest(*len, |pid| before.is_public(pid))
		}
		(Command::Authenticate(name, password), Outcome::IssuedSession(new)) => {
			!before.sessions.contains_key(new)
				&& before
					.accounts
					.get(name)
					.is_some_and(|account| account.password == *password)
				&& *after
					== before.with(|w| {
						w.sessions.insert(*new, Session::Active(name.clone()));
					})
		}
		(Command::Authenticate(name, password), Outcome::LoginFailed) => {
			unchanged
				&& before
					.accounts
					.get(name)
					.is_none_or(|account| account.password != *password)
		}
		(Command::RevokeToken(sid), Outcome::Success) => {
			*after
				== before.with(|w| {
					w.sessions.insert(*sid, Session::Revoked);
				})
		}
		(Command::Register(name, password), Outcome::Success) => {
			let account = Account {
				password: password.clone(),
				default_followers_only: false,
			};
			!before.accounts.contains_key(name)
				&& *after
					== before.with(|w| {
						w.accounts.insert(name.clone(), account);
					})
		}
		(Command::Register(name, _), Outcome::SignupFailed) => {
			unchanged && before.accounts.contains_key(name)
		}
		(Command::Follow(_, followee), Outcome::Success) => {
			*after
				== before.with(|w| {
					w.follows.insert((user.to_owned(), followee.clone()));
				})
		}
		(Command::Unfollow(_, followee), Outcome::Success) => {
			*after
				== before.with(|w| {
					w.follows.remove(&(user.to_owned(), followee.clone()));
				})
		}
		(Command::Like(sid, pid), Outcome::Success) => {
			before.can_read(*sid, *pid)
				&& *after
					== before.with(|w| {
						let post = w.posts.get_mut(pid).unwrap();
						post.likes.insert(user.to_owned());
					})
		}
		(Command::Unlike(sid, pid), Outcome::Success) => {
			before.can_read(*sid, *pid)
				&& *after
					== before.with(|w| {
						w.posts.get_mut(pid).unwrap().likes.remove(user);
					})
		}
		(Command::Like(sid, pid) | Command::Unlike(sid, pid), Outcome::Denied) => {
			unchanged && !before.can_read(*sid, *pid)
		}
		(Command::TimePasses, Outcome::Success) => {
			*after
				== before.with(|w| {
					for session in w.sessions.values_mut() {
						*session = Session::Revoked;
					}
				})
		}
		_ => false,
	}
}

/// `Refines command`, at one particular world.
fn refines(before: &World, command: &Command) -> bool {
	let mut conn = database(before);
	assert_eq!(*before, world(&mut conn));
	let outcome = run(&mut conn, command).unwrap();
	is_step(before, command, &world(&mut conn), &outcome)
}

#[quickcheck]
fn publish_refines(w: World, sid: Any<u128>, text: String, parent: Option<Any<u64>>) -> bool {
	let parent = parent.map(|pid| pid.pid(&w));
	refines(&w, &Command::Publish(sid.sid(&w), text, parent))
}

#[quickcheck]
fn delete_refines(w: World, sid: Any<u128>, pid: Any<u64>) -> bool {
	refines(&w, &Command::Delete(sid.sid(&w), pid.pid(&w)))
}

#[quickcheck]
fn read_post_refines(w: World, viewer: Option<Any<u128>>, pid: Any<u64>) -> bool {
	let viewer = viewer.map(|sid| sid.sid(&w));
	refines(&w, &Command::ReadPost(viewer, pid.pid(&w)))
}

#[quickcheck]
fn read_personal_timeline_refines(w: World, sid: Any<u128>, len: Any<u64>) -> bool {
	let len = len.pick([0, 1, 2, 3, 20].iter());
	refines(&w, &Command::ReadPersonalTimeline(sid.sid(&w), len))
}

#[quickcheck]
fn read_global_timeline_refines(w: World, viewer: Option<Any<u128>>, len: Any<u64>) -> bool {
	let viewer = viewer.map(|sid| sid.sid(&w));
	let len = len.pick([0, 1, 2, 3, 20].iter());
	refines(&w, &Command::ReadGlobalTimeline(viewer, len))
}

#[quickcheck]
fn authenticate_refines(w: World, user: Any<String>, password: Any<String>) -> bool {
	let user = user.user(&w);
	let password = password.pick(w.accounts.get(&user).map(|a| &a.password).into_iter());
	refines(&w, &Command::Authenticate(user, password))
}

#[quickcheck]
fn revoke_token_refines(w: World, sid: Any<u128>) -> bool {
	refines(&w, &Command::RevokeToken(sid.sid(&w)))
}

#[quickcheck]
fn register_refines(w: World, user: Any<String>, known: bool, password: String) -> bool {
	let user = if known { user.user(&w) } else { user.other };
	refines(&w, &Command::Register(user, password))
}

#[quickcheck]
fn follow_refines(w: World, sid: Any<u128>, followee: Any<String>) -> bool {
	refines(&w, &Command::Follow(sid.sid(&w), followee.user(&w)))
}

#[quickcheck]
fn unfollow_refines(w: World, sid: Any<u128>, followee: Any<String>) -> bool {
	refines(&w, &Command::Unfollow(sid.sid(&w), followee.user(&w)))
}

#[quickcheck]
fn like_refines(w: World, sid: Any<u128>, pid: Any<u64>) -> bool {
	refines(&w, &Command::Like(sid.sid(&w), pid.pid(&w)))
}

#[quickcheck]
fn unlike_refines(w: World, sid: Any<u128>, pid: Any<u64>) -> bool {
	refines(&w, &Command::Unlike(sid.sid(&w), pid.pid(&w)))
}

#[quickcheck]
fn time_passes_refines(w: World) -> bool {
	refines(&w, &Command::TimePasses)
}

/// The arguments of any command, to be looked up in the world it is run in.
#[derive(Clone, Debug)]
struct AnyCommand {
	constructor: u8,
	sid: Any<u128>,
	pid: Any<u64>,
	user: Any<String>,
	text: String,
	len: u8,
	optional: bool,
}

impl Arbitrary for AnyCommand {
	fn arbitrary(g: &mut Gen) -> Self {
		Self {
			constructor: u8::arbitrary(g),
			sid: Any::arbitrary(g),
			pid: Any::arbitrary(g),
			user: Any::arbitrary(g),
			text: String::arbitrary(g),
			len: u8::arbitrary(g) % 16,
			optional: bool::arbitrary(g),
		}
	}
}

impl AnyCommand {
	fn resolve(&self, w: &World) -> Command {
		let (sid, pid) = (self.sid.sid(w), self.pid.pid(w));
		let (user, text) = (self.user.user(w), self.text.clone());
		let password = || w.accounts.get(&user).map_or("", |a| &a.password).to_owned();
		match self.constructor % 13 {
			0 => Command::Publish(sid, text, self.optional.then_some(pid)),
			1 => Command::Delete(sid, pid),
			2 => Command::ReadPost(self.optional.then_some(sid), pid),
			3 => Command::ReadPersonalTimeline(sid, self.len.into()),
			4 => Command::ReadGlobalTimeline(self.optional.then_some(sid), self.len.into()),
			5 if self.optional => Command::Authenticate(user, text),
			5 => Command::Authenticate(user.clone(), password()),
			6 => Command::RevokeToken(sid),
			7 if self.optional => Command::Register(user, text),
			7 => Command::Register(self.user.other.clone(), text),
			8 => Command::Follow(sid, user),
			9 => Command::Unfollow(sid, user),
			10 => Command::Like(sid, pid),
			11 => Command::Unlike(sid, pid),
			_ => Command::TimePasses,
		}
	}
}

/// Every command of a whole history in one database takes an allowed step.
#[quickcheck]
fn run_refines(start: World, commands: Vec<AnyCommand>) -> bool {
	let mut conn = database(&start);
	let mut before = start;
	commands.iter().all(|command| {
		let command = command.resolve(&before);
		let outcome = run(&mut conn, &command).unwrap();
		let after = world(&mut conn);
		let allowed = is_step(&before, &command, &after, &outcome);
		before = after;
		allowed
	})
}

#[quickcheck]
fn expired_justified(w: World, command: AnyCommand) -> bool {
	let command = command.resolve(&w);
	let outcome = run(&mut database(&w), &command).unwrap();
	outcome != Outcome::Expired
		|| match (extract_sid(&command), command) {
			(Some(sid), _) => w.user(sid).is_none(),
			(None, Command::ReadPost(None, pid)) => !w.is_public(pid),
			_ => false,
		}
}
