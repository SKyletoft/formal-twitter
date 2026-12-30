//! Domain model mirroring `spec/Twitter.agda`.
//!
//! `SessionId` and `PostId` are implemented as `u64`s assigned monotonically:
//! the spec's `CreateNew` parameters (see `spec/Helpers.agda`) are realised as
//! counters that never reuse an id, so every fresh id is greater than every id
//! already in use.  Under that invariant the spec's derived structures need no
//! storage of their own:
//!
//! * `World.newest-first` is the spec's list built by consing each new post id
//!   onto the front.  With monotonically assigned ids that list is exactly the
//!   post ids in decreasing order, so [`World::newest_first`] derives it.
//! * A post's `replies` list is built the same way (each new reply is consed
//!   onto the front of its parent's list).  A reply only exists after its
//!   parent, so children always have larger ids than their parent, and the
//!   list is exactly the children's ids in decreasing order — see
//!   [`World::replies_of`].
//!
//! `World.session-at` is total in the spec (`unused`, `active user`,
//! `revoked`).  Here `unused` is the absence of an entry in
//! [`World::sessions`], so only `active`/`revoked` sessions are stored; the
//! spec's `used-session-ids` is then exactly the set of stored session ids,
//! which keeps the `only-used-sids` invariant by construction.
use std::collections::{BTreeMap, BTreeSet};

pub type PostId = u64;
pub type SessionId = u64;

/// `Visibility` from the spec.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Visibility {
	Everyone,
	FollowersOnly,
}

/// `PostStatus` from the spec.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PostStatus {
	Live,
	Deleted,
}

/// `SessionStatus` from the spec, minus `unused` (a session id that was never
/// issued is simply absent from `World::sessions`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SessionStatus {
	Active(String),
	Revoked,
}

/// `Account` from the spec.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Account {
	pub password: String,
	pub default_visibility: Visibility,
}

/// `Post` from the spec.  The spec's `replies` field is derived (see the
/// module documentation); `likes` is stored explicitly because the spec only
/// constrains it up to membership and length.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Post {
	pub author: String,
	pub text: String,
	pub visibility: Visibility,
	pub status: PostStatus,
	pub likes: Vec<String>,
	pub parent: Option<PostId>,
}

/// `World` from the spec.
#[derive(Clone, Debug, PartialEq)]
pub struct World {
	pub accounts: BTreeMap<String, Account>,
	pub sessions: BTreeMap<SessionId, SessionStatus>,
	pub posts: BTreeMap<PostId, Post>,
	pub follows: BTreeSet<(String, String)>,
	pub next_post_id: PostId,
	pub next_session_id: SessionId,
}

impl Default for World {
	fn default() -> Self {
		World {
			accounts: BTreeMap::new(),
			sessions: BTreeMap::new(),
			posts: BTreeMap::new(),
			follows: BTreeSet::new(),
			next_post_id: 1,
			next_session_id: 1,
		}
	}
}

impl World {
	/// `World.account-at`
	pub fn account_at(&self, username: &str) -> Option<&Account> {
		self.accounts.get(username)
	}

	/// `World.session-at`, with `None` standing for `unused`.
	pub fn session_at(&self, sid: SessionId) -> Option<&SessionStatus> {
		self.sessions.get(&sid)
	}

	/// `World.post-at`
	pub fn post_at(&self, pid: PostId) -> Option<&Post> {
		self.posts.get(&pid)
	}

	/// `World.follows`
	pub fn follows(&self, follower: &str, followee: &str) -> bool {
		self.follows
			.contains(&(follower.to_owned(), followee.to_owned()))
	}

	/// A `ValidSession` for `sid`: the session is `active` for some user who
	/// has an account.  Returns the username.
	pub fn valid_session(&self, sid: SessionId) -> Option<&str> {
		match self.sessions.get(&sid) {
			Some(SessionStatus::Active(user)) if self.accounts.contains_key(user) => Some(user),
			_ => None,
		}
	}

	/// `World.newest-first`: every post id, newest first.  Post ids are
	/// assigned monotonically and posts are never removed from the list, so
	/// this is exactly the decreasing order of the ids in `posts`.
	pub fn newest_first(&self) -> Vec<PostId> {
		self.posts.keys().rev().copied().collect()
	}

	/// A post's `replies`, newest first: the ids of its children in decreasing
	/// order.  See the module documentation for why this coincides with the
	/// spec's cons-built `replies` list.
	pub fn replies_of(&self, pid: PostId) -> Vec<PostId> {
		let mut replies: Vec<PostId> = self
			.posts
			.iter()
			.filter(|(_, post)| post.parent == Some(pid))
			.map(|(child, _)| *child)
			.collect();
		replies.reverse();
		replies
	}
}

/// `can-read-post` from the spec: the post exists, is live, and is visible to
/// the session's user — public posts always, followers-only posts only if the
/// user follows the author.  Requires a valid session for `sid`.
pub fn can_read_post(w: &World, sid: SessionId, pid: PostId) -> bool {
	let user = match w.valid_session(sid) {
		Some(user) => user,
		None => return false,
	};
	let post = match w.post_at(pid) {
		Some(post) => post,
		None => return false,
	};
	if post.status != PostStatus::Live {
		return false;
	}
	match post.visibility {
		Visibility::Everyone => true,
		Visibility::FollowersOnly => w.follows(user, &post.author),
	}
}

/// `is-post-public` from the spec: the post exists, is public, and is live.
pub fn is_post_public(w: &World, pid: PostId) -> bool {
	match w.post_at(pid) {
		Some(post) => post.visibility == Visibility::Everyone && post.status == PostStatus::Live,
		None => false,
	}
}

/// `follows-post-author` from the spec: the user follows the author of the
/// post; `false` when the post does not exist (spec: `nothing = false`).
pub fn follows_post_author(w: &World, user: &str, pid: PostId) -> bool {
	match w.post_at(pid) {
		Some(post) => w.follows(user, &post.author),
		None => false,
	}
}
