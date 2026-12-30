//! Pure model of the world described in `spec/Twitter.agda`.
//!
//! The transition function [`World::apply`] mirrors the `Step` relation of the
//! specification.  Keeping the whole state in memory makes the correspondence
//! obvious; the SQLite layer is responsible only for loading and saving it.

use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Visibility {
	Everyone,
	FollowersOnly,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PostStatus {
	Live,
	Deleted,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Account {
	pub password: String,
	pub default_visibility: Visibility,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Post {
	pub author: String,
	pub text: String,
	pub visibility: Visibility,
	pub status: PostStatus,
	pub likes: Vec<String>,
	pub replies: Vec<u64>,
	pub parent: Option<u64>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SessionStatus {
	Unused,
	Active(String),
	Revoked,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct World {
	/// Accounts never disappear, so the keys are also `used` account names.
	pub accounts: BTreeMap<String, Account>,
	/// Only used session ids are present; absent ids are `unused`.
	pub sessions: BTreeMap<u64, SessionStatus>,
	/// Only used post ids are present, including deleted posts.
	pub posts: BTreeMap<u64, Post>,
	pub follows: BTreeSet<(String, String)>,
	pub newest_first: Vec<u64>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Command {
	Publish {
		sid: u64,
		text: String,
		parent: Option<u64>,
	},
	Delete {
		sid: u64,
		pid: u64,
	},
	ReadPost {
		sid: Option<u64>,
		pid: u64,
	},
	ReadPersonalTimeline {
		sid: u64,
		len: u64,
	},
	ReadGlobalTimeline {
		sid: Option<u64>,
		len: u64,
	},
	Authenticate {
		username: String,
		password: String,
	},
	RevokeToken {
		sid: u64,
	},
	Register {
		username: String,
		password: String,
	},
	Follow {
		sid: u64,
		followee: String,
	},
	Unfollow {
		sid: u64,
		followee: String,
	},
	Like {
		sid: u64,
		pid: u64,
	},
	Unlike {
		sid: u64,
		pid: u64,
	},
	TimePasses,
}

/// Mirrors `extract-sid` in `Twitter.agda`.
pub fn extract_sid(command: &Command) -> Option<u64> {
	match command {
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
	}
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CommandResult {
	Success,
	Denied,
	Expired,
	LoginFailed,
	SignupFailed,
	ReturnedTimeline(Vec<u64>),
	IssuedSession(u64),
	CreatedPost(u64),
	ReturnedPost {
		author: String,
		text: String,
		likes: u64,
		replies: Vec<u64>,
	},
}

/// The view of a live session used by `ValidSession` and `CanReadPost`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ValidSession {
	pub username: String,
	pub account: Account,
}

/// Mirrors `new-post` in `Twitter.agda`.
pub fn new_post(author: &str, text: &str, account: &Account) -> Post {
	Post {
		author: author.to_owned(),
		text: text.to_owned(),
		visibility: account.default_visibility,
		status: PostStatus::Live,
		likes: Vec::new(),
		replies: Vec::new(),
		parent: None,
	}
}

/// Mirrors `new-reply` in `Twitter.agda`.
pub fn new_reply(
	author: &str,
	text: &str,
	account: &Account,
	parent_id: u64,
	parent: &Post,
) -> Post {
	let visibility = match parent.visibility {
		Visibility::Everyone => account.default_visibility,
		Visibility::FollowersOnly => Visibility::FollowersOnly,
	};
	Post {
		author: author.to_owned(),
		text: text.to_owned(),
		visibility,
		status: PostStatus::Live,
		likes: Vec::new(),
		replies: Vec::new(),
		parent: Some(parent_id),
	}
}

/// Mirrors `add-follower` in `Twitter.agda` on a finite set of edges.
pub fn add_follower(edges: &mut BTreeSet<(String, String)>, follower: &str, followee: &str) {
	edges.insert((follower.to_owned(), followee.to_owned()));
}

/// Mirrors `remove-follower` in `Twitter.agda` on a finite set of edges.
pub fn remove_follower(edges: &mut BTreeSet<(String, String)>, follower: &str, followee: &str) {
	edges.remove(&(follower.to_owned(), followee.to_owned()));
}

/// The post's like list after `like`: the user is present, everyone else's
/// membership is unchanged, and no duplicate is introduced.
pub fn like_list(likes: &[String], user: &str) -> Vec<String> {
	if likes.iter().any(|liked| liked == user) {
		likes.to_vec()
	} else {
		let mut next = likes.to_vec();
		next.push(user.to_owned());
		next
	}
}

/// The post's like list after `unlike`: the user is absent, everyone else's
/// membership is unchanged.
pub fn unlike_list(likes: &[String], user: &str) -> Vec<String> {
	likes
		.iter()
		.filter(|liked| liked.as_str() != user)
		.cloned()
		.collect()
}

/// Mirrors `follows-post-author` in `Twitter.agda`.
pub fn follows_post_author(world: &World, username: &str, pid: u64) -> bool {
	world
		.posts
		.get(&pid)
		.is_some_and(|post| world.follows(username, &post.author))
}

/// Mirrors `return-post` in `Twitter.agda`.
pub fn return_post(post: &Post) -> CommandResult {
	CommandResult::ReturnedPost {
		author: post.author.clone(),
		text: post.text.clone(),
		likes: post.likes.len() as u64,
		replies: post.replies.clone(),
	}
}

impl World {
	pub fn account_at(&self, username: &str) -> Option<&Account> {
		self.accounts.get(username)
	}

	pub fn session_at(&self, sid: u64) -> SessionStatus {
		self.sessions
			.get(&sid)
			.cloned()
			.unwrap_or(SessionStatus::Unused)
	}

	pub fn post_at(&self, pid: u64) -> Option<&Post> {
		self.posts.get(&pid)
	}

	pub fn follows(&self, follower: &str, followee: &str) -> bool {
		self.follows
			.contains(&(follower.to_owned(), followee.to_owned()))
	}

	/// Mirrors `ValidSession`: the session is active and its account exists.
	pub fn valid_session(&self, sid: u64) -> Option<ValidSession> {
		match self.session_at(sid) {
			SessionStatus::Active(username) => {
				let account = self.account_at(&username)?.clone();
				Some(ValidSession { username, account })
			}
			SessionStatus::Unused | SessionStatus::Revoked => None,
		}
	}

	/// Mirrors `is-post-public`.
	pub fn is_post_public(&self, pid: u64) -> bool {
		self.post_at(pid).is_some_and(|post| {
			post.visibility == Visibility::Everyone && post.status == PostStatus::Live
		})
	}

	/// Mirrors `CanReadPost` (which also requires a valid session).
	pub fn can_read_post(&self, sid: u64, pid: u64) -> bool {
		let Some(session) = self.valid_session(sid) else {
			return false;
		};
		let Some(post) = self.post_at(pid) else {
			return false;
		};
		if post.status != PostStatus::Live {
			return false;
		}
		match post.visibility {
			Visibility::Everyone => true,
			Visibility::FollowersOnly => self.follows(&session.username, &post.author),
		}
	}

	pub fn can_read_post_anonymous(&self, pid: u64) -> bool {
		self.is_post_public(pid)
	}

	fn fresh_post_id(&self) -> u64 {
		self.posts
			.keys()
			.next_back()
			.map_or(1, |id| id.saturating_add(1))
	}

	fn fresh_session_id(&self) -> u64 {
		self.sessions
			.keys()
			.next_back()
			.map_or(1, |id| id.saturating_add(1))
	}

	/// Apply one spec command.  Unsupported/malformed commands are rejected by
	/// the wire layer; every shape handled here corresponds to a `Step`.
	pub fn apply(&mut self, command: Command) -> CommandResult {
		match command {
			Command::Register { username, password } => {
				use std::collections::btree_map::Entry;
				match self.accounts.entry(username) {
					Entry::Occupied(_) => CommandResult::SignupFailed,
					Entry::Vacant(entry) => {
						entry.insert(Account {
							password,
							default_visibility: Visibility::Everyone,
						});
						CommandResult::Success
					}
				}
			}
			Command::Authenticate { username, password } => match self.accounts.get(&username) {
				Some(account) if account.password == password => {
					let sid = self.fresh_session_id();
					self.sessions.insert(sid, SessionStatus::Active(username));
					CommandResult::IssuedSession(sid)
				}
				_ => CommandResult::LoginFailed,
			},
			Command::RevokeToken { sid } => match self.session_at(sid) {
				SessionStatus::Active(_) => {
					if self.valid_session(sid).is_none() {
						return CommandResult::Expired;
					}
					self.sessions.insert(sid, SessionStatus::Revoked);
					CommandResult::Success
				}
				SessionStatus::Unused | SessionStatus::Revoked => CommandResult::Expired,
			},
			Command::Publish { sid, text, parent } => {
				let Some(session) = self.valid_session(sid) else {
					return CommandResult::Expired;
				};
				let Some(parent_id) = parent else {
					let pid = self.fresh_post_id();
					let post = new_post(&session.username, &text, &session.account);
					self.posts.insert(pid, post);
					self.newest_first.insert(0, pid);
					return CommandResult::CreatedPost(pid);
				};
				if !self.can_read_post(sid, parent_id) {
					return CommandResult::Denied;
				}
				let parent_post = self
					.post_at(parent_id)
					.expect("can_read_post checked the parent exists")
					.clone();
				let pid = self.fresh_post_id();
				let reply = new_reply(
					&session.username,
					&text,
					&session.account,
					parent_id,
					&parent_post,
				);
				self.posts.insert(pid, reply);
				self.newest_first.insert(0, pid);
				self.posts
					.get_mut(&parent_id)
					.expect("parent exists")
					.replies
					.insert(0, pid);
				CommandResult::CreatedPost(pid)
			}
			Command::Delete { sid, pid } => {
				let Some(session) = self.valid_session(sid) else {
					return CommandResult::Expired;
				};
				let Some(post) = self.posts.get(&pid) else {
					return CommandResult::Denied;
				};
				if post.author != session.username {
					return CommandResult::Denied;
				}
				self.posts.get_mut(&pid).expect("post exists").status = PostStatus::Deleted;
				CommandResult::Success
			}
			Command::ReadPost { sid, pid } => match sid {
				Some(sid) => {
					if self.valid_session(sid).is_none() {
						return CommandResult::Expired;
					}
					if !self.can_read_post(sid, pid) {
						return CommandResult::Denied;
					}
					let post = self.post_at(pid).expect("can_read_post checked existence");
					return_post(post)
				}
				None => {
					if !self.can_read_post_anonymous(pid) {
						return CommandResult::Expired;
					}
					let post = self.post_at(pid).expect("public post exists");
					return_post(post)
				}
			},
			Command::ReadPersonalTimeline { sid, len } => {
				let Some(session) = self.valid_session(sid) else {
					return CommandResult::Expired;
				};
				let ids: Vec<u64> = self
					.newest_first
					.iter()
					.copied()
					.filter(|pid| self.can_read_post(sid, *pid))
					.filter(|pid| follows_post_author(self, &session.username, *pid))
					.take(usize::try_from(len).unwrap_or(usize::MAX))
					.collect();
				CommandResult::ReturnedTimeline(ids)
			}
			Command::ReadGlobalTimeline { sid, len } => {
				let limit = usize::try_from(len).unwrap_or(usize::MAX);
				let ids: Vec<u64> = match sid {
					Some(sid) => {
						if self.valid_session(sid).is_none() {
							return CommandResult::Expired;
						}
						self.newest_first
							.iter()
							.copied()
							.filter(|pid| self.can_read_post(sid, *pid))
							.take(limit)
							.collect()
					}
					None => self
						.newest_first
						.iter()
						.copied()
						.filter(|pid| self.is_post_public(*pid))
						.take(limit)
						.collect(),
				};
				CommandResult::ReturnedTimeline(ids)
			}
			Command::Follow { sid, followee } => {
				let Some(session) = self.valid_session(sid) else {
					return CommandResult::Expired;
				};
				add_follower(&mut self.follows, &session.username, &followee);
				CommandResult::Success
			}
			Command::Unfollow { sid, followee } => {
				let Some(session) = self.valid_session(sid) else {
					return CommandResult::Expired;
				};
				remove_follower(&mut self.follows, &session.username, &followee);
				CommandResult::Success
			}
			Command::Like { sid, pid } => {
				let Some(session) = self.valid_session(sid) else {
					return CommandResult::Expired;
				};
				if !self.can_read_post(sid, pid) {
					return CommandResult::Denied;
				}
				let post = self
					.posts
					.get_mut(&pid)
					.expect("can_read_post checked existence");
				post.likes = like_list(&post.likes, &session.username);
				CommandResult::Success
			}
			Command::Unlike { sid, pid } => {
				let Some(session) = self.valid_session(sid) else {
					return CommandResult::Expired;
				};
				if !self.can_read_post(sid, pid) {
					return CommandResult::Denied;
				}
				let post = self
					.posts
					.get_mut(&pid)
					.expect("can_read_post checked existence");
				post.likes = unlike_list(&post.likes, &session.username);
				CommandResult::Success
			}
			Command::TimePasses => {
				for status in self.sessions.values_mut() {
					if matches!(status, SessionStatus::Active(_)) {
						*status = SessionStatus::Revoked;
					}
				}
				CommandResult::Success
			}
		}
	}
}
