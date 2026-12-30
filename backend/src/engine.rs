//! The transition relation of `spec/Twitter.agda`: [`Command`], [`Result`],
//! [`extract_sid`] and [`step`].
//!
//! Every `Step` rule of the spec is mirrored here.  Two notes on the order of
//! checks:
//!
//! * `failed-access` is checked first, exactly as the spec's rules force it:
//!   any command carrying a session id that has no `ValidSession` steps to
//!   `expired` before the command's own rules can apply.
//! * The spec leaves the anonymous reading of a post that is missing,
//!   deleted, or followers-only undefined (no `Step` rule matches
//!   `read-post nothing pid` in those cases).  This implementation completes
//!   the relation with `denied`, which is what the HTTP interface's
//!   `permission-error` response expresses.
use crate::model::{
	Account, Post, PostId, PostStatus, SessionId, SessionStatus, Visibility, World, can_read_post,
	follows_post_author, is_post_public,
};

/// `Command` from the spec.
#[derive(Clone, Debug)]
pub enum Command {
	Publish {
		sid: SessionId,
		text: String,
		parent: Option<PostId>,
	},
	Delete {
		sid: SessionId,
		pid: PostId,
	},
	ReadPost {
		sid: Option<SessionId>,
		pid: PostId,
	},
	ReadPersonalTimeline {
		sid: SessionId,
		n: usize,
	},
	ReadGlobalTimeline {
		sid: Option<SessionId>,
		n: usize,
	},
	Authenticate {
		username: String,
		password: String,
	},
	RevokeToken {
		sid: SessionId,
	},
	Register {
		username: String,
		password: String,
	},
	Follow {
		sid: SessionId,
		followee: String,
	},
	Unfollow {
		sid: SessionId,
		followee: String,
	},
	Like {
		sid: SessionId,
		pid: PostId,
	},
	Unlike {
		sid: SessionId,
		pid: PostId,
	},
	TimePasses,
}

/// `Result` from the spec.
#[derive(Clone, Debug, PartialEq)]
pub enum Result {
	Success,
	Denied,
	Expired,
	LoginFailed,
	SignupFailed,
	ReturnedTimeline(Vec<PostId>),
	IssuedSession(SessionId),
	CreatedPost(PostId),
	ReturnedPost {
		author: String,
		text: String,
		likes: usize,
		replies: Vec<PostId>,
	},
}

/// `extract-sid` from the spec.
pub fn extract_sid(cmd: &Command) -> Option<SessionId> {
	match cmd {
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

/// Whether a command can change the world.  Reads never do; everything else
/// can (and the HTTP layer persists after each of them).
pub fn mutates(cmd: &Command) -> bool {
	!matches!(
		cmd,
		Command::ReadPost { .. }
			| Command::ReadPersonalTimeline { .. }
			| Command::ReadGlobalTimeline { .. }
	)
}

/// `step` from the spec: apply `cmd` to `world`, returning the updated world
/// and the `Result` of the transition.
pub fn step(world: &mut World, cmd: Command) -> Result {
	// failed-access: no command with a session id may run without a valid
	// session.
	if let Some(sid) = extract_sid(&cmd)
		&& world.valid_session(sid).is_none()
	{
		return Result::Expired;
	}

	match cmd {
		Command::Publish { sid, text, parent } => publish(world, sid, text, parent),
		Command::Delete { sid, pid } => delete(world, sid, pid),
		Command::ReadPost { sid, pid } => read_post(world, sid, pid),
		Command::ReadPersonalTimeline { sid, n } => personal_timeline(world, sid, n),
		Command::ReadGlobalTimeline { sid, n } => global_timeline(world, sid, n),
		Command::Authenticate { username, password } => authenticate(world, username, password),
		Command::RevokeToken { sid } => {
			world.sessions.insert(sid, SessionStatus::Revoked);
			Result::Success
		}
		Command::Register { username, password } => register(world, username, password),
		Command::Follow { sid, followee } => {
			let user = session_user(world, sid);
			world.follows.insert((user, followee));
			Result::Success
		}
		Command::Unfollow { sid, followee } => {
			let user = session_user(world, sid);
			world.follows.remove(&(user, followee));
			Result::Success
		}
		Command::Like { sid, pid } => set_like(world, sid, pid, true),
		Command::Unlike { sid, pid } => set_like(world, sid, pid, false),
		Command::TimePasses => {
			// session-timeout: every active session becomes revoked; nothing
			// else changes.
			for status in world.sessions.values_mut() {
				if matches!(status, SessionStatus::Active(_)) {
					*status = SessionStatus::Revoked;
				}
			}
			Result::Success
		}
	}
}

/// The username of a session already validated by `failed-access`.
fn session_user(world: &World, sid: SessionId) -> String {
	world
		.valid_session(sid)
		.expect("failed-access checked the session")
		.to_owned()
}

/// `successful-post` / `successful-reply` / `failed-reply`.
fn publish(world: &mut World, sid: SessionId, text: String, parent: Option<PostId>) -> Result {
	let user = session_user(world, sid);
	let default_visibility = world
		.account_at(&user)
		.expect("a valid session implies an account")
		.default_visibility;

	let (visibility, parent) = match parent {
		None => (default_visibility, None),
		Some(ppid) => {
			// failed-reply: the parent must be readable by the session.
			if !can_read_post(world, sid, ppid) {
				return Result::Denied;
			}
			// new-reply: a reply to a followers-only post stays followers-only;
			// a reply to a public post takes the account's default visibility.
			let visibility = match world
				.post_at(ppid)
				.expect("can_read_post implies the post exists")
				.visibility
			{
				Visibility::FollowersOnly => Visibility::FollowersOnly,
				Visibility::Everyone => default_visibility,
			};
			(visibility, Some(ppid))
		}
	};

	let pid = world.next_post_id;
	world.next_post_id += 1;
	world.posts.insert(
		pid,
		Post {
			author: user,
			text,
			visibility,
			status: PostStatus::Live,
			likes: Vec::new(),
			parent,
		},
	);
	// The spec conses `pid` onto the front of `newest-first`; with monotonic
	// ids that order is derived by `World::newest_first`.
	Result::CreatedPost(pid)
}

/// `delete-post` / `failed-delete-non-existant-post` /
/// `failed-delete-not-author`.
fn delete(world: &mut World, sid: SessionId, pid: PostId) -> Result {
	let user = session_user(world, sid);
	match world.post_at(pid) {
		None => Result::Denied,
		Some(post) => {
			if post.author != user {
				return Result::Denied;
			}
			world
				.posts
				.get_mut(&pid)
				.expect("the post was just read")
				.status = PostStatus::Deleted;
			Result::Success
		}
	}
}

/// `read-post-logged-in` / `read-post-anonymously` (and the `denied` cases).
fn read_post(world: &World, sid: Option<SessionId>, pid: PostId) -> Result {
	let readable = match sid {
		Some(sid) => can_read_post(world, sid, pid),
		None => is_post_public(world, pid),
	};
	if !readable {
		return Result::Denied;
	}
	let post = world
		.post_at(pid)
		.expect("readable implies the post exists");
	Result::ReturnedPost {
		author: post.author.clone(),
		text: post.text.clone(),
		likes: post.likes.len(),
		replies: world.replies_of(pid),
	}
}

/// `get-personal-timeline`: the first `n` posts of `newest-first` that the
/// session's user can read and follows the author of.
fn personal_timeline(world: &World, sid: SessionId, n: usize) -> Result {
	let user = session_user(world, sid);
	let mut out = Vec::new();
	for pid in world.newest_first() {
		if out.len() >= n {
			break;
		}
		if can_read_post(world, sid, pid) && follows_post_author(world, &user, pid) {
			out.push(pid);
		}
	}
	Result::ReturnedTimeline(out)
}

/// `get-private-global-timeline` / `get-public-global-timeline`.
fn global_timeline(world: &World, sid: Option<SessionId>, n: usize) -> Result {
	let mut out = Vec::new();
	for pid in world.newest_first() {
		if out.len() >= n {
			break;
		}
		let keep = match sid {
			Some(sid) => can_read_post(world, sid, pid),
			None => is_post_public(world, pid),
		};
		if keep {
			out.push(pid);
		}
	}
	Result::ReturnedTimeline(out)
}

/// `login` / `failed-login-1` / `failed-login-2`.
fn authenticate(world: &mut World, username: String, password: String) -> Result {
	match world.account_at(&username) {
		None => Result::LoginFailed,
		Some(account) => {
			if account.password != password {
				return Result::LoginFailed;
			}
			// The login rule requires `session-at before sid ≡ unused`; the
			// monotonic session counter never reuses an id, so the next one is
			// always unused.
			let sid = world.next_session_id;
			world.next_session_id += 1;
			world.sessions.insert(sid, SessionStatus::Active(username));
			Result::IssuedSession(sid)
		}
	}
}

/// `create-account` / `failed-create-account`.
fn register(world: &mut World, username: String, password: String) -> Result {
	if world.accounts.contains_key(&username) {
		return Result::SignupFailed;
	}
	world.accounts.insert(
		username,
		Account {
			password,
			default_visibility: Visibility::Everyone,
		},
	);
	Result::Success
}

/// `like-post` / `failed-like-post` / `unlike-post` / `failed-unlike-post`.
fn set_like(world: &mut World, sid: SessionId, pid: PostId, liked: bool) -> Result {
	// failed-like-post / failed-unlike-post
	if !can_read_post(world, sid, pid) {
		return Result::Denied;
	}
	let user = session_user(world, sid);
	let post = world
		.posts
		.get_mut(&pid)
		.expect("readable implies the post exists");
	if liked {
		// no-duplicate-likes: the user is added at most once.
		if !post.likes.contains(&user) {
			post.likes.push(user);
		}
	} else {
		post.likes.retain(|u| u != &user);
	}
	Result::Success
}
