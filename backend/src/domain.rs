//! Canonical domain model and `World` invariants derived from
//! `spec/Twitter.agda:29-107`.
//!
//! `World` exposes only validated state: every construction path must go
//! through [`World::from_raw`], which validates the invariants stated in
//! `spec/Twitter.agda`. The lookup helpers match the total functions in the
//! specification: absent accounts and posts return `None`, absent sessions
//! report [`SessionStatus::Unused`], and absent follow edges return `false`.

use std::collections::{BTreeMap, BTreeSet};

use crate::session::{SessionId, SessionLookup};
use crate::tweet_summary::TweetId;
use crate::visibility::{PostView, TimelineReadWorld};

/// Post identifier in the domain model.
pub type PostId = TweetId;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Visibility {
	Everyone,
	FollowersOnly,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PostStatus {
	Live,
	Deleted,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Account {
	pub password: String,
	pub default_visibility: Visibility,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Post {
	pub author: String,
	pub text: String,
	pub visibility: Visibility,
	pub status: PostStatus,
	pub likes: Vec<String>,
	pub replies: Vec<PostId>,
	pub parent: Option<PostId>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SessionStatus {
	Unused,
	Active(String),
	Revoked,
}

/// Unvalidated contents supplied by persistence or tests.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct RawWorld {
	pub accounts: BTreeMap<String, Account>,
	pub sessions: BTreeMap<SessionId, SessionStatus>,
	pub posts: BTreeMap<PostId, Post>,
	pub follows: BTreeSet<(String, String)>,
	pub newest_first: Vec<PostId>,
	pub used_post_ids: BTreeSet<PostId>,
	pub used_session_ids: BTreeSet<SessionId>,
}

/// A typed violation of one `World` invariant (`spec/Twitter.agda:72-107`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum InvariantError {
	/// `only-used-pids`: a used post ID has no stored post.
	UsedPostIdMissing { pid: PostId },
	/// `only-used-pids`: a stored post ID is not marked used.
	PostIdNotUsed { pid: PostId },
	/// `only-used-sids`: a used session ID has status `Unused`.
	UsedSessionIdUnused { sid: SessionId },
	/// `only-used-sids`: a non-`Unused` session ID is not marked used.
	SessionIdNotUsed { sid: SessionId },
	/// `only-valid-sessions`: an active session's user has no account.
	ActiveSessionWithoutAccount { sid: SessionId, username: String },
	/// `only-valid-posts`: a timeline ID has no stored post.
	TimelinePostMissing { pid: PostId },
	/// `only-valid-replies`: a reply target does not exist.
	ReplyTargetMissing { parent: PostId, child: PostId },
	/// `only-valid-replies`: a reply child names a different parent.
	ReplyParentMismatch {
		parent: PostId,
		child: PostId,
		actual_parent: Option<PostId>,
	},
	/// `only-valid-replies`: a post lists itself as a reply child.
	ReplySelfReference { parent: PostId, child: PostId },
	/// `no-duplicate-replies`: a post repeats a reply ID.
	DuplicateReply { post: PostId, child: PostId },
	/// `no-duplicate-likes`: a post repeats a like username.
	DuplicateLike { post: PostId, username: String },
	/// `no-duplicate-posts`: `newest_first` repeats a post ID.
	DuplicateTimelinePost { pid: PostId },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct World {
	accounts: BTreeMap<String, Account>,
	sessions: BTreeMap<SessionId, SessionStatus>,
	posts: BTreeMap<PostId, Post>,
	follows: BTreeSet<(String, String)>,
	newest_first: Vec<PostId>,
	used_post_ids: BTreeSet<PostId>,
	used_session_ids: BTreeSet<SessionId>,
}

impl World {
	/// Validates `raw` against every invariant in `spec/Twitter.agda:72-107`.
	///
	/// Returns all independently detectable violations in deterministic order.
	pub fn from_raw(raw: RawWorld) -> Result<Self, Vec<InvariantError>> {
		let mut errors = Vec::new();

		// only-used-pids: used post IDs are exactly the stored post IDs.
		for &pid in &raw.used_post_ids {
			if !raw.posts.contains_key(&pid) {
				errors.push(InvariantError::UsedPostIdMissing { pid });
			}
		}
		for &pid in raw.posts.keys() {
			if !raw.used_post_ids.contains(&pid) {
				errors.push(InvariantError::PostIdNotUsed { pid });
			}
		}

		// only-used-sids: used session IDs are exactly the non-unused ones.
		for &sid in &raw.used_session_ids {
			if matches!(
				raw.sessions
					.get(&sid)
					.cloned()
					.unwrap_or(SessionStatus::Unused),
				SessionStatus::Unused
			) {
				errors.push(InvariantError::UsedSessionIdUnused { sid });
			}
		}
		for (&sid, status) in &raw.sessions {
			if !matches!(status, SessionStatus::Unused) && !raw.used_session_ids.contains(&sid) {
				errors.push(InvariantError::SessionIdNotUsed { sid });
			}
		}

		// only-valid-sessions: active sessions require an existing account.
		for (&sid, status) in &raw.sessions {
			if let SessionStatus::Active(username) = status
				&& !raw.accounts.contains_key(username)
			{
				errors.push(InvariantError::ActiveSessionWithoutAccount {
					sid,
					username: username.clone(),
				});
			}
		}

		// only-valid-posts: every newest-first entry is stored.
		for &pid in &raw.newest_first {
			if !raw.posts.contains_key(&pid) {
				errors.push(InvariantError::TimelinePostMissing { pid });
			}
		}

		// no-duplicate-replies, no-duplicate-likes, and only-valid-replies.
		for (&parent_id, parent) in &raw.posts {
			let mut seen_replies = BTreeSet::new();
			for &child_id in &parent.replies {
				if !seen_replies.insert(child_id) {
					errors.push(InvariantError::DuplicateReply {
						post: parent_id,
						child: child_id,
					});
				}
				if child_id == parent_id {
					errors.push(InvariantError::ReplySelfReference {
						parent: parent_id,
						child: child_id,
					});
					continue;
				}
				match raw.posts.get(&child_id) {
					None => errors.push(InvariantError::ReplyTargetMissing {
						parent: parent_id,
						child: child_id,
					}),
					Some(child) if child.parent != Some(parent_id) => {
						errors.push(InvariantError::ReplyParentMismatch {
							parent: parent_id,
							child: child_id,
							actual_parent: child.parent,
						});
					}
					Some(_) => {}
				}
			}

			let mut seen_likes = BTreeSet::new();
			for like in &parent.likes {
				if !seen_likes.insert(like.as_str()) {
					errors.push(InvariantError::DuplicateLike {
						post: parent_id,
						username: like.clone(),
					});
				}
			}
		}

		// no-duplicate-posts: timeline entries are unique.
		let mut seen_timeline = BTreeSet::new();
		for &pid in &raw.newest_first {
			if !seen_timeline.insert(pid) {
				errors.push(InvariantError::DuplicateTimelinePost { pid });
			}
		}

		if errors.is_empty() {
			Ok(Self {
				accounts: raw.accounts,
				sessions: raw.sessions,
				posts: raw.posts,
				follows: raw.follows,
				newest_first: raw.newest_first,
				used_post_ids: raw.used_post_ids,
				used_session_ids: raw.used_session_ids,
			})
		} else {
			Err(errors)
		}
	}

	pub fn accounts(&self) -> &BTreeMap<String, Account> {
		&self.accounts
	}

	pub fn sessions(&self) -> &BTreeMap<SessionId, SessionStatus> {
		&self.sessions
	}

	pub fn posts(&self) -> &BTreeMap<PostId, Post> {
		&self.posts
	}

	pub fn follows_set(&self) -> &BTreeSet<(String, String)> {
		&self.follows
	}

	pub fn newest_first(&self) -> &[PostId] {
		&self.newest_first
	}

	pub fn used_post_ids(&self) -> &BTreeSet<PostId> {
		&self.used_post_ids
	}

	pub fn used_session_ids(&self) -> &BTreeSet<SessionId> {
		&self.used_session_ids
	}

	pub fn account_at(&self, username: &str) -> Option<Account> {
		self.accounts.get(username).cloned()
	}

	pub fn session_status(&self, sid: SessionId) -> SessionStatus {
		self.sessions
			.get(&sid)
			.cloned()
			.unwrap_or(SessionStatus::Unused)
	}

	pub fn post(&self, pid: PostId) -> Option<&Post> {
		self.posts.get(&pid)
	}

	pub fn follows(&self, follower: &str, followee: &str) -> bool {
		self.follows
			.contains(&(follower.to_owned(), followee.to_owned()))
	}
}

impl SessionLookup for World {
	type Account = Account;

	fn session_status(&self, sid: SessionId) -> SessionStatus {
		World::session_status(self, sid)
	}

	fn account_at(&self, username: &str) -> Option<Account> {
		World::account_at(self, username)
	}
}

impl TimelineReadWorld for World {
	fn post_at(&self, id: PostId) -> Option<PostView<'_>> {
		self.post(id).map(|post| PostView {
			author: &post.author,
			visibility: post.visibility,
			status: post.status,
		})
	}

	fn follows(&self, follower: &str, followee: &str) -> bool {
		World::follows(self, follower, followee)
	}
}

/// Constructs a new top-level post from a validated session author, text, and
/// account, mirroring `new-post` (`spec/Twitter.agda:207-209`).
pub fn new_post(username: &str, text: &str, account: &Account) -> Post {
	Post {
		author: username.to_owned(),
		text: text.to_owned(),
		visibility: account.default_visibility,
		status: PostStatus::Live,
		likes: Vec::new(),
		replies: Vec::new(),
		parent: None,
	}
}

/// Constructs a new reply from a validated session author, text, account,
/// parent ID, and parent post, mirroring `new-reply`
/// (`spec/Twitter.agda:211-215`).
pub fn new_reply(
	username: &str,
	text: &str,
	account: &Account,
	parent_id: PostId,
	parent: &Post,
) -> Post {
	Post {
		author: username.to_owned(),
		text: text.to_owned(),
		visibility: match parent.visibility {
			Visibility::Everyone => account.default_visibility,
			Visibility::FollowersOnly => Visibility::FollowersOnly,
		},
		status: PostStatus::Live,
		likes: Vec::new(),
		replies: Vec::new(),
		parent: Some(parent_id),
	}
}

#[cfg(test)]
mod tests {
	use std::collections::{BTreeMap, BTreeSet};

	use quickcheck::{Arbitrary, Gen, empty_shrinker};
	use quickcheck_macros::quickcheck;

	use super::{
		Account, InvariantError, Post, PostId, PostStatus, RawWorld, SessionId, SessionStatus,
		Visibility, World, new_post, new_reply,
	};

	const USERS: [&str; 3] = ["alice", "bob", "carol"];
	const IDS: [u64; 5] = [0, 1, 2, 3, 4];

	fn visibility(g: &mut Gen) -> Visibility {
		if bool::arbitrary(g) {
			Visibility::Everyone
		} else {
			Visibility::FollowersOnly
		}
	}

	fn post_status(g: &mut Gen) -> PostStatus {
		if bool::arbitrary(g) {
			PostStatus::Live
		} else {
			PostStatus::Deleted
		}
	}

	fn session_status(g: &mut Gen) -> SessionStatus {
		match *g.choose(&[0u8, 1, 2]).expect("session table is non-empty") {
			0 => SessionStatus::Unused,
			1 => SessionStatus::Active(
				USERS[*g.choose(&[0usize, 1, 2]).expect("user table is non-empty")].to_owned(),
			),
			_ => SessionStatus::Revoked,
		}
	}

	fn choose_id(g: &mut Gen) -> PostId {
		PostId::new(
			IDS[*g
				.choose(&[0usize, 1, 2, 3, 4])
				.expect("id table is non-empty")],
		)
	}

	fn choose_sid(g: &mut Gen) -> SessionId {
		SessionId::new(
			IDS[*g
				.choose(&[0usize, 1, 2, 3, 4])
				.expect("sid table is non-empty")],
		)
	}

	fn choose_user(g: &mut Gen) -> String {
		USERS[*g.choose(&[0usize, 1, 2]).expect("user table is non-empty")].to_owned()
	}

	fn arbitrary_account(g: &mut Gen) -> Account {
		Account {
			password: String::arbitrary(g),
			default_visibility: visibility(g),
		}
	}

	fn arbitrary_post(g: &mut Gen) -> Post {
		let like_count = *g.choose(&[0usize, 1, 2, 3]).expect("like count table");
		let reply_count = *g.choose(&[0usize, 1, 2, 3]).expect("reply count table");
		Post {
			author: choose_user(g),
			text: String::arbitrary(g),
			visibility: visibility(g),
			status: post_status(g),
			likes: (0..like_count).map(|_| choose_user(g)).collect(),
			replies: (0..reply_count).map(|_| choose_id(g)).collect(),
			parent: if bool::arbitrary(g) {
				Some(choose_id(g))
			} else {
				None
			},
		}
	}

	fn arbitrary_subset_ids(g: &mut Gen) -> BTreeSet<PostId> {
		IDS.iter()
			.filter(|_| bool::arbitrary(g))
			.map(|id| PostId::new(*id))
			.collect()
	}

	fn arbitrary_subset_sids(g: &mut Gen) -> BTreeSet<SessionId> {
		IDS.iter()
			.filter(|_| bool::arbitrary(g))
			.map(|id| SessionId::new(*id))
			.collect()
	}

	fn valid_raw_world(g: &mut Gen) -> RawWorld {
		let mut accounts = BTreeMap::new();
		for user in USERS {
			if bool::arbitrary(g) {
				accounts.insert(user.to_owned(), arbitrary_account(g));
			}
		}
		let account_names: Vec<String> = accounts.keys().cloned().collect();

		let mut posts: BTreeMap<PostId, Post> = BTreeMap::new();
		for id in IDS {
			if bool::arbitrary(g) {
				posts.insert(
					PostId::new(id),
					Post {
						author: choose_user(g),
						text: String::arbitrary(g),
						visibility: visibility(g),
						status: post_status(g),
						likes: Vec::new(),
						replies: Vec::new(),
						parent: None,
					},
				);
			}
		}
		let post_ids: Vec<PostId> = posts.keys().copied().collect();

		for post in posts.values_mut() {
			let like_count = *g.choose(&[0usize, 1, 2, 3]).expect("like count table");
			let mut used = BTreeSet::new();
			for _ in 0..like_count {
				let user = choose_user(g);
				if used.insert(user.clone()) {
					post.likes.push(user);
				}
			}
		}

		for _ in 0..post_ids.len() {
			if !bool::arbitrary(g) {
				continue;
			}
			let parent = choose_id(g);
			let child = choose_id(g);
			if parent == child {
				continue;
			}
			let parent_exists = posts.contains_key(&parent);
			let child_available = posts.get(&child).is_some_and(|post| post.parent.is_none());
			let parent_can_add = posts
				.get(&parent)
				.is_some_and(|post| !post.replies.contains(&child));
			if parent_exists && child_available && parent_can_add {
				if let Some(child_post) = posts.get_mut(&child) {
					child_post.parent = Some(parent);
				}
				if let Some(parent_post) = posts.get_mut(&parent) {
					parent_post.replies.push(child);
				}
			}
		}

		let mut newest_first: Vec<PostId> = post_ids
			.iter()
			.copied()
			.filter(|_| bool::arbitrary(g))
			.collect();
		if bool::arbitrary(g) {
			newest_first.reverse();
		}

		let mut sessions = BTreeMap::new();
		for id in IDS {
			if bool::arbitrary(g) {
				let status = if !account_names.is_empty() && bool::arbitrary(g) {
					let users: Vec<String> = account_names.clone();
					let user = users[*g
						.choose(&(0..users.len()).collect::<Vec<_>>())
						.expect("account index table")]
					.clone();
					SessionStatus::Active(user)
				} else if bool::arbitrary(g) {
					SessionStatus::Unused
				} else {
					SessionStatus::Revoked
				};
				sessions.insert(SessionId::new(id), status);
			}
		}
		let used_session_ids = sessions
			.iter()
			.filter(|(_, status)| !matches!(status, SessionStatus::Unused))
			.map(|(sid, _)| *sid)
			.collect();

		let mut follows = BTreeSet::new();
		for follower in USERS {
			for followee in USERS {
				if bool::arbitrary(g) {
					follows.insert((follower.to_owned(), followee.to_owned()));
				}
			}
		}

		RawWorld {
			accounts,
			sessions,
			posts,
			follows,
			newest_first,
			used_post_ids: post_ids.into_iter().collect(),
			used_session_ids,
		}
	}

	impl Arbitrary for RawWorld {
		fn arbitrary(g: &mut Gen) -> Self {
			if bool::arbitrary(g) {
				return valid_raw_world(g);
			}

			let mut accounts = BTreeMap::new();
			for user in USERS {
				if bool::arbitrary(g) {
					accounts.insert(user.to_owned(), arbitrary_account(g));
				}
			}
			let mut sessions = BTreeMap::new();
			for id in IDS {
				if bool::arbitrary(g) {
					sessions.insert(SessionId::new(id), session_status(g));
				}
			}
			let mut posts = BTreeMap::new();
			for id in IDS {
				if bool::arbitrary(g) {
					posts.insert(PostId::new(id), arbitrary_post(g));
				}
			}
			let newest_count = *g.choose(&[0usize, 1, 2, 3, 4]).expect("newest count table");
			let newest_first = (0..newest_count).map(|_| choose_id(g)).collect();
			let mut follows = BTreeSet::new();
			for follower in USERS {
				for followee in USERS {
					if bool::arbitrary(g) {
						follows.insert((follower.to_owned(), followee.to_owned()));
					}
				}
			}

			RawWorld {
				accounts,
				sessions,
				posts,
				follows,
				newest_first,
				used_post_ids: arbitrary_subset_ids(g),
				used_session_ids: arbitrary_subset_sids(g),
			}
		}

		fn shrink(&self) -> Box<dyn Iterator<Item = Self>> {
			empty_shrinker()
		}
	}

	#[derive(Debug, Clone)]
	struct LookupProbe {
		username: String,
		sid: SessionId,
		pid: PostId,
		follower: String,
		followee: String,
	}

	impl Arbitrary for LookupProbe {
		fn arbitrary(g: &mut Gen) -> Self {
			Self {
				username: if bool::arbitrary(g) {
					choose_user(g)
				} else {
					String::arbitrary(g)
				},
				sid: if bool::arbitrary(g) {
					choose_sid(g)
				} else {
					SessionId::new(u64::arbitrary(g))
				},
				pid: if bool::arbitrary(g) {
					choose_id(g)
				} else {
					PostId::new(u64::arbitrary(g))
				},
				follower: choose_user(g),
				followee: choose_user(g),
			}
		}

		fn shrink(&self) -> Box<dyn Iterator<Item = Self>> {
			empty_shrinker()
		}
	}

	fn post(author: &str, text: &str) -> Post {
		Post {
			author: author.to_owned(),
			text: text.to_owned(),
			visibility: Visibility::Everyone,
			status: PostStatus::Live,
			likes: Vec::new(),
			replies: Vec::new(),
			parent: None,
		}
	}

	fn only_used_pids(raw: &RawWorld) -> bool {
		let post_ids: BTreeSet<PostId> = raw.posts.keys().copied().collect();
		raw.used_post_ids == post_ids
	}

	fn only_used_sids(raw: &RawWorld) -> bool {
		let used_session_ids: BTreeSet<SessionId> = raw
			.sessions
			.iter()
			.filter(|(_, status)| !matches!(status, SessionStatus::Unused))
			.map(|(sid, _)| *sid)
			.collect();
		raw.used_session_ids == used_session_ids
	}

	fn only_valid_sessions(raw: &RawWorld) -> bool {
		raw.sessions.values().all(|status| match status {
			SessionStatus::Active(username) => raw.accounts.contains_key(username),
			SessionStatus::Unused | SessionStatus::Revoked => true,
		})
	}

	fn only_valid_posts(raw: &RawWorld) -> bool {
		raw.newest_first
			.iter()
			.all(|pid| raw.posts.contains_key(pid))
	}

	fn only_valid_replies(raw: &RawWorld) -> bool {
		raw.posts.iter().all(|(parent_id, parent)| {
			parent.replies.iter().all(|child_id| {
				if child_id == parent_id {
					return false;
				}
				raw.posts
					.get(child_id)
					.is_some_and(|child| child.parent == Some(*parent_id))
			})
		})
	}

	fn no_duplicate_replies(raw: &RawWorld) -> bool {
		raw.posts.values().all(|post| {
			let unique: BTreeSet<PostId> = post.replies.iter().copied().collect();
			unique.len() == post.replies.len()
		})
	}

	fn no_duplicate_likes(raw: &RawWorld) -> bool {
		raw.posts.values().all(|post| {
			let unique: BTreeSet<&String> = post.likes.iter().collect();
			unique.len() == post.likes.len()
		})
	}

	fn no_duplicate_posts(raw: &RawWorld) -> bool {
		let unique: BTreeSet<PostId> = raw.newest_first.iter().copied().collect();
		unique.len() == raw.newest_first.len()
	}

	fn all_invariants_hold(raw: &RawWorld) -> bool {
		only_used_pids(raw)
			&& only_used_sids(raw)
			&& only_valid_sessions(raw)
			&& only_valid_posts(raw)
			&& only_valid_replies(raw)
			&& no_duplicate_replies(raw)
			&& no_duplicate_likes(raw)
			&& no_duplicate_posts(raw)
	}

	fn accepted(raw: RawWorld) -> World {
		World::from_raw(raw).expect("expected a valid raw world")
	}

	fn assert_rejected(raw: RawWorld, error: InvariantError) {
		let errors = World::from_raw(raw).expect_err("expected an invariant violation");
		assert!(errors.contains(&error), "missing {error:?} in {errors:?}");
	}

	#[test]
	fn valid_empty_world_is_accepted() {
		let world = accepted(RawWorld::default());

		assert!(world.accounts().is_empty());
		assert!(world.posts().is_empty());
		assert!(world.sessions().is_empty());
		assert!(world.newest_first().is_empty());
		assert!(world.used_post_ids().is_empty());
		assert!(world.used_session_ids().is_empty());
		assert!(world.account_at("alice").is_none());
		assert!(world.post(PostId::new(1)).is_none());
		assert_eq!(
			world.session_status(SessionId::new(1)),
			SessionStatus::Unused
		);
		assert!(!world.follows("alice", "bob"));
	}

	#[test]
	fn missing_used_post_id_is_rejected() {
		let mut raw = RawWorld::default();
		raw.posts.insert(PostId::new(1), post("alice", "hello"));

		assert_rejected(
			raw,
			InvariantError::PostIdNotUsed {
				pid: PostId::new(1),
			},
		);
	}

	#[test]
	fn extra_used_post_id_is_rejected() {
		let mut raw = RawWorld::default();
		raw.used_post_ids.insert(PostId::new(2));

		assert_rejected(
			raw,
			InvariantError::UsedPostIdMissing {
				pid: PostId::new(2),
			},
		);
	}

	#[test]
	fn deleted_post_remains_used() {
		let mut raw = RawWorld::default();
		let mut deleted = post("alice", "gone");
		deleted.status = PostStatus::Deleted;
		raw.posts.insert(PostId::new(1), deleted);
		raw.used_post_ids.insert(PostId::new(1));

		assert!(World::from_raw(raw.clone()).is_ok());

		raw.used_post_ids.clear();
		assert_rejected(
			raw,
			InvariantError::PostIdNotUsed {
				pid: PostId::new(1),
			},
		);
	}

	#[test]
	fn revoked_session_remains_used() {
		let mut raw = RawWorld::default();
		raw.sessions
			.insert(SessionId::new(1), SessionStatus::Revoked);
		raw.used_session_ids.insert(SessionId::new(1));

		assert!(World::from_raw(raw.clone()).is_ok());

		raw.used_session_ids.clear();
		assert_rejected(
			raw,
			InvariantError::SessionIdNotUsed {
				sid: SessionId::new(1),
			},
		);
	}

	#[test]
	fn extra_used_session_id_is_rejected() {
		let mut raw = RawWorld::default();
		raw.used_session_ids.insert(SessionId::new(1));

		assert_rejected(
			raw,
			InvariantError::UsedSessionIdUnused {
				sid: SessionId::new(1),
			},
		);
	}

	#[test]
	fn active_session_without_account_is_rejected() {
		let mut raw = RawWorld::default();
		raw.sessions
			.insert(SessionId::new(1), SessionStatus::Active("alice".to_owned()));
		raw.used_session_ids.insert(SessionId::new(1));

		assert_rejected(
			raw,
			InvariantError::ActiveSessionWithoutAccount {
				sid: SessionId::new(1),
				username: "alice".to_owned(),
			},
		);
	}

	#[test]
	fn missing_timeline_post_is_rejected() {
		let mut raw = RawWorld::default();
		raw.newest_first.push(PostId::new(3));

		assert_rejected(
			raw,
			InvariantError::TimelinePostMissing {
				pid: PostId::new(3),
			},
		);
	}

	#[test]
	fn duplicate_timeline_post_is_rejected() {
		let mut raw = RawWorld::default();
		raw.posts.insert(PostId::new(1), post("alice", "hello"));
		raw.used_post_ids.insert(PostId::new(1));
		raw.newest_first = vec![PostId::new(1), PostId::new(1)];

		assert_rejected(
			raw,
			InvariantError::DuplicateTimelinePost {
				pid: PostId::new(1),
			},
		);
	}

	#[test]
	fn stored_post_omitted_from_timeline_is_accepted() {
		let mut raw = RawWorld::default();
		raw.posts.insert(PostId::new(1), post("alice", "hello"));
		raw.used_post_ids.insert(PostId::new(1));

		let world = accepted(raw);
		assert!(world.newest_first().is_empty());
		assert_eq!(world.post(PostId::new(1)), Some(&post("alice", "hello")));
	}

	#[test]
	fn missing_reply_target_is_rejected() {
		let mut raw = RawWorld::default();
		let mut parent = post("alice", "parent");
		parent.replies.push(PostId::new(2));
		raw.posts.insert(PostId::new(1), parent);
		raw.used_post_ids.insert(PostId::new(1));

		assert_rejected(
			raw,
			InvariantError::ReplyTargetMissing {
				parent: PostId::new(1),
				child: PostId::new(2),
			},
		);
	}

	#[test]
	fn reply_with_wrong_parent_is_rejected() {
		let mut raw = RawWorld::default();
		let mut parent = post("alice", "parent");
		parent.replies.push(PostId::new(2));
		let mut child = post("bob", "child");
		child.parent = Some(PostId::new(3));
		raw.posts.insert(PostId::new(1), parent);
		raw.posts.insert(PostId::new(2), child);
		raw.used_post_ids.extend([PostId::new(1), PostId::new(2)]);

		assert_rejected(
			raw,
			InvariantError::ReplyParentMismatch {
				parent: PostId::new(1),
				child: PostId::new(2),
				actual_parent: Some(PostId::new(3)),
			},
		);
	}

	#[test]
	fn self_reply_is_rejected() {
		let mut raw = RawWorld::default();
		let mut parent = post("alice", "parent");
		parent.replies.push(PostId::new(1));
		raw.posts.insert(PostId::new(1), parent);
		raw.used_post_ids.insert(PostId::new(1));

		assert_rejected(
			raw,
			InvariantError::ReplySelfReference {
				parent: PostId::new(1),
				child: PostId::new(1),
			},
		);
	}

	#[test]
	fn reverse_reply_entry_is_not_required() {
		let mut raw = RawWorld::default();
		let mut child = post("bob", "child");
		child.parent = Some(PostId::new(1));
		raw.posts.insert(PostId::new(1), post("alice", "parent"));
		raw.posts.insert(PostId::new(2), child);
		raw.used_post_ids.extend([PostId::new(1), PostId::new(2)]);

		assert!(World::from_raw(raw).is_ok());
	}

	#[test]
	fn duplicate_like_is_rejected() {
		let mut raw = RawWorld::default();
		let mut liked = post("alice", "hello");
		liked.likes = vec!["bob".to_owned(), "bob".to_owned()];
		raw.posts.insert(PostId::new(1), liked);
		raw.used_post_ids.insert(PostId::new(1));

		assert_rejected(
			raw,
			InvariantError::DuplicateLike {
				post: PostId::new(1),
				username: "bob".to_owned(),
			},
		);
	}

	#[test]
	fn duplicate_reply_is_rejected() {
		let mut raw = RawWorld::default();
		let mut parent = post("alice", "parent");
		parent.replies = vec![PostId::new(2), PostId::new(2)];
		let mut child = post("bob", "child");
		child.parent = Some(PostId::new(1));
		raw.posts.insert(PostId::new(1), parent);
		raw.posts.insert(PostId::new(2), child);
		raw.used_post_ids.extend([PostId::new(1), PostId::new(2)]);

		assert_rejected(
			raw,
			InvariantError::DuplicateReply {
				post: PostId::new(1),
				child: PostId::new(2),
			},
		);
	}

	// Mirrors ImplProofs.multiple-independent-violations-not-accepted.
	#[test]
	fn multiple_independent_violations_are_rejected() {
		let mut raw = RawWorld::default();
		raw.posts.insert(PostId::new(1), post("alice", "hello"));
		raw.newest_first = vec![PostId::new(9), PostId::new(9)];

		assert!(World::from_raw(raw).is_err());
	}

	// Mirrors ImplProofs.validation-accepts-iff-invariants.
	#[quickcheck]
	fn prop_validation_accepts_iff_invariants(raw: RawWorld) -> bool {
		World::from_raw(raw.clone()).is_ok() == all_invariants_hold(&raw)
	}

	// Mirrors ImplProofs.world-accepted-implies-only-used-pids.
	#[quickcheck]
	fn prop_only_used_pids(raw: RawWorld) -> bool {
		World::from_raw(raw.clone()).is_err() || only_used_pids(&raw)
	}

	// Mirrors ImplProofs.world-accepted-implies-only-used-sids.
	#[quickcheck]
	fn prop_only_used_sids(raw: RawWorld) -> bool {
		World::from_raw(raw.clone()).is_err() || only_used_sids(&raw)
	}

	// Mirrors ImplProofs.world-accepted-implies-only-valid-sessions.
	#[quickcheck]
	fn prop_only_valid_sessions(raw: RawWorld) -> bool {
		World::from_raw(raw.clone()).is_err() || only_valid_sessions(&raw)
	}

	// Mirrors ImplProofs.world-accepted-implies-only-valid-posts.
	#[quickcheck]
	fn prop_only_valid_posts(raw: RawWorld) -> bool {
		World::from_raw(raw.clone()).is_err() || only_valid_posts(&raw)
	}

	// Mirrors ImplProofs.world-accepted-implies-only-valid-replies.
	#[quickcheck]
	fn prop_only_valid_replies(raw: RawWorld) -> bool {
		World::from_raw(raw.clone()).is_err() || only_valid_replies(&raw)
	}

	// Mirrors ImplProofs.world-accepted-implies-no-duplicate-replies.
	#[quickcheck]
	fn prop_no_duplicate_replies(raw: RawWorld) -> bool {
		World::from_raw(raw.clone()).is_err() || no_duplicate_replies(&raw)
	}

	// Mirrors ImplProofs.world-accepted-implies-no-duplicate-likes.
	#[quickcheck]
	fn prop_no_duplicate_likes(raw: RawWorld) -> bool {
		World::from_raw(raw.clone()).is_err() || no_duplicate_likes(&raw)
	}

	// Mirrors ImplProofs.world-accepted-implies-no-duplicate-posts.
	#[quickcheck]
	fn prop_no_duplicate_posts(raw: RawWorld) -> bool {
		World::from_raw(raw.clone()).is_err() || no_duplicate_posts(&raw)
	}

	// Mirrors ImplProofs.world-lookup-defaults-match-raw.
	#[quickcheck]
	fn prop_lookup_defaults_match_raw(raw: RawWorld, probe: LookupProbe) -> bool {
		let Ok(world) = World::from_raw(raw.clone()) else {
			return true;
		};
		let absent_account = !raw.accounts.contains_key(&probe.username);
		let absent_post = !raw.posts.contains_key(&probe.pid);
		let absent_session = !raw.sessions.contains_key(&probe.sid);
		let absent_follow = !raw
			.follows
			.contains(&(probe.follower.clone(), probe.followee.clone()));

		world.account_at(&probe.username) == raw.accounts.get(&probe.username).cloned()
			&& world.post(probe.pid) == raw.posts.get(&probe.pid)
			&& world.session_status(probe.sid)
				== raw
					.sessions
					.get(&probe.sid)
					.cloned()
					.unwrap_or(SessionStatus::Unused)
			&& world.follows(&probe.follower, &probe.followee)
				== raw
					.follows
					.contains(&(probe.follower.clone(), probe.followee.clone()))
			&& (!absent_account || world.account_at(&probe.username).is_none())
			&& (!absent_post || world.post(probe.pid).is_none())
			&& (!absent_session || world.session_status(probe.sid) == SessionStatus::Unused)
			&& (!absent_follow || !world.follows(&probe.follower, &probe.followee))
	}

	// Mirrors ImplProofs.world-preserves-raw-collections.
	#[quickcheck]
	fn prop_preserves_collections_and_order(raw: RawWorld) -> bool {
		let Ok(world) = World::from_raw(raw.clone()) else {
			return true;
		};

		world.newest_first() == raw.newest_first.as_slice()
			&& world.posts() == &raw.posts
			&& world.accounts() == &raw.accounts
			&& world.sessions() == &raw.sessions
			&& raw.posts.iter().all(|(pid, post)| {
				world
					.post(*pid)
					.is_some_and(|kept| kept.likes == post.likes && kept.replies == post.replies)
			}) && world.used_post_ids() == &raw.used_post_ids
			&& world.used_session_ids() == &raw.used_session_ids
			&& world.follows_set() == &raw.follows
	}

	fn choose_visibility(everyone: bool) -> Visibility {
		if everyone {
			Visibility::Everyone
		} else {
			Visibility::FollowersOnly
		}
	}

	fn account_with_visibility(default_visibility: Visibility) -> Account {
		Account {
			password: "password".to_owned(),
			default_visibility,
		}
	}

	// Mirrors ImplProofs.new-post-matches-spec: a new top-level post uses the
	// validated author and text, the account default visibility, live status,
	// empty likes and replies, and no parent.
	#[test]
	fn new_post_uses_author_text_and_account_visibility() {
		let created = new_post(
			"alice",
			"hello",
			&account_with_visibility(Visibility::FollowersOnly),
		);
		assert_eq!(
			created,
			Post {
				author: "alice".to_owned(),
				text: "hello".to_owned(),
				visibility: Visibility::FollowersOnly,
				status: PostStatus::Live,
				likes: Vec::new(),
				replies: Vec::new(),
				parent: None,
			}
		);
	}

	// Mirrors ImplProofs.new-reply-matches-spec: replying to an everyone parent
	// uses the account default visibility and records the parent ID.
	#[test]
	fn new_reply_to_everyone_parent_uses_account_default_visibility() {
		let parent_id = PostId::new(7);
		let parent = post("bob", "parent");
		let created = new_reply(
			"alice",
			"reply",
			&account_with_visibility(Visibility::FollowersOnly),
			parent_id,
			&parent,
		);
		assert_eq!(
			created,
			Post {
				author: "alice".to_owned(),
				text: "reply".to_owned(),
				visibility: Visibility::FollowersOnly,
				status: PostStatus::Live,
				likes: Vec::new(),
				replies: Vec::new(),
				parent: Some(parent_id),
			}
		);
	}

	// Mirrors ImplProofs.new-reply-matches-spec: replying to a followers-only
	// parent inherits followers-only even when the account default is everyone.
	#[test]
	fn new_reply_to_followers_only_parent_inherits_followers_only() {
		let parent_id = PostId::new(11);
		let mut parent = post("bob", "private parent");
		parent.visibility = Visibility::FollowersOnly;
		let created = new_reply(
			"alice",
			"private reply",
			&account_with_visibility(Visibility::Everyone),
			parent_id,
			&parent,
		);
		assert_eq!(
			created,
			Post {
				author: "alice".to_owned(),
				text: "private reply".to_owned(),
				visibility: Visibility::FollowersOnly,
				status: PostStatus::Live,
				likes: Vec::new(),
				replies: Vec::new(),
				parent: Some(parent_id),
			}
		);
	}

	// Mirrors ImplProofs.new-post-matches-spec.
	#[quickcheck]
	fn prop_new_post_matches_spec(username: String, text: String, everyone: bool) -> bool {
		let default_visibility = choose_visibility(everyone);
		let created = new_post(
			&username,
			&text,
			&account_with_visibility(default_visibility),
		);
		let expected = Post {
			author: username,
			text,
			visibility: default_visibility,
			status: PostStatus::Live,
			likes: Vec::new(),
			replies: Vec::new(),
			parent: None,
		};
		created == expected
	}

	// Mirrors ImplProofs.new-reply-matches-spec.
	#[quickcheck]
	fn prop_new_reply_matches_spec(
		username: String,
		text: String,
		account_everyone: bool,
		parent_everyone: bool,
		parent_id: u64,
	) -> bool {
		let account_visibility = choose_visibility(account_everyone);
		let parent_visibility = choose_visibility(parent_everyone);
		let parent_id = PostId::new(parent_id);
		let mut parent = post("bob", "parent");
		parent.visibility = parent_visibility;
		let expected_visibility = match parent_visibility {
			Visibility::Everyone => account_visibility,
			Visibility::FollowersOnly => Visibility::FollowersOnly,
		};
		let created = new_reply(
			&username,
			&text,
			&account_with_visibility(account_visibility),
			parent_id,
			&parent,
		);
		let expected = Post {
			author: username,
			text,
			visibility: expected_visibility,
			status: PostStatus::Live,
			likes: Vec::new(),
			replies: Vec::new(),
			parent: Some(parent_id),
		};
		created == expected
	}
}
