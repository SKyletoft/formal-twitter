use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum Visibility {
	Everyone,
	FollowersOnly,
}

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum PostStatus {
	Live,
	Deleted,
}

#[derive(Clone, PartialEq, Eq)]
pub struct Account {
	pub password: String,
	pub default_visibility: Visibility,
}

impl fmt::Debug for Account {
	fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
		f.debug_struct("Account")
			.field("password", &"<redacted>")
			.field("default_visibility", &self.default_visibility)
			.finish()
	}
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct PostId(String);

impl PostId {
	pub fn new(id: impl Into<String>) -> Self {
		Self(id.into())
	}

	pub fn as_str(&self) -> &str {
		&self.0
	}
}

impl From<String> for PostId {
	fn from(id: String) -> Self {
		Self(id)
	}
}

impl From<&str> for PostId {
	fn from(id: &str) -> Self {
		Self(id.to_owned())
	}
}

impl fmt::Display for PostId {
	fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
		f.write_str(&self.0)
	}
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SessionId(String);

impl SessionId {
	pub fn new(id: impl Into<String>) -> Self {
		Self(id.into())
	}

	pub fn as_str(&self) -> &str {
		&self.0
	}
}

impl From<String> for SessionId {
	fn from(id: String) -> Self {
		Self(id)
	}
}

impl From<&str> for SessionId {
	fn from(id: &str) -> Self {
		Self(id.to_owned())
	}
}

impl fmt::Display for SessionId {
	fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
		f.write_str(&self.0)
	}
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum SessionStatus {
	Unused,
	Active(String),
	Revoked,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Post {
	pub author: String,
	pub text: String,
	pub visibility: Visibility,
	pub status: PostStatus,
	pub likes: Vec<String>,
	pub replies: Vec<PostId>,
	pub parent: Option<PostId>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum WorldInvariantError {
	/// `only-used-sids`: `Unused` is encoded by absence and must never be stored.
	OnlyUsedSessions { session: SessionId },
	/// `only-valid-sessions`: an active session must name an existing account.
	OnlyValidSessions {
		session: SessionId,
		username: String,
	},
	/// `only-valid-posts`: every `newest-first` id must name an existing post.
	OnlyValidPosts { post: PostId },
	/// `only-valid-replies`: a listed reply must exist, match its parent, and not be
	/// the parent itself.
	OnlyValidReplies { parent: PostId, child: PostId },
	/// `no-duplicate-replies`: a post's reply list must contain no duplicates.
	NoDuplicateReplies { post: PostId, reply: PostId },
	/// `no-duplicate-likes`: a post's like list must contain no duplicates.
	NoDuplicateLikes { post: PostId, like: String },
	/// `no-duplicate-posts`: `newest-first` must contain no duplicates.
	NoDuplicatePosts { post: PostId },
}

/// The complete state of the Twitter model.
///
/// The spec exposes `account-at`, `session-at`, `post-at`, `follows`,
/// `newest-first`, and the derived `used-post-ids` / `used-session-ids`.
/// Here the finite maps and sets encode the partial functions, absent keys
/// represent `nothing`, and an absent session represents `SessionStatus::Unused`.
///
/// `used-post-ids` and `used-session-ids` are exactly the keys of `posts` and
/// `sessions`: the spec has no transition that removes a post entry or returns a
/// used session to `unused`. If the commented-out dead-post reaping transition is
/// enabled later, this representation must be revisited.
#[derive(Clone, PartialEq, Eq)]
pub struct World {
	accounts: BTreeMap<String, Account>,
	sessions: BTreeMap<SessionId, SessionStatus>,
	posts: BTreeMap<PostId, Post>,
	follows: BTreeSet<(String, String)>,
	newest_first: Vec<PostId>,
}

impl fmt::Debug for World {
	fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
		f.debug_struct("World")
			.field("accounts", &self.accounts)
			.field("sessions", &self.sessions)
			.field("posts", &self.posts)
			.field("follows", &self.follows)
			.field("newest_first", &self.newest_first)
			.finish()
	}
}

impl World {
	pub fn empty() -> Self {
		Self {
			accounts: BTreeMap::new(),
			sessions: BTreeMap::new(),
			posts: BTreeMap::new(),
			follows: BTreeSet::new(),
			newest_first: Vec::new(),
		}
	}

	pub fn try_new(
		accounts: BTreeMap<String, Account>,
		sessions: BTreeMap<SessionId, SessionStatus>,
		posts: BTreeMap<PostId, Post>,
		follows: BTreeSet<(String, String)>,
		newest_first: Vec<PostId>,
	) -> Result<Self, WorldInvariantError> {
		let world = Self {
			accounts,
			sessions,
			posts,
			follows,
			newest_first,
		};
		world.validate()?;
		Ok(world)
	}

	pub fn validate(&self) -> Result<(), WorldInvariantError> {
		self.validate_only_used_sessions()?;
		self.validate_only_valid_sessions()?;
		self.validate_only_valid_posts()?;
		self.validate_only_valid_replies()?;
		self.validate_no_duplicate_replies()?;
		self.validate_no_duplicate_likes()?;
		self.validate_no_duplicate_posts()?;
		Ok(())
	}

	fn validate_only_used_sessions(&self) -> Result<(), WorldInvariantError> {
		for (session, status) in &self.sessions {
			if matches!(status, SessionStatus::Unused) {
				return Err(WorldInvariantError::OnlyUsedSessions {
					session: session.clone(),
				});
			}
		}
		Ok(())
	}

	fn validate_only_valid_sessions(&self) -> Result<(), WorldInvariantError> {
		for (session, status) in &self.sessions {
			if let SessionStatus::Active(username) = status
				&& !self.accounts.contains_key(username)
			{
				return Err(WorldInvariantError::OnlyValidSessions {
					session: session.clone(),
					username: username.clone(),
				});
			}
		}
		Ok(())
	}

	fn validate_only_valid_posts(&self) -> Result<(), WorldInvariantError> {
		for post in &self.newest_first {
			if !self.posts.contains_key(post) {
				return Err(WorldInvariantError::OnlyValidPosts { post: post.clone() });
			}
		}
		Ok(())
	}

	fn validate_only_valid_replies(&self) -> Result<(), WorldInvariantError> {
		for (parent_id, parent) in &self.posts {
			for child_id in &parent.replies {
				let Some(child) = self.posts.get(child_id) else {
					return Err(WorldInvariantError::OnlyValidReplies {
						parent: parent_id.clone(),
						child: child_id.clone(),
					});
				};
				if child_id == parent_id || child.parent.as_ref() != Some(parent_id) {
					return Err(WorldInvariantError::OnlyValidReplies {
						parent: parent_id.clone(),
						child: child_id.clone(),
					});
				}
			}
		}
		Ok(())
	}

	fn validate_no_duplicate_replies(&self) -> Result<(), WorldInvariantError> {
		for (post_id, post) in &self.posts {
			let mut seen = BTreeSet::new();
			for reply in &post.replies {
				if !seen.insert(reply) {
					return Err(WorldInvariantError::NoDuplicateReplies {
						post: post_id.clone(),
						reply: reply.clone(),
					});
				}
			}
		}
		Ok(())
	}

	fn validate_no_duplicate_likes(&self) -> Result<(), WorldInvariantError> {
		for (post_id, post) in &self.posts {
			let mut seen = BTreeSet::new();
			for like in &post.likes {
				if !seen.insert(like) {
					return Err(WorldInvariantError::NoDuplicateLikes {
						post: post_id.clone(),
						like: like.clone(),
					});
				}
			}
		}
		Ok(())
	}

	fn validate_no_duplicate_posts(&self) -> Result<(), WorldInvariantError> {
		let mut seen = BTreeSet::new();
		for post_id in &self.newest_first {
			if !seen.insert(post_id) {
				return Err(WorldInvariantError::NoDuplicatePosts {
					post: post_id.clone(),
				});
			}
		}
		Ok(())
	}

	pub fn account_at(&self, username: &str) -> Option<&Account> {
		self.accounts.get(username)
	}

	pub fn session_at(&self, session: &SessionId) -> SessionStatus {
		self.sessions
			.get(session)
			.cloned()
			.unwrap_or(SessionStatus::Unused)
	}

	pub fn post_at(&self, post: &PostId) -> Option<&Post> {
		self.posts.get(post)
	}

	pub fn follows(&self, follower: &str, followee: &str) -> bool {
		self.follows
			.contains(&(follower.to_owned(), followee.to_owned()))
	}

	pub fn newest_first(&self) -> &[PostId] {
		&self.newest_first
	}

	pub fn accounts(&self) -> impl Iterator<Item = (&str, &Account)> {
		self.accounts
			.iter()
			.map(|(username, account)| (username.as_str(), account))
	}

	pub fn posts(&self) -> impl Iterator<Item = (&PostId, &Post)> {
		self.posts.iter()
	}

	pub fn sessions(&self) -> impl Iterator<Item = (&SessionId, &SessionStatus)> {
		self.sessions.iter()
	}

	pub fn used_post_ids(&self) -> impl Iterator<Item = &PostId> {
		self.posts.keys()
	}

	pub fn used_session_ids(&self) -> impl Iterator<Item = &SessionId> {
		self.sessions.keys()
	}
}

#[cfg(test)]
mod tests {
	use quickcheck::{Arbitrary, Gen};
	use quickcheck_macros::quickcheck;

	use super::*;

	fn live_post(author: &str) -> Post {
		Post {
			author: author.to_owned(),
			text: String::new(),
			visibility: Visibility::Everyone,
			status: PostStatus::Live,
			likes: Vec::new(),
			replies: Vec::new(),
			parent: None,
		}
	}

	fn try_new(
		accounts: BTreeMap<String, Account>,
		sessions: BTreeMap<SessionId, SessionStatus>,
		posts: BTreeMap<PostId, Post>,
		follows: BTreeSet<(String, String)>,
		newest_first: Vec<PostId>,
	) -> Result<World, WorldInvariantError> {
		World::try_new(accounts, sessions, posts, follows, newest_first)
	}

	#[test]
	fn empty_world_validates() {
		let world = World::empty();
		assert_eq!(world.validate(), Ok(()));
		assert!(world.accounts().next().is_none());
		assert!(world.posts().next().is_none());
		assert!(world.sessions().next().is_none());
		assert!(world.newest_first().is_empty());
		assert!(world.account_at("alice").is_none());
		assert!(world.post_at(&PostId::new("p")).is_none());
		assert_eq!(
			world.session_at(&SessionId::new("s")),
			SessionStatus::Unused
		);
		assert!(!world.follows("alice", "bob"));
	}

	#[test]
	fn only_used_sids_rejects_stored_unused_session() {
		let session = SessionId::new("s1");
		let sessions = BTreeMap::from([(session.clone(), SessionStatus::Unused)]);
		let result = try_new(
			BTreeMap::new(),
			sessions,
			BTreeMap::new(),
			BTreeSet::new(),
			Vec::new(),
		);
		assert_eq!(
			result,
			Err(WorldInvariantError::OnlyUsedSessions { session })
		);
	}

	#[test]
	fn only_valid_sessions_rejects_active_session_without_account() {
		let session = SessionId::new("s1");
		let username = "ghost".to_owned();
		let sessions = BTreeMap::from([(session.clone(), SessionStatus::Active(username.clone()))]);
		let result = try_new(
			BTreeMap::new(),
			sessions,
			BTreeMap::new(),
			BTreeSet::new(),
			Vec::new(),
		);
		assert_eq!(
			result,
			Err(WorldInvariantError::OnlyValidSessions { session, username })
		);
	}

	#[test]
	fn only_valid_posts_rejects_unknown_timeline_post() {
		let post = PostId::new("p1");
		let result = try_new(
			BTreeMap::new(),
			BTreeMap::new(),
			BTreeMap::new(),
			BTreeSet::new(),
			vec![post.clone()],
		);
		assert_eq!(result, Err(WorldInvariantError::OnlyValidPosts { post }));
	}

	#[test]
	fn only_valid_replies_rejects_missing_child() {
		let parent = PostId::new("p1");
		let child = PostId::new("p2");
		let mut parent_post = live_post("alice");
		parent_post.replies.push(child.clone());
		let posts = BTreeMap::from([(parent.clone(), parent_post)]);
		let result = try_new(
			BTreeMap::new(),
			BTreeMap::new(),
			posts,
			BTreeSet::new(),
			Vec::new(),
		);
		assert_eq!(
			result,
			Err(WorldInvariantError::OnlyValidReplies { parent, child })
		);
	}

	#[test]
	fn only_valid_replies_rejects_child_with_wrong_parent() {
		let parent = PostId::new("p1");
		let child = PostId::new("p2");
		let mut parent_post = live_post("alice");
		parent_post.replies.push(child.clone());
		let child_post = live_post("bob");
		let posts = BTreeMap::from([(parent.clone(), parent_post), (child.clone(), child_post)]);
		let result = try_new(
			BTreeMap::new(),
			BTreeMap::new(),
			posts,
			BTreeSet::new(),
			Vec::new(),
		);
		assert_eq!(
			result,
			Err(WorldInvariantError::OnlyValidReplies { parent, child })
		);
	}

	#[test]
	fn only_valid_replies_rejects_self_reply() {
		let post_id = PostId::new("p1");
		let mut post = live_post("alice");
		post.parent = Some(post_id.clone());
		post.replies.push(post_id.clone());
		let posts = BTreeMap::from([(post_id.clone(), post)]);
		let result = try_new(
			BTreeMap::new(),
			BTreeMap::new(),
			posts,
			BTreeSet::new(),
			Vec::new(),
		);
		assert_eq!(
			result,
			Err(WorldInvariantError::OnlyValidReplies {
				parent: post_id.clone(),
				child: post_id,
			})
		);
	}

	#[test]
	fn no_duplicate_replies_rejected() {
		let parent = PostId::new("p1");
		let child = PostId::new("p2");
		let mut parent_post = live_post("alice");
		parent_post.replies = vec![child.clone(), child.clone()];
		let mut child_post = live_post("bob");
		child_post.parent = Some(parent.clone());
		let posts = BTreeMap::from([(parent.clone(), parent_post), (child.clone(), child_post)]);
		let result = try_new(
			BTreeMap::new(),
			BTreeMap::new(),
			posts,
			BTreeSet::new(),
			Vec::new(),
		);
		assert_eq!(
			result,
			Err(WorldInvariantError::NoDuplicateReplies {
				post: parent,
				reply: child
			})
		);
	}

	#[test]
	fn no_duplicate_likes_rejected() {
		let post_id = PostId::new("p1");
		let mut post = live_post("alice");
		post.likes = vec!["bob".to_owned(), "bob".to_owned()];
		let posts = BTreeMap::from([(post_id.clone(), post)]);
		let result = try_new(
			BTreeMap::new(),
			BTreeMap::new(),
			posts,
			BTreeSet::new(),
			Vec::new(),
		);
		assert_eq!(
			result,
			Err(WorldInvariantError::NoDuplicateLikes {
				post: post_id,
				like: "bob".to_owned(),
			})
		);
	}

	#[test]
	fn no_duplicate_posts_rejected() {
		let post_id = PostId::new("p1");
		let posts = BTreeMap::from([(post_id.clone(), live_post("alice"))]);
		let result = try_new(
			BTreeMap::new(),
			BTreeMap::new(),
			posts,
			BTreeSet::new(),
			vec![post_id.clone(), post_id.clone()],
		);
		assert_eq!(
			result,
			Err(WorldInvariantError::NoDuplicatePosts { post: post_id })
		);
	}

	#[test]
	fn accepts_deleted_posts() {
		let post_id = PostId::new("p1");
		let mut post = live_post("alice");
		post.status = PostStatus::Deleted;
		let posts = BTreeMap::from([(post_id.clone(), post)]);
		let world = try_new(
			BTreeMap::new(),
			BTreeMap::new(),
			posts,
			BTreeSet::new(),
			vec![post_id],
		)
		.expect("deleted posts are part of valid worlds");
		assert_eq!(world.validate(), Ok(()));
	}

	#[test]
	fn follows_may_reference_unknown_users() {
		let follows = BTreeSet::from([("ghost".to_owned(), "nobody".to_owned())]);
		let world = try_new(
			BTreeMap::new(),
			BTreeMap::new(),
			BTreeMap::new(),
			follows,
			Vec::new(),
		)
		.expect("the spec puts no existence constraint on follows");
		assert!(world.follows("ghost", "nobody"));
		assert!(!world.follows("nobody", "ghost"));
	}

	#[test]
	fn parent_may_be_unlisted_in_parents_replies() {
		let parent = PostId::new("p1");
		let child = PostId::new("p2");
		let mut child_post = live_post("bob");
		child_post.parent = Some(parent.clone());
		let posts = BTreeMap::from([
			(parent.clone(), live_post("alice")),
			(child.clone(), child_post),
		]);
		let world = try_new(
			BTreeMap::new(),
			BTreeMap::new(),
			posts,
			BTreeSet::new(),
			Vec::new(),
		)
		.expect("only replies listed by the parent are constrained");
		assert_eq!(
			world.post_at(&child).and_then(|post| post.parent.as_ref()),
			Some(&parent)
		);
		assert!(
			world
				.post_at(&parent)
				.is_some_and(|post| post.replies.is_empty())
		);
	}

	#[test]
	fn empty_replies_and_likes_are_valid() {
		let post_id = PostId::new("p1");
		let post = live_post("alice");
		assert!(post.replies.is_empty());
		assert!(post.likes.is_empty());
		let posts = BTreeMap::from([(post_id, post)]);
		let world = try_new(
			BTreeMap::new(),
			BTreeMap::new(),
			posts,
			BTreeSet::new(),
			Vec::new(),
		)
		.expect("empty replies and likes are valid");
		assert_eq!(world.validate(), Ok(()));
	}

	#[test]
	fn revoked_session_without_account_is_valid() {
		let session = SessionId::new("s1");
		let sessions = BTreeMap::from([(session.clone(), SessionStatus::Revoked)]);
		let world = try_new(
			BTreeMap::new(),
			sessions,
			BTreeMap::new(),
			BTreeSet::new(),
			Vec::new(),
		)
		.expect("revoked sessions do not require an account");
		assert_eq!(world.session_at(&session), SessionStatus::Revoked);
	}

	#[derive(Clone, Debug)]
	struct RawWorld {
		accounts: BTreeMap<String, Account>,
		sessions: BTreeMap<SessionId, SessionStatus>,
		posts: BTreeMap<PostId, Post>,
		follows: BTreeSet<(String, String)>,
		newest_first: Vec<PostId>,
	}

	fn small_choice(g: &mut Gen, n: u8) -> u8 {
		<u8 as Arbitrary>::arbitrary(g) % n
	}

	fn random_bool(g: &mut Gen) -> bool {
		<bool as Arbitrary>::arbitrary(g)
	}

	fn gen_username(g: &mut Gen) -> String {
		match small_choice(g, 3) {
			0 => "alice".to_owned(),
			1 => "bob".to_owned(),
			_ => "carol".to_owned(),
		}
	}

	fn gen_post_id(g: &mut Gen) -> PostId {
		PostId::new(format!("p{}", small_choice(g, 4)))
	}

	fn gen_session_id(g: &mut Gen) -> SessionId {
		SessionId::new(format!("s{}", small_choice(g, 3)))
	}

	fn gen_visibility(g: &mut Gen) -> Visibility {
		if random_bool(g) {
			Visibility::Everyone
		} else {
			Visibility::FollowersOnly
		}
	}

	fn gen_post_status(g: &mut Gen) -> PostStatus {
		if random_bool(g) {
			PostStatus::Live
		} else {
			PostStatus::Deleted
		}
	}

	fn gen_raw_post(g: &mut Gen) -> Post {
		let likes = (0..small_choice(g, 4)).map(|_| gen_username(g)).collect();
		let replies = (0..small_choice(g, 4)).map(|_| gen_post_id(g)).collect();
		let parent = if random_bool(g) {
			Some(gen_post_id(g))
		} else {
			None
		};
		Post {
			author: gen_username(g),
			text: format!("t{}", small_choice(g, 4)),
			visibility: gen_visibility(g),
			status: gen_post_status(g),
			likes,
			replies,
			parent,
		}
	}

	fn gen_raw_session_status(g: &mut Gen) -> SessionStatus {
		match small_choice(g, 3) {
			0 => SessionStatus::Unused,
			1 => SessionStatus::Revoked,
			_ => SessionStatus::Active(gen_username(g)),
		}
	}

	impl Arbitrary for RawWorld {
		fn arbitrary(g: &mut Gen) -> Self {
			let mut accounts = BTreeMap::new();
			for _ in 0..small_choice(g, 4) {
				let account = Account {
					password: format!("pw{}", small_choice(g, 3)),
					default_visibility: gen_visibility(g),
				};
				accounts.insert(gen_username(g), account);
			}

			let mut sessions = BTreeMap::new();
			for _ in 0..small_choice(g, 4) {
				sessions.insert(gen_session_id(g), gen_raw_session_status(g));
			}

			let mut posts = BTreeMap::new();
			for _ in 0..small_choice(g, 4) {
				posts.insert(gen_post_id(g), gen_raw_post(g));
			}

			let mut follows = BTreeSet::new();
			for _ in 0..small_choice(g, 4) {
				follows.insert((gen_username(g), gen_username(g)));
			}

			let newest_first = (0..small_choice(g, 4))
				.map(|_| gen_post_id(g))
				.collect::<Vec<_>>();

			Self {
				accounts,
				sessions,
				posts,
				follows,
				newest_first,
			}
		}
	}

	#[derive(Clone, Debug)]
	struct ValidWorld(RawWorld);

	fn build_valid_world(g: &mut Gen, require_post: bool) -> RawWorld {
		let candidates = ["alice", "bob", "carol"];
		let mut accounts = BTreeMap::new();
		let mut known_users = Vec::new();
		for user in candidates {
			if random_bool(g) {
				accounts.insert(
					user.to_owned(),
					Account {
						password: "pw".to_owned(),
						default_visibility: gen_visibility(g),
					},
				);
				known_users.push(user.to_owned());
			}
		}

		let mut sessions = BTreeMap::new();
		for session in ["s0", "s1", "s2"] {
			if random_bool(g) {
				let status = if !known_users.is_empty() && random_bool(g) {
					let index = usize::from(small_choice(g, known_users.len() as u8));
					SessionStatus::Active(known_users[index].clone())
				} else {
					SessionStatus::Revoked
				};
				sessions.insert(SessionId::new(session), status);
			}
		}

		let mut posts = BTreeMap::new();
		let mut post_ids = Vec::new();
		for (index, id) in ["p0", "p1", "p2", "p3"].into_iter().enumerate() {
			if (require_post && index == 0) || random_bool(g) {
				let post_id = PostId::new(id);
				post_ids.push(post_id.clone());
				posts.insert(post_id, live_post(&gen_username(g)));
			}
		}

		for post_id in &post_ids {
			if random_bool(g) {
				let index = usize::from(small_choice(g, post_ids.len() as u8));
				let parent = post_ids[index].clone();
				posts.get_mut(post_id).expect("post id was inserted").parent = Some(parent);
			}
		}

		for post in posts.values_mut() {
			post.text = format!("t{}", small_choice(g, 4));
			post.visibility = gen_visibility(g);
			post.status = gen_post_status(g);
			let mut likes = Vec::new();
			for like in ["alice", "bob", "carol", "ghost"] {
				if random_bool(g) {
					likes.push(like.to_owned());
				}
			}
			post.likes = likes;
		}

		let ids: Vec<PostId> = posts.keys().cloned().collect();
		let mut replies_by_parent = Vec::new();
		for parent in &ids {
			let mut replies = Vec::new();
			for child in &ids {
				let has_parent = posts
					.get(child)
					.and_then(|post| post.parent.as_ref())
					.is_some_and(|child_parent| child_parent == parent);
				if child != parent && has_parent && random_bool(g) {
					replies.push(child.clone());
				}
			}
			replies_by_parent.push((parent.clone(), replies));
		}
		for (parent, replies) in replies_by_parent {
			posts
				.get_mut(&parent)
				.expect("parent id comes from posts")
				.replies = replies;
		}

		let newest_first = ids
			.iter()
			.filter(|_| random_bool(g))
			.cloned()
			.collect::<Vec<_>>();
		let mut follows = BTreeSet::new();
		for _ in 0..small_choice(g, 4) {
			follows.insert((gen_username(g), gen_username(g)));
		}

		RawWorld {
			accounts,
			sessions,
			posts,
			follows,
			newest_first,
		}
	}

	impl Arbitrary for ValidWorld {
		fn arbitrary(g: &mut Gen) -> Self {
			Self(build_valid_world(g, false))
		}
	}

	#[derive(Clone, Debug)]
	struct ValidWorldWithPost(RawWorld);

	impl Arbitrary for ValidWorldWithPost {
		fn arbitrary(g: &mut Gen) -> Self {
			Self(build_valid_world(g, true))
		}
	}

	fn has_no_duplicates<T: Ord>(items: &[T]) -> bool {
		let mut seen = BTreeSet::new();
		items.iter().all(|item| seen.insert(item))
	}

	fn reference_invariants(world: &RawWorld) -> bool {
		// `only-used-pids` is structural: `used-post-ids` is exactly the set of
		// `posts` keys, so there is no separate condition to check here.
		let only_used_sids = world
			.sessions
			.values()
			.all(|status| !matches!(status, SessionStatus::Unused));
		let only_valid_sessions = world.sessions.values().all(|status| match status {
			SessionStatus::Active(username) => world.accounts.contains_key(username),
			SessionStatus::Unused | SessionStatus::Revoked => true,
		});
		let only_valid_posts = world
			.newest_first
			.iter()
			.all(|post_id| world.posts.contains_key(post_id));
		let only_valid_replies = world.posts.iter().all(|(parent_id, parent)| {
			parent.replies.iter().all(|child_id| {
				world.posts.get(child_id).is_some_and(|child| {
					child_id != parent_id && child.parent.as_ref() == Some(parent_id)
				})
			})
		});
		let no_duplicate_replies = world
			.posts
			.values()
			.all(|post| has_no_duplicates(&post.replies));
		let no_duplicate_likes = world
			.posts
			.values()
			.all(|post| has_no_duplicates(&post.likes));
		let no_duplicate_posts = has_no_duplicates(&world.newest_first);

		only_used_sids
			&& only_valid_sessions
			&& only_valid_posts
			&& only_valid_replies
			&& no_duplicate_replies
			&& no_duplicate_likes
			&& no_duplicate_posts
	}

	fn fresh_post_id(posts: &BTreeMap<PostId, Post>) -> PostId {
		for index in 0.. {
			let candidate = PostId::new(format!("fresh-p{index}"));
			if !posts.contains_key(&candidate) {
				return candidate;
			}
		}
		unreachable!("an unused post id always exists")
	}

	fn fresh_session_id(sessions: &BTreeMap<SessionId, SessionStatus>) -> SessionId {
		for index in 0.. {
			let candidate = SessionId::new(format!("fresh-s{index}"));
			if !sessions.contains_key(&candidate) {
				return candidate;
			}
		}
		unreachable!("an unused session id always exists")
	}

	fn fresh_username(accounts: &BTreeMap<String, Account>) -> String {
		for index in 0.. {
			let candidate = format!("fresh-user-{index}");
			if !accounts.contains_key(&candidate) {
				return candidate;
			}
		}
		unreachable!("an unused username always exists")
	}

	fn first_post_id(world: &RawWorld) -> PostId {
		world
			.posts
			.keys()
			.next()
			.expect("generator includes a post")
			.clone()
	}

	#[quickcheck]
	fn prop_try_new_accepts_iff_reference_invariants(raw: RawWorld) -> bool {
		let expected = reference_invariants(&raw);
		let accepted = World::try_new(
			raw.accounts,
			raw.sessions,
			raw.posts,
			raw.follows,
			raw.newest_first,
		)
		.is_ok();
		accepted == expected
	}

	#[quickcheck]
	fn prop_valid_worlds_are_accepted(world: ValidWorld) -> bool {
		let raw = world.0;
		match World::try_new(
			raw.accounts,
			raw.sessions,
			raw.posts,
			raw.follows,
			raw.newest_first,
		) {
			Ok(world) => world.validate().is_ok(),
			Err(_) => false,
		}
	}

	#[quickcheck]
	fn prop_defect_only_used_sids_rejected(mut world: ValidWorld) -> bool {
		let session = fresh_session_id(&world.0.sessions);
		world
			.0
			.sessions
			.insert(session.clone(), SessionStatus::Unused);
		let raw = world.0;
		matches!(
			World::try_new(raw.accounts, raw.sessions, raw.posts, raw.follows, raw.newest_first),
			Err(WorldInvariantError::OnlyUsedSessions { session: rejected })
				if rejected == session
		)
	}

	#[quickcheck]
	fn prop_defect_only_valid_sessions_rejected(mut world: ValidWorld) -> bool {
		let session = fresh_session_id(&world.0.sessions);
		let username = fresh_username(&world.0.accounts);
		world
			.0
			.sessions
			.insert(session.clone(), SessionStatus::Active(username.clone()));
		let raw = world.0;
		matches!(
			World::try_new(raw.accounts, raw.sessions, raw.posts, raw.follows, raw.newest_first),
			Err(WorldInvariantError::OnlyValidSessions {
				session: rejected_session,
				username: rejected_username,
			}) if rejected_session == session && rejected_username == username
		)
	}

	#[quickcheck]
	fn prop_defect_only_valid_posts_rejected(mut world: ValidWorld) -> bool {
		let post = fresh_post_id(&world.0.posts);
		world.0.newest_first.push(post.clone());
		let raw = world.0;
		matches!(
			World::try_new(raw.accounts, raw.sessions, raw.posts, raw.follows, raw.newest_first),
			Err(WorldInvariantError::OnlyValidPosts { post: rejected }) if rejected == post
		)
	}

	#[quickcheck]
	fn prop_defect_only_valid_replies_rejected(mut world: ValidWorldWithPost) -> bool {
		let parent = first_post_id(&world.0);
		let child = fresh_post_id(&world.0.posts);
		world
			.0
			.posts
			.get_mut(&parent)
			.expect("parent was selected from posts")
			.replies
			.push(child.clone());
		let raw = world.0;
		matches!(
			World::try_new(raw.accounts, raw.sessions, raw.posts, raw.follows, raw.newest_first),
			Err(WorldInvariantError::OnlyValidReplies {
				parent: rejected_parent,
				child: rejected_child,
			}) if rejected_parent == parent && rejected_child == child
		)
	}

	#[quickcheck]
	fn prop_defect_no_duplicate_replies_rejected(mut world: ValidWorldWithPost) -> bool {
		let parent = first_post_id(&world.0);
		let child = fresh_post_id(&world.0.posts);
		let mut child_post = live_post("bob");
		child_post.parent = Some(parent.clone());
		world.0.posts.insert(child.clone(), child_post);
		world
			.0
			.posts
			.get_mut(&parent)
			.expect("parent was selected from posts")
			.replies = vec![child.clone(), child.clone()];
		let raw = world.0;
		matches!(
			World::try_new(raw.accounts, raw.sessions, raw.posts, raw.follows, raw.newest_first),
			Err(WorldInvariantError::NoDuplicateReplies {
				post: rejected_post,
				reply: rejected_reply,
			}) if rejected_post == parent && rejected_reply == child
		)
	}

	#[quickcheck]
	fn prop_defect_no_duplicate_likes_rejected(mut world: ValidWorldWithPost) -> bool {
		let post = first_post_id(&world.0);
		world
			.0
			.posts
			.get_mut(&post)
			.expect("post was selected from posts")
			.likes = vec!["alice".to_owned(), "alice".to_owned()];
		let raw = world.0;
		matches!(
			World::try_new(raw.accounts, raw.sessions, raw.posts, raw.follows, raw.newest_first),
			Err(WorldInvariantError::NoDuplicateLikes {
				post: rejected_post,
				like: rejected_like,
			}) if rejected_post == post && rejected_like == "alice"
		)
	}

	#[quickcheck]
	fn prop_defect_no_duplicate_posts_rejected(mut world: ValidWorldWithPost) -> bool {
		let post = first_post_id(&world.0);
		world.0.newest_first = vec![post.clone(), post.clone()];
		let raw = world.0;
		matches!(
			World::try_new(raw.accounts, raw.sessions, raw.posts, raw.follows, raw.newest_first),
			Err(WorldInvariantError::NoDuplicatePosts { post: rejected })
				if rejected == post
		)
	}

	#[quickcheck]
	fn prop_only_used_pids_matches_post_presence(world: ValidWorld) -> bool {
		let raw = world.0;
		let extra = fresh_post_id(&raw.posts);
		let world = World::try_new(
			raw.accounts,
			raw.sessions,
			raw.posts,
			raw.follows,
			raw.newest_first,
		)
		.expect("valid generator produces valid worlds");
		let used: BTreeSet<PostId> = world.used_post_ids().cloned().collect();
		let present: BTreeSet<PostId> = world
			.used_post_ids()
			.chain(std::iter::once(&extra))
			.filter(|post_id| world.post_at(post_id).is_some())
			.cloned()
			.collect();
		used == present
	}
}
