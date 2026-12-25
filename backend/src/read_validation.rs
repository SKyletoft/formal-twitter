//! Validation rules and error contract for tweet reads and timeline requests.
//!
//! This module is the canonical pure-domain contract for the three read
//! endpoints. It is derived from `spec/Interface.agda` and `spec/Twitter.agda`
//! and fixes request shapes, structural rules, semantic precedence, and error
//! outcomes that the HTTP parser and dispatch layers must preserve. Request
//! parsing, Rocket handlers, and persistence are separate layers; the shared
//! malformed-request body policy is defined centrally in
//! `crate::request_validation`.
//!
//! # Spec-derived request mapping
//!
//! | Request | Action (`Interface.agda:42-44`) | Command (`Interface.agda:343-347`) | Route | Body lines |
//! |---|---|---|---|---|
//! | Get tweet (anonymous) | `get-tweet nothing id` | `read-post nothing id` | `POST /api/get-tweet` | `tweet_id` |
//! | Get tweet (authenticated) | `get-tweet (just token) id` | `read-post (just sid) id` | `POST /api/get-tweet` | `token`, `tweet_id` |
//! | Public global timeline | `global-timeline nothing n` | `read-global-timeline nothing n` | `POST /api/global-timeline` | `n` |
//! | Authenticated global timeline | `global-timeline (just token) n` | `read-global-timeline (just sid) n` | `POST /api/global-timeline` | `token`, `n` |
//! | Personal/private timeline | `private-timeline token n` | `read-personal-timeline sid n` | `POST /api/private-timeline` | `token`, `n` |
//!
//! # Structural rules
//!
//! Structural decoding is owned by the shared `crate::request_validation`
//! contract: `POST` and one of `/api/get-tweet`, `/api/global-timeline`, or
//! `/api/private-timeline`; 1 or 2 lines for tweet reads and global timelines,
//! exactly 2 lines for private timelines; ASCII decimal tokens and tweet IDs
//! fitting `u64` and limits fitting `usize`. Timeline limits are additionally
//! bounded to `0..=MAX_TIMELINE_LIMIT` (an implementation-level cap; the spec
//! accepts any `Nat`); zero is valid and yields an empty timeline, and
//! out-of-range limits are rejected as malformed rather than clamped. These
//! endpoints have no arbitrary UTF-8 text field. Empty token lines are
//! malformed, never anonymous. Contradictory typed timeline requests and
//! above-cap limits are rejected by the shared structural shape check before
//! semantic validation. Every structural cause maps to the one shared
//! `400 {"error": "malformed_request"}` response, never to `401` or `403`.
//!
//! This semantic layer runs only after structural acceptance, performs no
//! mutation, and never sees a malformed request. A well-formed request whose
//! session is unknown, `Unused`, `Revoked`, or `Active` without an account is
//! semantic `Expired`, not malformed.
//!
//! # Semantic validation and precedence
//!
//! ## Get tweet
//!
//! Anonymous reads do not inspect any session. They succeed exactly when
//! [`crate::visibility::is_post_public`] holds (the post exists, is live, and
//! is visible to everyone), matching `read-post-anonymously`
//! (`Twitter.agda:548-553`). Every other anonymous read returns `Expired`,
//! matching `failed-access` (`Twitter.agda:462-466`); no other anonymous
//! `read-post` transition accepts.
//!
//! Authenticated reads validate the session first with
//! [`crate::session::can_have_valid_session`] (`Twitter.agda:145-154`).
//! `Unused` (including unknown IDs), `Revoked`, and `Active` without an
//! account yield `Expired` (`failed-access`). After that, the read requires
//! [`crate::visibility::can_read_post`] (`Twitter.agda:166-185`): a missing,
//! deleted, or unfollowed followers-only post yields
//! [`SemanticError::Denied`] with [`DenialReason::TargetUnreadable`],
//! matching `cant-read-post-public`, `cant-read-post-private`, and
//! `cant-read-post-private-deleted` (`Twitter.agda:516-536`). A readable
//! post yields acceptance matching `read-post-logged-in`
//! (`Twitter.agda:538-546`). `Expired` always dominates `Denied`.
//!
//! Accepted results carry the tweet ID and the optional validated viewer
//! username (`None` for an anonymous read, `Some(username)` for an
//! authenticated read).
//!
//! ## Timelines
//!
//! - `Public` (`read-global-timeline nothing n`) performs no session lookup
//!   and never returns `Expired` or `Denied`. Missing or unreadable posts are
//!   filtered out later, not rejected, matching `get-public-global-timeline`
//!   (`Twitter.agda:576-582`).
//! - `AuthenticatedGlobal` (`read-global-timeline (just sid) n`) and
//!   `Personal` (`read-personal-timeline sid n`) validate the session before
//!   any candidate, post, or follow read, including when `limit == 0` or the
//!   timeline is empty. An invalid session yields `Expired` via
//!   `failed-access`. There is no `Denied` path; ordinary unreadable posts are
//!   omitted, and a valid empty timeline is a successful empty selection.
//!   Their transitions are `get-private-global-timeline`
//!   (`Twitter.agda:566-574`) and `get-personal-timeline`
//!   (`Twitter.agda:555-564`).
//! - Selection filtering remains delegated to the existing functions in
//!   [`crate::timeline`]; this module defines the request and error contract
//!   and does not duplicate filtering logic.
//!
//! # Wire outcomes
//!
//! | Validation outcome | Spec `Result` | `Response` (`Interface.agda:203-309`) | HTTP |
//! |---|---|---|---|
//! | Accepted get tweet | `returned-post` (anonymous `return-post`) | `tweet` | 200 `{"username": ..., "text": ..., ...}` |
//! | Accepted timeline | `returned-timeline` | `timeline` | 200 with `Cache-Control: no-store` |
//! | `Expired` | `expired` | `outdated-login-token` | 401 `{"error": "session_expired"}` |
//! | `Denied` | `denied` | `permission-error` | 403 `{"error": "access_denied"}` |
//! | `Malformed` | not in spec | `crate::request_validation`: 400 `{"error": "malformed_request"}` | not 401/403 |
//!
//! Denial reasons stay internal and collapse in `crate::request_validation`
//! to the one `access_denied` response. [`crate::timeline::TimelineError::Expired`]
//! maps to [`SemanticError::Expired`], so timeline selection and this
//! validation layer cannot diverge.

use crate::request_validation::{DenialReason, SemanticError};
use crate::session::{SessionId, SessionLookup, can_have_valid_session};
use crate::timeline::TimelineError;
use crate::tweet_summary::TweetId;
use crate::visibility::{TimelineReadWorld, can_read_post_as, is_post_public};

/// A structurally valid tweet-read request.
///
/// `token == None` encodes the anonymous action `get-tweet nothing id`, whose
/// body has only the tweet ID line. `token == Some(sid)` encodes
/// `get-tweet (just token) id`, whose body has the token line followed by the
/// tweet ID line.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReadTweet {
	pub token: Option<SessionId>,
	pub tweet_id: TweetId,
}

/// Canonical timeline selection shape.
///
/// The selection is determined by the route and body line count; it is never
/// supplied as a separate wire field.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TimelineSelection {
	/// `read-global-timeline nothing n`.
	Public,
	/// `read-global-timeline (just sid) n`.
	AuthenticatedGlobal,
	/// `read-personal-timeline sid n`.
	Personal,
}

/// A structurally valid timeline request.
///
/// The canonical constructors produce the valid token-presence combinations:
/// `Public` has no token, while `AuthenticatedGlobal` and `Personal` always
/// have a token. Fields remain public for deserialization, so a contradictory
/// combination can still be constructed directly; the shared structural
/// shape check in `crate::request_validation` rejects it as
/// `MalformedRequest::ContradictorySession` before semantic validation.
/// Callers that do not go through the shared pipeline must run
/// `validate_request_shape` before semantic validation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TimelineRequest {
	pub selection: TimelineSelection,
	pub token: Option<SessionId>,
	pub limit: usize,
}

impl TimelineRequest {
	/// Builds a canonical public global-timeline request.
	pub fn public(limit: usize) -> Self {
		Self {
			selection: TimelineSelection::Public,
			token: None,
			limit,
		}
	}

	/// Builds a canonical authenticated global-timeline request.
	pub fn authenticated_global(token: SessionId, limit: usize) -> Self {
		Self {
			selection: TimelineSelection::AuthenticatedGlobal,
			token: Some(token),
			limit,
		}
	}

	/// Builds a canonical personal/private timeline request.
	pub fn personal(token: SessionId, limit: usize) -> Self {
		Self {
			selection: TimelineSelection::Personal,
			token: Some(token),
			limit,
		}
	}
}

/// Accepted tweet-read outcome handed to the read layer.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AcceptedTweetRead {
	pub tweet_id: TweetId,
	/// Validated viewer username, or `None` for an anonymous read.
	pub viewer: Option<String>,
}

/// Accepted timeline validation outcome handed to the selection layer.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AcceptedTimeline {
	pub selection: TimelineSelection,
	pub token: Option<SessionId>,
	pub limit: usize,
}

/// Validates a tweet-read request after structural decoding.
///
/// Anonymous requests require a public live post; authenticated requests
/// validate the session before checking post readability. `Expired`
/// dominates `Denied`.
pub fn validate_read_tweet<W: TimelineReadWorld>(
	world: &W,
	request: &ReadTweet,
) -> Result<AcceptedTweetRead, SemanticError> {
	let Some(sid) = request.token else {
		if is_post_public(world, request.tweet_id) {
			return Ok(AcceptedTweetRead {
				tweet_id: request.tweet_id,
				viewer: None,
			});
		}
		return Err(SemanticError::Expired);
	};

	let Some(session) = can_have_valid_session(world, sid) else {
		return Err(SemanticError::Expired);
	};
	if !can_read_post_as(world, &session.username, request.tweet_id) {
		return Err(SemanticError::Denied(DenialReason::TargetUnreadable));
	}

	Ok(AcceptedTweetRead {
		tweet_id: request.tweet_id,
		viewer: Some(session.username),
	})
}

/// Validates a timeline request after structural shape validation.
///
/// Contradictory selection/token combinations are rejected by the shared
/// structural shape check in `crate::request_validation` and never reach
/// this semantic validator. Public requests perform no session lookup;
/// authenticated global and personal requests validate the session before
/// any candidate read. There is no denial path.
pub fn validate_timeline<W: SessionLookup>(
	world: &W,
	request: &TimelineRequest,
) -> Result<AcceptedTimeline, SemanticError> {
	match (request.selection, request.token) {
		(TimelineSelection::Public, None) => Ok(AcceptedTimeline {
			selection: TimelineSelection::Public,
			token: None,
			limit: request.limit,
		}),
		(TimelineSelection::Public, Some(_))
		| (TimelineSelection::AuthenticatedGlobal, None)
		| (TimelineSelection::Personal, None) => {
			unreachable!("contradictory timeline requests are rejected before semantic validation")
		}
		(selection, Some(sid)) => {
			if can_have_valid_session(world, sid).is_none() {
				return Err(SemanticError::Expired);
			}
			Ok(AcceptedTimeline {
				selection,
				token: Some(sid),
				limit: request.limit,
			})
		}
	}
}

impl From<TimelineError> for SemanticError {
	/// Maps timeline selection's only contract error onto the shared
	/// semantic error taxonomy.
	fn from(error: TimelineError) -> Self {
		match error {
			TimelineError::Expired => SemanticError::Expired,
		}
	}
}

#[cfg(test)]
mod tests {
	use std::cell::Cell;

	use quickcheck::{Arbitrary, Gen, empty_shrinker};
	use quickcheck_macros::quickcheck;

	use super::{
		AcceptedTimeline, AcceptedTweetRead, ReadTweet, TimelineRequest, TimelineSelection,
		validate_read_tweet, validate_timeline,
	};
	use crate::request_validation::{DenialReason, SemanticError};
	use crate::session::{SessionId, SessionLookup, SessionStatus, can_have_valid_session};
	use crate::timeline::{
		PostRecord, TimelineSnapshot, select_authenticated_global, select_personal, select_public,
	};
	use crate::tweet_summary::TweetId;
	use crate::visibility::{PostStatus, PostView, TimelineReadWorld, Visibility};

	#[derive(Debug, Clone)]
	struct TestPost {
		id: TweetId,
		author: String,
		visibility: Visibility,
		status: PostStatus,
	}

	#[derive(Debug, Clone)]
	struct TestWorld {
		known_sid: SessionId,
		query_sid: SessionId,
		status: SessionStatus,
		account_user: String,
		account: Option<u8>,
		posts: Vec<TestPost>,
		query_post: TweetId,
		follow_user: String,
		follow_author: String,
		follow_result: bool,
		limit: usize,
		session_calls: Cell<usize>,
		account_calls: Cell<usize>,
		post_calls: Cell<usize>,
		follow_calls: Cell<usize>,
	}

	impl SessionLookup for TestWorld {
		type Account = u8;

		fn session_status(&self, sid: SessionId) -> SessionStatus {
			self.session_calls.set(self.session_calls.get() + 1);
			if sid == self.known_sid {
				self.status.clone()
			} else {
				SessionStatus::Unused
			}
		}

		fn account_at(&self, username: &str) -> Option<u8> {
			self.account_calls.set(self.account_calls.get() + 1);
			if username == self.account_user {
				self.account
			} else {
				None
			}
		}
	}

	impl TimelineReadWorld for TestWorld {
		fn post_at(&self, id: TweetId) -> Option<PostView<'_>> {
			self.post_calls.set(self.post_calls.get() + 1);
			self.posts
				.iter()
				.find(|post| post.id == id)
				.map(|post| PostView {
					author: &post.author,
					visibility: post.visibility,
					status: post.status,
				})
		}

		fn follows(&self, follower: &str, followee: &str) -> bool {
			self.follow_calls.set(self.follow_calls.get() + 1);
			if follower == self.follow_user && followee == self.follow_author {
				self.follow_result
			} else {
				false
			}
		}
	}

	fn session_status(g: &mut Gen) -> SessionStatus {
		match *g
			.choose(&[0u8, 1, 2])
			.expect("session status table is non-empty")
		{
			0 => SessionStatus::Unused,
			1 => SessionStatus::Active(String::arbitrary(g)),
			_ => SessionStatus::Revoked,
		}
	}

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

	impl Arbitrary for TestWorld {
		fn arbitrary(g: &mut Gen) -> Self {
			let known_sid = SessionId::new(u64::arbitrary(g));
			let query_sid = if bool::arbitrary(g) {
				known_sid
			} else {
				SessionId::new(known_sid.value().wrapping_add(1))
			};
			let status = session_status(g);
			let account_user = match &status {
				SessionStatus::Active(user) if bool::arbitrary(g) => user.clone(),
				_ => String::arbitrary(g),
			};
			let account = if bool::arbitrary(g) {
				Some(u8::arbitrary(g))
			} else {
				None
			};
			let active_user = match &status {
				SessionStatus::Active(user) => Some(user.clone()),
				_ => None,
			};
			let post_count = *g
				.choose(&[0usize, 1, 2, 3, 4])
				.expect("post count table is non-empty");
			let query_index = *g
				.choose(&(0..=post_count + 1).collect::<Vec<_>>())
				.expect("query index table is non-empty");
			let query_post = TweetId::new(query_index as u64);
			let posts: Vec<TestPost> = (0..post_count)
				.map(|index| {
					let author = if index == query_index {
						match &active_user {
							Some(user) if bool::arbitrary(g) => user.clone(),
							_ => String::arbitrary(g),
						}
					} else {
						String::arbitrary(g)
					};
					TestPost {
						id: TweetId::new(index as u64),
						author,
						visibility: visibility(g),
						status: post_status(g),
					}
				})
				.collect();
			let follow_user = match &status {
				SessionStatus::Active(user) => user.clone(),
				_ => String::arbitrary(g),
			};
			let follow_author = match posts.iter().find(|post| post.id == query_post) {
				Some(post) if bool::arbitrary(g) => post.author.clone(),
				_ => String::arbitrary(g),
			};
			let follow_result = bool::arbitrary(g);
			let limit = *g
				.choose(&[0usize, 1, 2, 3, 4, 5])
				.expect("limit table is non-empty");

			Self {
				known_sid,
				query_sid,
				status,
				account_user,
				account,
				posts,
				query_post,
				follow_user,
				follow_author,
				follow_result,
				limit,
				session_calls: Cell::new(0),
				account_calls: Cell::new(0),
				post_calls: Cell::new(0),
				follow_calls: Cell::new(0),
			}
		}

		fn shrink(&self) -> Box<dyn Iterator<Item = Self>> {
			empty_shrinker()
		}
	}

	fn post(id: u64, author: &str, visibility: Visibility, status: PostStatus) -> TestPost {
		TestPost {
			id: TweetId::new(id),
			author: author.to_owned(),
			visibility,
			status,
		}
	}

	fn test_world(posts: Vec<TestPost>) -> TestWorld {
		TestWorld {
			known_sid: SessionId::new(1),
			query_sid: SessionId::new(1),
			status: SessionStatus::Active("alice".to_owned()),
			account_user: "alice".to_owned(),
			account: Some(7),
			posts,
			query_post: TweetId::new(1),
			follow_user: "alice".to_owned(),
			follow_author: "bob".to_owned(),
			follow_result: true,
			limit: 10,
			session_calls: Cell::new(0),
			account_calls: Cell::new(0),
			post_calls: Cell::new(0),
			follow_calls: Cell::new(0),
		}
	}

	fn invalid_session_worlds(posts: Vec<TestPost>) -> Vec<TestWorld> {
		let mut unused = test_world(posts.clone());
		unused.status = SessionStatus::Unused;

		let mut revoked = test_world(posts.clone());
		revoked.status = SessionStatus::Revoked;

		let mut active_without_account = test_world(posts.clone());
		active_without_account.account = None;

		let mut active_owner_missing = test_world(posts.clone());
		active_owner_missing.status = SessionStatus::Active("bob".to_owned());

		let mut unknown_sid = test_world(posts);
		unknown_sid.known_sid = SessionId::new(2);
		unknown_sid.query_sid = SessionId::new(1);

		vec![
			unused,
			revoked,
			active_without_account,
			active_owner_missing,
			unknown_sid,
		]
	}

	fn expected_valid(world: &TestWorld, sid: SessionId) -> Option<String> {
		can_have_valid_session(world, sid).map(|session| session.username)
	}

	fn expected_can_read(world: &TestWorld, sid: SessionId, pid: TweetId) -> bool {
		let Some(username) = expected_valid(world, sid) else {
			return false;
		};
		let Some(view) = world.post_at(pid) else {
			return false;
		};

		view.status == PostStatus::Live
			&& (view.visibility == Visibility::Everyone || world.follows(&username, view.author))
	}

	fn expected_public(world: &TestWorld, pid: TweetId) -> bool {
		matches!(
			world.post_at(pid),
			Some(view)
				if view.status == PostStatus::Live
					&& view.visibility == Visibility::Everyone
		)
	}

	fn anonymous_read(tweet_id: u64) -> ReadTweet {
		ReadTweet {
			token: None,
			tweet_id: TweetId::new(tweet_id),
		}
	}

	fn authenticated_read(token: u64, tweet_id: u64) -> ReadTweet {
		ReadTweet {
			token: Some(SessionId::new(token)),
			tweet_id: TweetId::new(tweet_id),
		}
	}

	#[test]
	fn anonymous_public_read_succeeds_without_session_lookup() {
		let world = test_world(vec![post(7, "bob", Visibility::Everyone, PostStatus::Live)]);

		assert_eq!(
			validate_read_tweet(&world, &anonymous_read(7)),
			Ok(AcceptedTweetRead {
				tweet_id: TweetId::new(7),
				viewer: None,
			})
		);
		assert_eq!(world.session_calls.get(), 0);
		assert_eq!(world.account_calls.get(), 0);
		assert_eq!(world.post_calls.get(), 1);
		assert_eq!(world.follow_calls.get(), 0);
	}

	#[test]
	fn anonymous_reads_ignore_session_state() {
		let posts = vec![post(7, "alice", Visibility::Everyone, PostStatus::Live)];
		for world in invalid_session_worlds(posts.clone()) {
			assert_eq!(
				validate_read_tweet(&world, &anonymous_read(7)),
				Ok(AcceptedTweetRead {
					tweet_id: TweetId::new(7),
					viewer: None,
				})
			);
			assert_eq!(world.session_calls.get(), 0);
			assert_eq!(world.account_calls.get(), 0);
			assert_eq!(world.follow_calls.get(), 0);
		}
	}

	#[test]
	fn anonymous_private_deleted_and_missing_reads_expire() {
		let worlds = [
			test_world(vec![post(
				7,
				"bob",
				Visibility::FollowersOnly,
				PostStatus::Live,
			)]),
			test_world(vec![post(
				7,
				"bob",
				Visibility::Everyone,
				PostStatus::Deleted,
			)]),
			test_world(vec![post(
				7,
				"bob",
				Visibility::FollowersOnly,
				PostStatus::Deleted,
			)]),
			test_world(Vec::new()),
		];

		for mut world in worlds {
			world.follow_result = true;
			let result = validate_read_tweet(&world, &anonymous_read(7));
			assert_eq!(result, Err(SemanticError::Expired));
			assert!(!matches!(result, Err(SemanticError::Denied(_))));
			assert_eq!(world.session_calls.get(), 0);
			assert_eq!(world.account_calls.get(), 0);
			assert_eq!(world.follow_calls.get(), 0);
		}
	}

	#[test]
	fn authenticated_readable_public_and_followed_private_succeed() {
		let world = test_world(vec![
			post(7, "bob", Visibility::Everyone, PostStatus::Live),
			post(8, "bob", Visibility::FollowersOnly, PostStatus::Live),
		]);

		for id in [7, 8] {
			world.session_calls.set(0);
			world.account_calls.set(0);
			world.post_calls.set(0);
			world.follow_calls.set(0);

			assert_eq!(
				validate_read_tweet(&world, &authenticated_read(1, id)),
				Ok(AcceptedTweetRead {
					tweet_id: TweetId::new(id),
					viewer: Some("alice".to_owned()),
				})
			);
			assert_eq!(world.session_calls.get(), 1);
			assert_eq!(world.account_calls.get(), 1);
			assert_eq!(world.post_calls.get(), 1);
		}
	}

	#[test]
	fn authenticated_unreadable_reads_deny() {
		let mut private_unfollowed = test_world(vec![post(
			7,
			"bob",
			Visibility::FollowersOnly,
			PostStatus::Live,
		)]);
		private_unfollowed.follow_result = false;
		let worlds = [
			test_world(Vec::new()),
			test_world(vec![post(
				7,
				"bob",
				Visibility::Everyone,
				PostStatus::Deleted,
			)]),
			test_world(vec![post(
				7,
				"bob",
				Visibility::FollowersOnly,
				PostStatus::Deleted,
			)]),
			private_unfollowed,
			test_world(vec![post(
				7,
				"alice",
				Visibility::FollowersOnly,
				PostStatus::Live,
			)]),
		];

		for world in worlds {
			assert_eq!(
				validate_read_tweet(&world, &authenticated_read(1, 7)),
				Err(SemanticError::Denied(DenialReason::TargetUnreadable))
			);
		}
	}

	#[test]
	fn authenticated_invalid_sessions_expire_for_readable_and_unreadable_tweets() {
		let posts = vec![
			post(7, "bob", Visibility::Everyone, PostStatus::Live),
			post(8, "bob", Visibility::FollowersOnly, PostStatus::Live),
		];

		for mut world in invalid_session_worlds(posts.clone()) {
			world.follow_result = false;
			for id in [7, 8, 99] {
				let result = validate_read_tweet(&world, &authenticated_read(1, id));
				assert_eq!(result, Err(SemanticError::Expired));
				assert!(!matches!(result, Err(SemanticError::Denied(_))));
			}
		}
	}

	#[test]
	fn public_timeline_validation_ignores_sessions_and_never_reads_posts_or_follows() {
		let posts = vec![
			post(1, "bob", Visibility::Everyone, PostStatus::Live),
			post(2, "bob", Visibility::FollowersOnly, PostStatus::Live),
			post(3, "bob", Visibility::Everyone, PostStatus::Deleted),
		];
		let mut worlds = invalid_session_worlds(posts.clone());
		worlds.push(test_world(posts));

		for world in worlds {
			for limit in [0usize, 10] {
				assert_eq!(
					validate_timeline(&world, &TimelineRequest::public(limit)),
					Ok(AcceptedTimeline {
						selection: TimelineSelection::Public,
						token: None,
						limit,
					})
				);
				assert_eq!(world.session_calls.get(), 0);
				assert_eq!(world.account_calls.get(), 0);
				assert_eq!(world.post_calls.get(), 0);
				assert_eq!(world.follow_calls.get(), 0);
			}
		}
	}

	#[test]
	fn authenticated_timeline_validation_gates_on_session_before_candidate_reads() {
		let populated = vec![
			post(1, "bob", Visibility::Everyone, PostStatus::Live),
			post(2, "bob", Visibility::FollowersOnly, PostStatus::Live),
			post(3, "carol", Visibility::Everyone, PostStatus::Deleted),
		];

		for posts in [Vec::new(), populated] {
			let mut worlds = invalid_session_worlds(posts.clone());
			worlds.push(test_world(posts));

			for world in worlds {
				let valid = expected_valid(&world, world.query_sid).is_some();
				for selection in [
					TimelineSelection::AuthenticatedGlobal,
					TimelineSelection::Personal,
				] {
					for limit in [0usize, 10] {
						world.session_calls.set(0);
						world.account_calls.set(0);
						world.post_calls.set(0);
						world.follow_calls.set(0);

						let request = match selection {
							TimelineSelection::AuthenticatedGlobal => {
								TimelineRequest::authenticated_global(world.query_sid, limit)
							}
							TimelineSelection::Personal => {
								TimelineRequest::personal(world.query_sid, limit)
							}
							TimelineSelection::Public => unreachable!(),
						};
						let result = validate_timeline(&world, &request);

						if valid {
							assert_eq!(
								result,
								Ok(AcceptedTimeline {
									selection,
									token: Some(world.query_sid),
									limit,
								})
							);
						} else {
							assert_eq!(result, Err(SemanticError::Expired));
							assert!(!matches!(result, Err(SemanticError::Denied(_))));
						}

						assert_eq!(world.session_calls.get(), 1);
						assert_eq!(world.post_calls.get(), 0);
						assert_eq!(world.follow_calls.get(), 0);
					}
				}
			}
		}
	}

	#[test]
	fn timeline_validation_agrees_with_timeline_selection_expiry() {
		let build_snapshot = |status: SessionStatus, account_exists: bool| TimelineSnapshot {
			session_id: Some(SessionId::new(1)),
			session_status: status,
			account_exists,
			newest_first: vec![TweetId::new(1), TweetId::new(2), TweetId::new(3)],
			posts: vec![
				PostRecord {
					id: TweetId::new(1),
					author: "bob".to_owned(),
					visibility: Visibility::Everyone,
					status: PostStatus::Live,
				},
				PostRecord {
					id: TweetId::new(2),
					author: "bob".to_owned(),
					visibility: Visibility::FollowersOnly,
					status: PostStatus::Live,
				},
				PostRecord {
					id: TweetId::new(3),
					author: "carol".to_owned(),
					visibility: Visibility::Everyone,
					status: PostStatus::Deleted,
				},
			],
			follows: vec![("alice".to_owned(), "bob".to_owned())],
		};

		let cases = [
			build_snapshot(SessionStatus::Unused, false),
			build_snapshot(SessionStatus::Revoked, false),
			build_snapshot(SessionStatus::Active("alice".to_owned()), false),
			build_snapshot(SessionStatus::Active("alice".to_owned()), true),
		];

		for snapshot in cases {
			for sid in [SessionId::new(1), SessionId::new(2)] {
				let limit = 10;

				assert_eq!(
					validate_timeline(&snapshot, &TimelineRequest::public(limit)),
					Ok(AcceptedTimeline {
						selection: TimelineSelection::Public,
						token: None,
						limit,
					})
				);
				assert!(select_public(&snapshot, limit).is_ok());

				let global_validation = validate_timeline(
					&snapshot,
					&TimelineRequest::authenticated_global(sid, limit),
				);
				let global_selection = select_authenticated_global(&snapshot, sid, limit);
				match global_selection {
					Ok(_) => assert_eq!(
						global_validation,
						Ok(AcceptedTimeline {
							selection: TimelineSelection::AuthenticatedGlobal,
							token: Some(sid),
							limit,
						})
					),
					Err(error) => {
						assert_eq!(global_validation, Err(SemanticError::Expired));
						assert_eq!(SemanticError::from(error), SemanticError::Expired);
					}
				}

				let personal_validation =
					validate_timeline(&snapshot, &TimelineRequest::personal(sid, limit));
				let personal_selection = select_personal(&snapshot, sid, limit);
				match personal_selection {
					Ok(_) => assert_eq!(
						personal_validation,
						Ok(AcceptedTimeline {
							selection: TimelineSelection::Personal,
							token: Some(sid),
							limit,
						})
					),
					Err(error) => {
						assert_eq!(personal_validation, Err(SemanticError::Expired));
						assert_eq!(SemanticError::from(error), SemanticError::Expired);
					}
				}
			}
		}
	}

	// Mirrors ImplProofs.read-tweet-anonymous-matches-spec.
	#[quickcheck]
	fn prop_read_tweet_anonymous_matches_spec(world: TestWorld) -> bool {
		let tweet_id = world.query_post;
		let request = ReadTweet {
			token: None,
			tweet_id,
		};
		let public = expected_public(&world, tweet_id);

		match validate_read_tweet(&world, &request) {
			Ok(accepted) => public && accepted.tweet_id == tweet_id && accepted.viewer.is_none(),
			Err(SemanticError::Expired) => !public,
			Err(SemanticError::Denied(_)) => false,
			Err(SemanticError::LoginFailed | SemanticError::SignupFailed) => false,
		}
	}

	// Mirrors ImplProofs.read-tweet-authenticated-matches-spec.
	#[quickcheck]
	fn prop_read_tweet_authenticated_matches_spec(world: TestWorld) -> bool {
		let sid = world.query_sid;
		let tweet_id = world.query_post;
		let request = ReadTweet {
			token: Some(sid),
			tweet_id,
		};
		let valid = expected_valid(&world, sid);
		let readable = expected_can_read(&world, sid, tweet_id);

		match validate_read_tweet(&world, &request) {
			Ok(accepted) => {
				readable
					&& valid.is_some_and(|username| {
						accepted.tweet_id == tweet_id && accepted.viewer == Some(username)
					})
			}
			Err(SemanticError::Expired) => valid.is_none(),
			Err(SemanticError::Denied(reason)) => {
				valid.is_some() && !readable && reason == DenialReason::TargetUnreadable
			}
			Err(SemanticError::LoginFailed | SemanticError::SignupFailed) => false,
		}
	}

	// Mirrors ImplProofs.read-tweet-expired-dominates-denied.
	#[quickcheck]
	fn prop_read_tweet_expired_dominates_denied(world: TestWorld) -> bool {
		let sid = world.query_sid;
		if expected_valid(&world, sid).is_some() {
			return true;
		}
		let tweet_id = world.query_post;
		let result = validate_read_tweet(
			&world,
			&ReadTweet {
				token: Some(sid),
				tweet_id,
			},
		);

		matches!(result, Err(SemanticError::Expired))
	}

	// Mirrors ImplProofs.timeline-validation-matches-spec.
	#[quickcheck]
	fn prop_timeline_validation_matches_spec(world: TestWorld) -> bool {
		let sid = world.query_sid;
		let limit = world.limit;
		let valid = expected_valid(&world, sid).is_some();

		let public = validate_timeline(&world, &TimelineRequest::public(limit));
		let global = validate_timeline(&world, &TimelineRequest::authenticated_global(sid, limit));
		let personal = validate_timeline(&world, &TimelineRequest::personal(sid, limit));

		let public_ok = public
			== Ok(AcceptedTimeline {
				selection: TimelineSelection::Public,
				token: None,
				limit,
			});
		let global_ok = match global {
			Ok(accepted) => {
				valid
					&& accepted
						== AcceptedTimeline {
							selection: TimelineSelection::AuthenticatedGlobal,
							token: Some(sid),
							limit,
						}
			}
			Err(SemanticError::Expired) => !valid,
			Err(SemanticError::Denied(_)) => false,
			Err(SemanticError::LoginFailed | SemanticError::SignupFailed) => false,
		};
		let personal_ok = match personal {
			Ok(accepted) => {
				valid
					&& accepted
						== AcceptedTimeline {
							selection: TimelineSelection::Personal,
							token: Some(sid),
							limit,
						}
			}
			Err(SemanticError::Expired) => !valid,
			Err(SemanticError::Denied(_)) => false,
			Err(SemanticError::LoginFailed | SemanticError::SignupFailed) => false,
		};

		public_ok && global_ok && personal_ok
	}
}
