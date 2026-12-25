//! Validation rules and error contract for tweet reads and timeline requests.
//!
//! This module is the canonical pure-domain contract for the three read
//! endpoints. It is derived from `spec/Interface.agda` and `spec/Twitter.agda`
//! and fixes request shapes, structural rules, semantic precedence, and error
//! outcomes that the HTTP parser and dispatch layers must preserve. Request
//! parsing, Rocket handlers, persistence, and the final consolidated
//! malformed-request body policy are separate layers defined by follow-on
//! tasks.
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
//! This layer runs before any world or session lookup, never mutates state,
//! and never maps to HTTP `401` (`session_expired`) or `403`
//! (`access_denied`), because the frontend treats `401` specially as session
//! expiry. The exact malformed-request wire response is owned by the common
//! malformed-request and consolidation tasks.
//!
//! - `POST` and the exact route must match one of:
//!   - `/api/get-tweet`
//!   - `/api/global-timeline`
//!   - `/api/private-timeline`
//! - Exact body line counts are required. Extra or missing lines are
//!   malformed:
//!   - `get-tweet`: 1 line (`tweet_id`) or 2 lines (`token`, `tweet_id`)
//!   - `global-timeline`: 1 line (`n`) or 2 lines (`token`, `n`)
//!   - `private-timeline`: exactly 2 lines (`token`, `n`)
//!     For the variable-width endpoints, a missing body reports
//!     `WrongLineCount { expected: 1, actual: 0 }`; more than 2 lines reports
//!     `WrongLineCount { expected: 2, actual }`. For `private-timeline`, every
//!     non-2 count reports `expected: 2`.
//! - Token and tweet IDs are ASCII decimal digits fitting `u64`; limits are
//!   ASCII decimal digits fitting `usize`. Empty, signed, whitespace-padded,
//!   non-decimal, or overflowing values are malformed. Leading zeros are
//!   accepted because the value still fits. There are no length caps,
//!   trimming, normalization, or extra fields.
//! - An empty token line is malformed (`InvalidToken`), not anonymous.
//!   Anonymous access is encoded by omitting the token line.
//! - Contradictory request models are malformed
//!   (`ContradictorySession`): `Public` carrying a token,
//!   `AuthenticatedGlobal` or `Personal` lacking a token, or any other
//!   selection/token disagreement. A selection shape that does not correspond
//!   to a canonical timeline route/line-count pair is
//!   `InvalidSelection` ([`TimelineSelection::from_read_shape`]). Method
//!   mismatches and unknown routes are `UnsupportedMethodOrRoute`; the three
//!   canonical selections are exactly the route/line-count shapes listed
//!   above.
//! - A well-formed request whose session is unknown, `Unused`, `Revoked`, or
//!   `Active` without an account is semantic `Expired`, not malformed.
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
//! [`ValidationError::Denied`] with [`DenialReason::TargetUnreadable`],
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
//! | `Malformed` | not in spec | pending common malformed contract | not 401/403 |
//!
//! Denial reasons stay internal and collapse through
//! [`ValidationError::wire_error`] to [`WireError::AccessDenied`].
//! [`crate::timeline::TimelineError::Expired`] maps to
//! [`ValidationError::Expired`], so timeline selection and this validation
//! layer cannot diverge.

use crate::post_validation::{MalformedRequest, ValidationError};
use crate::session::{SessionId, SessionLookup, can_have_valid_session};
use crate::timeline::TimelineError;
use crate::tweet_summary::TweetId;
use crate::visibility::{TimelineReadWorld, can_read_post_as, is_post_public};

/// Exact method for all three read endpoints.
pub const READ_METHOD: &str = "POST";
/// Exact route for tweet reads.
pub const GET_TWEET_ROUTE: &str = "/api/get-tweet";
/// Exact route for global timeline reads (public or authenticated).
pub const GLOBAL_TIMELINE_ROUTE: &str = "/api/global-timeline";
/// Exact route for personal/private timeline reads.
pub const PRIVATE_TIMELINE_ROUTE: &str = "/api/private-timeline";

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

impl TimelineSelection {
	/// Derives the canonical timeline selection from a timeline route and body
	/// line count.
	///
	/// Returns [`MalformedRequest::InvalidSelection`] when `route` is not a
	/// timeline route or `line_count` matches no canonical selection shape.
	pub fn from_read_shape(route: &str, line_count: usize) -> Result<Self, MalformedRequest> {
		match (route, line_count) {
			(GLOBAL_TIMELINE_ROUTE, 1) => Ok(Self::Public),
			(GLOBAL_TIMELINE_ROUTE, 2) => Ok(Self::AuthenticatedGlobal),
			(PRIVATE_TIMELINE_ROUTE, 2) => Ok(Self::Personal),
			_ => Err(MalformedRequest::InvalidSelection),
		}
	}
}

/// A structurally valid timeline request.
///
/// The canonical constructors produce the valid token-presence combinations:
/// `Public` has no token, while `AuthenticatedGlobal` and `Personal` always
/// have a token. Fields remain public for deserialization, so a contradictory
/// combination can still be constructed directly; [`validate_timeline`]
/// rejects it as
/// [`crate::post_validation::MalformedRequest::ContradictorySession`].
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

/// Result of structurally decoding any of the three read endpoints.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ReadRequest {
	Tweet(ReadTweet),
	Timeline(TimelineRequest),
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

/// Structurally decodes a read request before any world or session lookup.
///
/// The method and route must match exactly, and `lines` must contain the
/// exact body line count for that endpoint. Structural failures return
/// [`ValidationError::Malformed`] and never `Expired` or `Denied`.
pub fn decode_read_request(
	method: &str,
	path: &str,
	lines: &[&str],
) -> Result<ReadRequest, ValidationError> {
	if method != READ_METHOD {
		return Err(malformed(MalformedRequest::UnsupportedMethodOrRoute));
	}

	match path {
		GET_TWEET_ROUTE => decode_get_tweet(lines),
		GLOBAL_TIMELINE_ROUTE => decode_global_timeline(lines),
		PRIVATE_TIMELINE_ROUTE => decode_private_timeline(lines),
		_ => Err(malformed(MalformedRequest::UnsupportedMethodOrRoute)),
	}
}

fn malformed(request: MalformedRequest) -> ValidationError {
	ValidationError::Malformed(request)
}

fn parse_ascii_decimal(
	value: &str,
	on_invalid: fn() -> ValidationError,
) -> Result<u64, ValidationError> {
	if value.is_empty() || !value.bytes().all(|byte| byte.is_ascii_digit()) {
		return Err(on_invalid());
	}
	value.parse::<u64>().map_err(|_| on_invalid())
}

fn invalid_token() -> ValidationError {
	malformed(MalformedRequest::InvalidToken)
}

fn invalid_tweet_id() -> ValidationError {
	malformed(MalformedRequest::InvalidTweetId)
}

fn invalid_limit() -> ValidationError {
	malformed(MalformedRequest::InvalidLimit)
}

fn decode_token(value: &str) -> Result<SessionId, ValidationError> {
	parse_ascii_decimal(value, invalid_token).map(SessionId::new)
}

fn decode_tweet_id(value: &str) -> Result<TweetId, ValidationError> {
	parse_ascii_decimal(value, invalid_tweet_id).map(TweetId::new)
}

fn decode_limit(value: &str) -> Result<usize, ValidationError> {
	if value.is_empty() || !value.bytes().all(|byte| byte.is_ascii_digit()) {
		return Err(invalid_limit());
	}
	value.parse::<usize>().map_err(|_| invalid_limit())
}

fn wrong_line_count(expected: usize, actual: usize) -> ValidationError {
	malformed(MalformedRequest::WrongLineCount { expected, actual })
}

fn decode_get_tweet(lines: &[&str]) -> Result<ReadRequest, ValidationError> {
	match lines {
		[tweet_id] => Ok(ReadRequest::Tweet(ReadTweet {
			token: None,
			tweet_id: decode_tweet_id(tweet_id)?,
		})),
		[token, tweet_id] => Ok(ReadRequest::Tweet(ReadTweet {
			token: Some(decode_token(token)?),
			tweet_id: decode_tweet_id(tweet_id)?,
		})),
		_ => Err(wrong_line_count(
			if lines.is_empty() { 1 } else { 2 },
			lines.len(),
		)),
	}
}

fn selection_for(route: &str, line_count: usize) -> Result<TimelineSelection, ValidationError> {
	TimelineSelection::from_read_shape(route, line_count).map_err(malformed)
}

fn decode_global_timeline(lines: &[&str]) -> Result<ReadRequest, ValidationError> {
	match lines {
		[limit] => Ok(ReadRequest::Timeline(TimelineRequest {
			selection: selection_for(GLOBAL_TIMELINE_ROUTE, 1)?,
			token: None,
			limit: decode_limit(limit)?,
		})),
		[token, limit] => Ok(ReadRequest::Timeline(TimelineRequest {
			selection: selection_for(GLOBAL_TIMELINE_ROUTE, 2)?,
			token: Some(decode_token(token)?),
			limit: decode_limit(limit)?,
		})),
		_ => Err(wrong_line_count(
			if lines.is_empty() { 1 } else { 2 },
			lines.len(),
		)),
	}
}

fn decode_private_timeline(lines: &[&str]) -> Result<ReadRequest, ValidationError> {
	match lines {
		[token, limit] => Ok(ReadRequest::Timeline(TimelineRequest {
			selection: selection_for(PRIVATE_TIMELINE_ROUTE, 2)?,
			token: Some(decode_token(token)?),
			limit: decode_limit(limit)?,
		})),
		_ => Err(wrong_line_count(2, lines.len())),
	}
}

/// Validates a tweet-read request after structural decoding.
///
/// Anonymous requests require a public live post; authenticated requests
/// validate the session before checking post readability. `Expired`
/// dominates `Denied`.
pub fn validate_read_tweet<W: TimelineReadWorld>(
	world: &W,
	request: &ReadTweet,
) -> Result<AcceptedTweetRead, ValidationError> {
	let Some(sid) = request.token else {
		if is_post_public(world, request.tweet_id) {
			return Ok(AcceptedTweetRead {
				tweet_id: request.tweet_id,
				viewer: None,
			});
		}
		return Err(ValidationError::Expired);
	};

	let Some(session) = can_have_valid_session(world, sid) else {
		return Err(ValidationError::Expired);
	};
	if !can_read_post_as(world, &session.username, request.tweet_id) {
		return Err(ValidationError::Denied(
			crate::post_validation::DenialReason::TargetUnreadable,
		));
	}

	Ok(AcceptedTweetRead {
		tweet_id: request.tweet_id,
		viewer: Some(session.username),
	})
}

/// Validates a timeline request after structural decoding.
///
/// Contradictory selection/token combinations are malformed. Public requests
/// perform no session lookup; authenticated global and personal requests
/// validate the session before any candidate read. There is no denial path.
pub fn validate_timeline<W: SessionLookup>(
	world: &W,
	request: &TimelineRequest,
) -> Result<AcceptedTimeline, ValidationError> {
	match (request.selection, request.token) {
		(TimelineSelection::Public, None) => Ok(AcceptedTimeline {
			selection: TimelineSelection::Public,
			token: None,
			limit: request.limit,
		}),
		(TimelineSelection::Public, Some(_))
		| (TimelineSelection::AuthenticatedGlobal, None)
		| (TimelineSelection::Personal, None) => Err(malformed(MalformedRequest::ContradictorySession)),
		(selection, Some(sid)) => {
			if can_have_valid_session(world, sid).is_none() {
				return Err(ValidationError::Expired);
			}
			Ok(AcceptedTimeline {
				selection,
				token: Some(sid),
				limit: request.limit,
			})
		}
	}
}

impl From<TimelineError> for ValidationError {
	/// Maps timeline selection's only contract error onto the shared
	/// validation taxonomy.
	fn from(error: TimelineError) -> Self {
		match error {
			TimelineError::Expired => ValidationError::Expired,
		}
	}
}

#[cfg(test)]
mod tests {
	use std::cell::Cell;

	use quickcheck::{Arbitrary, Gen, empty_shrinker};
	use quickcheck_macros::quickcheck;

	use super::{
		AcceptedTimeline, AcceptedTweetRead, GET_TWEET_ROUTE, GLOBAL_TIMELINE_ROUTE,
		PRIVATE_TIMELINE_ROUTE, READ_METHOD, ReadRequest, ReadTweet, TimelineRequest,
		TimelineSelection, decode_read_request, validate_read_tweet, validate_timeline,
	};
	use crate::post_validation::{DenialReason, MalformedRequest, ValidationError, WireError};
	use crate::session::{SessionId, SessionLookup, SessionStatus, can_have_valid_session};
	use crate::timeline::{
		PostRecord, TimelineError, TimelineSnapshot, select_authenticated_global, select_personal,
		select_public,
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
	fn canonical_constructors_encode_valid_token_presence() {
		let sid = SessionId::new(9);

		assert_eq!(
			TimelineRequest::public(0),
			TimelineRequest {
				selection: TimelineSelection::Public,
				token: None,
				limit: 0,
			}
		);
		assert_eq!(
			TimelineRequest::authenticated_global(sid, 12),
			TimelineRequest {
				selection: TimelineSelection::AuthenticatedGlobal,
				token: Some(sid),
				limit: 12,
			}
		);
		assert_eq!(
			TimelineRequest::personal(sid, 34),
			TimelineRequest {
				selection: TimelineSelection::Personal,
				token: Some(sid),
				limit: 34,
			}
		);
	}

	#[test]
	fn valid_request_shapes_decode_to_canonical_models() {
		assert_eq!(
			decode_read_request(READ_METHOD, GET_TWEET_ROUTE, &["7"]),
			Ok(ReadRequest::Tweet(ReadTweet {
				token: None,
				tweet_id: TweetId::new(7),
			}))
		);
		assert_eq!(
			decode_read_request(READ_METHOD, GET_TWEET_ROUTE, &["9", "7"]),
			Ok(ReadRequest::Tweet(ReadTweet {
				token: Some(SessionId::new(9)),
				tweet_id: TweetId::new(7),
			}))
		);
		assert_eq!(
			decode_read_request(READ_METHOD, GLOBAL_TIMELINE_ROUTE, &["0"]),
			Ok(ReadRequest::Timeline(TimelineRequest {
				selection: TimelineSelection::Public,
				token: None,
				limit: 0,
			}))
		);
		assert_eq!(
			decode_read_request(READ_METHOD, GLOBAL_TIMELINE_ROUTE, &["9", "0"]),
			Ok(ReadRequest::Timeline(TimelineRequest {
				selection: TimelineSelection::AuthenticatedGlobal,
				token: Some(SessionId::new(9)),
				limit: 0,
			}))
		);
		assert_eq!(
			decode_read_request(READ_METHOD, PRIVATE_TIMELINE_ROUTE, &["9", "0"]),
			Ok(ReadRequest::Timeline(TimelineRequest {
				selection: TimelineSelection::Personal,
				token: Some(SessionId::new(9)),
				limit: 0,
			}))
		);
	}

	#[test]
	fn leading_zeros_and_type_maxima_are_valid() {
		let max_token = u64::MAX.to_string();
		let max_id = u64::MAX.to_string();
		let max_limit = usize::MAX.to_string();
		let long_zero = "0".repeat(1000);

		assert_eq!(
			decode_read_request(READ_METHOD, GET_TWEET_ROUTE, &["0007"]),
			Ok(ReadRequest::Tweet(anonymous_read(7)))
		);
		assert_eq!(
			decode_read_request(
				READ_METHOD,
				GET_TWEET_ROUTE,
				&[max_token.as_str(), max_id.as_str()]
			),
			Ok(ReadRequest::Tweet(ReadTweet {
				token: Some(SessionId::new(u64::MAX)),
				tweet_id: TweetId::new(u64::MAX),
			}))
		);
		assert_eq!(
			decode_read_request(READ_METHOD, GLOBAL_TIMELINE_ROUTE, &[long_zero.as_str()]),
			Ok(ReadRequest::Timeline(TimelineRequest {
				selection: TimelineSelection::Public,
				token: None,
				limit: 0,
			}))
		);
		assert_eq!(
			decode_read_request(READ_METHOD, GLOBAL_TIMELINE_ROUTE, &["00"]),
			Ok(ReadRequest::Timeline(TimelineRequest {
				selection: TimelineSelection::Public,
				token: None,
				limit: 0,
			}))
		);
		assert_eq!(
			decode_read_request(
				READ_METHOD,
				PRIVATE_TIMELINE_ROUTE,
				&[max_token.as_str(), max_limit.as_str()]
			),
			Ok(ReadRequest::Timeline(TimelineRequest {
				selection: TimelineSelection::Personal,
				token: Some(SessionId::new(u64::MAX)),
				limit: usize::MAX,
			}))
		);
	}

	#[test]
	fn invalid_selection_shapes_are_malformed() {
		let cases = [
			(GET_TWEET_ROUTE, 1),
			(GET_TWEET_ROUTE, 2),
			("/api/unknown", 1),
			(GLOBAL_TIMELINE_ROUTE, 0),
			(GLOBAL_TIMELINE_ROUTE, 3),
			(PRIVATE_TIMELINE_ROUTE, 0),
			(PRIVATE_TIMELINE_ROUTE, 1),
			(PRIVATE_TIMELINE_ROUTE, 3),
		];

		for (route, line_count) in cases {
			let error = TimelineSelection::from_read_shape(route, line_count).unwrap_err();
			assert_eq!(error, MalformedRequest::InvalidSelection);
			assert_eq!(
				ValidationError::Malformed(error).wire_error(),
				WireError::Malformed
			);
		}

		assert_eq!(
			TimelineSelection::from_read_shape(GLOBAL_TIMELINE_ROUTE, 1),
			Ok(TimelineSelection::Public)
		);
		assert_eq!(
			TimelineSelection::from_read_shape(GLOBAL_TIMELINE_ROUTE, 2),
			Ok(TimelineSelection::AuthenticatedGlobal)
		);
		assert_eq!(
			TimelineSelection::from_read_shape(PRIVATE_TIMELINE_ROUTE, 2),
			Ok(TimelineSelection::Personal)
		);
	}

	#[test]
	fn unsupported_method_or_route_is_malformed_never_expired_or_denied() {
		let bad_routes = [
			("GET", GET_TWEET_ROUTE),
			("POST", "/api/get-tweet/"),
			("POST", "/api/Get-Tweet"),
			("POST", "/api/unknown"),
			("get", GLOBAL_TIMELINE_ROUTE),
			("PUT", GLOBAL_TIMELINE_ROUTE),
			("POST", "/api/private-timeline/extra"),
			("DELETE", PRIVATE_TIMELINE_ROUTE),
		];

		for (method, path) in bad_routes {
			let error = decode_read_request(method, path, &["1"]).unwrap_err();
			assert_eq!(
				error,
				ValidationError::Malformed(MalformedRequest::UnsupportedMethodOrRoute)
			);
			assert_eq!(error.wire_error(), WireError::Malformed);
			assert_ne!(error.wire_error(), WireError::SessionExpired);
			assert_ne!(error.wire_error(), WireError::AccessDenied);
		}
	}

	#[test]
	fn wrong_line_counts_are_malformed() {
		let cases: [(&str, &[&str], usize, usize); 10] = [
			(GET_TWEET_ROUTE, &[], 1, 0),
			(GET_TWEET_ROUTE, &["1", "2", "3"], 2, 3),
			(GLOBAL_TIMELINE_ROUTE, &[], 1, 0),
			(GLOBAL_TIMELINE_ROUTE, &["1", "2", "3"], 2, 3),
			(PRIVATE_TIMELINE_ROUTE, &[], 2, 0),
			(PRIVATE_TIMELINE_ROUTE, &["1"], 2, 1),
			(PRIVATE_TIMELINE_ROUTE, &["1", "2", "3"], 2, 3),
			(GET_TWEET_ROUTE, &["1", "2", "3", "4"], 2, 4),
			(GLOBAL_TIMELINE_ROUTE, &["1", "2", "3", "4"], 2, 4),
			(PRIVATE_TIMELINE_ROUTE, &["1", "2", "3", "4"], 2, 4),
		];

		for (path, lines, expected, actual) in cases {
			let error = decode_read_request(READ_METHOD, path, lines).unwrap_err();
			assert_eq!(
				error,
				ValidationError::Malformed(MalformedRequest::WrongLineCount { expected, actual })
			);
			assert_eq!(error.wire_error(), WireError::Malformed);
		}
	}

	#[test]
	fn invalid_numeric_fields_are_malformed() {
		let mut invalid = vec![
			String::new(),
			" ".to_owned(),
			"\t".to_owned(),
			"\n".to_owned(),
			" 1".to_owned(),
			"1 ".to_owned(),
			"+1".to_owned(),
			"-1".to_owned(),
			"1.0".to_owned(),
			"abc".to_owned(),
			"１".to_owned(),
			"0x1".to_owned(),
			"1\n2".to_owned(),
			format!("{}0", u64::MAX),
			format!("{}0", usize::MAX),
		];
		invalid.sort();
		invalid.dedup();

		for value in invalid {
			let value = value.as_str();

			assert_eq!(
				decode_read_request(READ_METHOD, GET_TWEET_ROUTE, &[value]),
				Err(ValidationError::Malformed(MalformedRequest::InvalidTweetId))
			);
			assert_eq!(
				decode_read_request(READ_METHOD, GET_TWEET_ROUTE, &[value, "7"]),
				Err(ValidationError::Malformed(MalformedRequest::InvalidToken))
			);
			assert_eq!(
				decode_read_request(READ_METHOD, GET_TWEET_ROUTE, &["7", value]),
				Err(ValidationError::Malformed(MalformedRequest::InvalidTweetId))
			);
			assert_eq!(
				decode_read_request(READ_METHOD, GLOBAL_TIMELINE_ROUTE, &[value]),
				Err(ValidationError::Malformed(MalformedRequest::InvalidLimit))
			);
			assert_eq!(
				decode_read_request(READ_METHOD, GLOBAL_TIMELINE_ROUTE, &[value, "0"]),
				Err(ValidationError::Malformed(MalformedRequest::InvalidToken))
			);
			assert_eq!(
				decode_read_request(READ_METHOD, GLOBAL_TIMELINE_ROUTE, &["7", value]),
				Err(ValidationError::Malformed(MalformedRequest::InvalidLimit))
			);
			assert_eq!(
				decode_read_request(READ_METHOD, PRIVATE_TIMELINE_ROUTE, &[value, "0"]),
				Err(ValidationError::Malformed(MalformedRequest::InvalidToken))
			);
			assert_eq!(
				decode_read_request(READ_METHOD, PRIVATE_TIMELINE_ROUTE, &["7", value]),
				Err(ValidationError::Malformed(MalformedRequest::InvalidLimit))
			);
		}
	}

	#[test]
	fn empty_token_line_is_malformed_not_anonymous() {
		let cases = [
			(GET_TWEET_ROUTE, vec!["", "7"]),
			(GLOBAL_TIMELINE_ROUTE, vec!["", "0"]),
			(PRIVATE_TIMELINE_ROUTE, vec!["", "0"]),
		];

		for (path, lines) in cases {
			assert_eq!(
				decode_read_request(READ_METHOD, path, &lines),
				Err(ValidationError::Malformed(MalformedRequest::InvalidToken))
			);
		}

		assert_eq!(
			decode_read_request(READ_METHOD, GET_TWEET_ROUTE, &["7"]),
			Ok(ReadRequest::Tweet(anonymous_read(7)))
		);
	}

	#[test]
	fn contradictory_timeline_selection_and_token_are_malformed() {
		let world = test_world(vec![post(1, "bob", Visibility::Everyone, PostStatus::Live)]);
		let sid = SessionId::new(1);
		let bad_requests = [
			TimelineRequest {
				selection: TimelineSelection::Public,
				token: Some(sid),
				limit: 0,
			},
			TimelineRequest {
				selection: TimelineSelection::AuthenticatedGlobal,
				token: None,
				limit: 10,
			},
			TimelineRequest {
				selection: TimelineSelection::Personal,
				token: None,
				limit: 10,
			},
		];

		for request in bad_requests {
			let error = validate_timeline(&world, &request).unwrap_err();
			assert_eq!(
				error,
				ValidationError::Malformed(MalformedRequest::ContradictorySession)
			);
			assert_eq!(error.wire_error(), WireError::Malformed);
		}

		assert_eq!(world.session_calls.get(), 0);
		assert_eq!(world.account_calls.get(), 0);
		assert_eq!(world.post_calls.get(), 0);
		assert_eq!(world.follow_calls.get(), 0);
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
			assert_eq!(result, Err(ValidationError::Expired));
			assert!(!matches!(result, Err(ValidationError::Denied(_))));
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
				Err(ValidationError::Denied(DenialReason::TargetUnreadable))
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
				assert_eq!(result, Err(ValidationError::Expired));
				assert!(!matches!(result, Err(ValidationError::Denied(_))));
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
							assert_eq!(result, Err(ValidationError::Expired));
							assert!(!matches!(result, Err(ValidationError::Denied(_))));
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
	fn timeline_expired_error_maps_to_validation_expired() {
		assert_eq!(
			ValidationError::from(TimelineError::Expired),
			ValidationError::Expired
		);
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
						assert_eq!(global_validation, Err(ValidationError::Expired));
						assert_eq!(ValidationError::from(error), ValidationError::Expired);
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
						assert_eq!(personal_validation, Err(ValidationError::Expired));
						assert_eq!(ValidationError::from(error), ValidationError::Expired);
					}
				}
			}
		}
	}

	#[test]
	fn read_errors_map_to_shared_wire_classes() {
		assert_eq!(
			ValidationError::Expired.wire_error(),
			WireError::SessionExpired
		);
		for reason in [
			DenialReason::ParentUnreadable,
			DenialReason::PostMissing,
			DenialReason::NotAuthor,
			DenialReason::TargetUnreadable,
		] {
			assert_eq!(
				ValidationError::Denied(reason).wire_error(),
				WireError::AccessDenied
			);
		}

		for malformed in [
			MalformedRequest::UnsupportedMethodOrRoute,
			MalformedRequest::WrongLineCount {
				expected: 1,
				actual: 0,
			},
			MalformedRequest::InvalidToken,
			MalformedRequest::InvalidTweetId,
			MalformedRequest::InvalidLimit,
			MalformedRequest::InvalidSelection,
			MalformedRequest::ContradictorySession,
		] {
			let error = ValidationError::Malformed(malformed);
			assert_eq!(error.wire_error(), WireError::Malformed);
			assert_ne!(error.wire_error(), WireError::SessionExpired);
			assert_ne!(error.wire_error(), WireError::AccessDenied);
		}
	}

	#[derive(Debug, Clone)]
	enum TestFailure {
		Malformed(MalformedRequest),
		Expired,
		Denied(DenialReason),
	}

	impl Arbitrary for TestFailure {
		fn arbitrary(g: &mut Gen) -> Self {
			match *g
				.choose(&[0u8, 1, 2, 3])
				.expect("failure class table is non-empty")
			{
				0 => TestFailure::Malformed(
					match *g
						.choose(&[0u8, 1, 2, 3, 4, 5, 6])
						.expect("malformed table is non-empty")
					{
						0 => MalformedRequest::UnsupportedMethodOrRoute,
						1 => MalformedRequest::WrongLineCount {
							expected: usize::arbitrary(g),
							actual: usize::arbitrary(g),
						},
						2 => MalformedRequest::InvalidToken,
						3 => MalformedRequest::InvalidTweetId,
						4 => MalformedRequest::InvalidLimit,
						5 => MalformedRequest::InvalidSelection,
						_ => MalformedRequest::ContradictorySession,
					},
				),
				1 => TestFailure::Expired,
				2 => TestFailure::Denied(DenialReason::TargetUnreadable),
				_ => TestFailure::Denied(
					match *g
						.choose(&[0u8, 1, 2, 3])
						.expect("denial table is non-empty")
					{
						0 => DenialReason::ParentUnreadable,
						1 => DenialReason::PostMissing,
						2 => DenialReason::NotAuthor,
						_ => DenialReason::TargetUnreadable,
					},
				),
			}
		}

		fn shrink(&self) -> Box<dyn Iterator<Item = Self>> {
			empty_shrinker()
		}
	}

	impl TestFailure {
		fn into_validation_error(self) -> ValidationError {
			match self {
				TestFailure::Malformed(request) => ValidationError::Malformed(request),
				TestFailure::Expired => ValidationError::Expired,
				TestFailure::Denied(reason) => ValidationError::Denied(reason),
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
			Err(ValidationError::Expired) => !public,
			Err(ValidationError::Denied(_)) => false,
			Err(ValidationError::Malformed(_)) => false,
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
			Err(ValidationError::Expired) => valid.is_none(),
			Err(ValidationError::Denied(reason)) => {
				valid.is_some() && !readable && reason == DenialReason::TargetUnreadable
			}
			Err(ValidationError::Malformed(_)) => false,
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

		matches!(result, Err(ValidationError::Expired))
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
			Err(ValidationError::Expired) => !valid,
			Err(ValidationError::Denied(_)) => false,
			Err(ValidationError::Malformed(_)) => false,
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
			Err(ValidationError::Expired) => !valid,
			Err(ValidationError::Denied(_)) => false,
			Err(ValidationError::Malformed(_)) => false,
		};

		public_ok && global_ok && personal_ok
	}

	// Mirrors ImplProofs.read-validation-wire-mapping.
	#[quickcheck]
	fn prop_read_validation_error_mapping(failure: TestFailure) -> bool {
		let error = failure.into_validation_error();
		let wire = error.wire_error();

		match error {
			ValidationError::Malformed(_) => {
				wire == WireError::Malformed
					&& wire != WireError::SessionExpired
					&& wire != WireError::AccessDenied
			}
			ValidationError::Expired => {
				wire == WireError::SessionExpired
					&& wire != WireError::Malformed
					&& wire != WireError::AccessDenied
			}
			ValidationError::Denied(_) => {
				wire == WireError::AccessDenied
					&& wire != WireError::Malformed
					&& wire != WireError::SessionExpired
			}
		}
	}
}
