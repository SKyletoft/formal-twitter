//! Validation rules and error contract for like, unlike, follow, and unfollow
//! requests.
//!
//! This module is the pure-domain contract for the four interaction requests,
//! derived from `spec/Interface.agda` and `spec/Twitter.agda`. It mirrors
//! `post_validation.rs`: request shapes, structural rules, semantic
//! precedence, and error outcomes are fixed here for the HTTP parser and
//! dispatch layers to preserve. Request parsing, Rocket handlers,
//! persistence/mutation, timeline responses, and the final consolidated
//! malformed-request body policy are separate follow-on layers.
//!
//! # Spec-derived request mapping
//!
//! | Request | Action (`Interface.agda:38-41`) | Command (`Interface.agda:351-354`) | Body lines (`Interface.agda:84-123`) | Route |
//! |---|---|---|---|---|
//! | Like | `like token tweet_id` | `like sid pid` | token, tweet ID | `POST /api/like-tweet` |
//! | Unlike | `unlike token tweet_id` | `unlike sid pid` | token, tweet ID | `POST /api/unlike-tweet` |
//! | Follow | `follow token username` | `follow sid username` | token, username | `POST /api/follow-user` |
//! | Unfollow | `unfollow token username` | `unfollow sid username` | token, username | `POST /api/unfollow-user` |
//!
//! # Endpoint-specific structural rules
//!
//! These rules belong to the structural layer that runs before any world or
//! session inspection. Their exact malformed-request wire response is owned
//! by the common malformed-request and consolidation tasks; it must never use
//! HTTP `401` (`session_expired`) or `403` (`access_denied`), because the
//! frontend treats `401` specially as session expiry.
//!
//! - The exact method and route must match:
//!   - `POST /api/like-tweet`
//!   - `POST /api/unlike-tweet`
//!   - `POST /api/follow-user`
//!   - `POST /api/unfollow-user`
//! - Exactly 2 body lines are required for every interaction request.
//! - Token and tweet IDs are ASCII decimal digits fitting the implementation's
//!   `u64` ID type. Non-decimal, signed, whitespace-padded, empty, or
//!   overflowing values are malformed.
//! - Follow/unfollow usernames are arbitrary single-line UTF-8 strings. The
//!   spec places no predicate on the `String` followee: there is no trimming,
//!   normalization, case folding, length cap, charset restriction, or
//!   account-existence requirement. Empty usernames are structurally valid.
//!   Line breaks are body framing, so a multi-line value violates the
//!   line-count rule above.
//! - Structural failures are detected before world/session inspection. They
//!   never mutate the world and never map to `expired` or `denied`.
//!
//! # Semantic validation and precedence
//!
//! For an already structurally valid request, all four endpoints begin with
//! session validation using [`crate::session::can_have_valid_session`]
//! (`ValidSession`, `Twitter.agda:145-154`). `Unused` (including unknown IDs),
//! `Revoked`, and `Active` sessions without an account all yield
//! [`ValidationError::Expired`], matching `failed-access`
//! (`Twitter.agda:462-466`). `Expired` always dominates `Denied`.
//!
//! ## Like and unlike
//!
//! After session validation, both require [`crate::visibility::can_read_post`]
//! (`CanReadPost`, `Twitter.agda:166-185`, `:283-338`):
//!
//! - `like-post` (`Twitter.agda:585-611`) requires `ValidSession` and
//!   `CanReadPost`, and produces `success`.
//! - `unlike-post` (`Twitter.agda:619-645`) has the same validation
//!   prerequisites and produces `success`.
//! - `failed-like-post` (`:613-617`) and `failed-unlike-post` (`:647-651`)
//!   deny when the session is valid but `CanReadPost` is false.
//!
//! Deny when the target post is missing, deleted, or `followers-only` and the
//! validated user does not follow the author. There is no implicit self-follow
//! exception, matching `can_read_post`. All unreadable-target causes collapse
//! to [`DenialReason::TargetUnreadable`] on the wire: the response makes no
//! reason distinction.
//!
//! Validation must not inspect `Post.likes`. `like-post` only requires
//! membership after the transition and `unlike-post` only requires
//! non-membership after it, so liking an already-liked post and unliking a
//! not-liked post are accepted/idempotent. Duplicate prevention belongs to the
//! mutation layer under `no-duplicate-likes` (`Twitter.agda:102-105`).
//!
//! Unlike is also read-gated: a previously liked post that is deleted, or that
//! becomes unreadable because the user unfollowed its author, cannot be
//! unliked and returns `Denied`. Note that `unlike-post` names the before
//! state `post'` and the after state `post`.
//!
//! ## Follow and unfollow
//!
//! - `follow-user` (`Twitter.agda:653-662`): valid session only; updates
//!   `follows` via `add-follower` (`Twitter.agda:369-372`). No denial rule.
//! - `unfollow-user` (`Twitter.agda:664-673`): valid session only; updates
//!   `follows` via `remove-follower` (`Twitter.agda:374-377`). No denial rule.
//!
//! Any structurally valid request is accepted whenever the session is valid,
//! including following/unfollowing a nonexistent account, following/unfollowing
//! oneself, following an already-followed account, and unfollowing an
//! unfollowed account. Validation accepts the exact followee string without
//! lookup, normalization, or case folding. Follow/unfollow need only
//! [`SessionLookup`] and must never inspect posts, follows, or account
//! existence.
//!
//! Validation is read-only and O(1). The mutation layer is responsible for
//! inserting/removing the like without duplicates and for the
//! `add-follower`/`remove-follower` update semantics.
//!
//! # Domain errors and wire outcome mapping
//!
//! [`DenialReason`] values exist only for diagnostics and collapse through
//! [`ValidationError::wire_error`] to [`WireError::AccessDenied`].
//!
//! | Validation outcome | Spec `Result` | `Response` (`Interface.agda:203-309`) | HTTP |
//! |---|---|---|---|
//! | Accepted | `success` | `ok` | 200 empty body |
//! | `Expired` | `expired` | `outdated-login-token` | 401 `{"error": "session_expired"}` |
//! | `Denied` (like/unlike only) | `denied` | `permission-error` | 403 `{"error": "access_denied"}` |
//! | `Malformed` | not in spec | pending common malformed contract | not 401/403 |
//!
//! Unlike post/reply, an accepted interaction produces `Result success`, not
//! `created-post`, so the response has no created-post ID and an empty body.

use crate::post_validation::{DenialReason, ValidationError};
use crate::session::{SessionId, SessionLookup, can_have_valid_session};
use crate::tweet_summary::TweetId;
use crate::visibility::{TimelineReadWorld, can_read_post};

/// A structurally valid like request.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LikeTweet {
	pub token: SessionId,
	pub tweet_id: TweetId,
}

/// A structurally valid unlike request.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UnlikeTweet {
	pub token: SessionId,
	pub tweet_id: TweetId,
}

/// A structurally valid follow request.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FollowUser {
	pub token: SessionId,
	pub followee: String,
}

/// A structurally valid unfollow request.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UnfollowUser {
	pub token: SessionId,
	pub followee: String,
}

/// Accepted like outcome handed to the mutation layer.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AcceptedLike {
	pub username: String,
	pub tweet_id: TweetId,
}

/// Accepted unlike outcome handed to the mutation layer.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AcceptedUnlike {
	pub username: String,
	pub tweet_id: TweetId,
}

/// Accepted follow outcome handed to the mutation layer.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AcceptedFollow {
	pub follower: String,
	pub followee: String,
}

/// Accepted unfollow outcome handed to the mutation layer.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AcceptedUnfollow {
	pub follower: String,
	pub followee: String,
}

/// Validates a like request after structural decoding.
pub fn validate_like<W: TimelineReadWorld>(
	world: &W,
	request: &LikeTweet,
) -> Result<AcceptedLike, ValidationError> {
	let Some(session) = can_have_valid_session(world, request.token) else {
		return Err(ValidationError::Expired);
	};

	if !can_read_post(world, request.token, request.tweet_id) {
		return Err(ValidationError::Denied(DenialReason::TargetUnreadable));
	}

	Ok(AcceptedLike {
		username: session.username,
		tweet_id: request.tweet_id,
	})
}

/// Validates an unlike request after structural decoding.
pub fn validate_unlike<W: TimelineReadWorld>(
	world: &W,
	request: &UnlikeTweet,
) -> Result<AcceptedUnlike, ValidationError> {
	let Some(session) = can_have_valid_session(world, request.token) else {
		return Err(ValidationError::Expired);
	};

	if !can_read_post(world, request.token, request.tweet_id) {
		return Err(ValidationError::Denied(DenialReason::TargetUnreadable));
	}

	Ok(AcceptedUnlike {
		username: session.username,
		tweet_id: request.tweet_id,
	})
}

/// Validates a follow request after structural decoding.
pub fn validate_follow<W: SessionLookup>(
	world: &W,
	request: &FollowUser,
) -> Result<AcceptedFollow, ValidationError> {
	let Some(session) = can_have_valid_session(world, request.token) else {
		return Err(ValidationError::Expired);
	};

	Ok(AcceptedFollow {
		follower: session.username,
		followee: request.followee.clone(),
	})
}

/// Validates an unfollow request after structural decoding.
pub fn validate_unfollow<W: SessionLookup>(
	world: &W,
	request: &UnfollowUser,
) -> Result<AcceptedUnfollow, ValidationError> {
	let Some(session) = can_have_valid_session(world, request.token) else {
		return Err(ValidationError::Expired);
	};

	Ok(AcceptedUnfollow {
		follower: session.username,
		followee: request.followee.clone(),
	})
}

#[cfg(test)]
mod tests {
	use quickcheck::{Arbitrary, Gen, empty_shrinker};
	use quickcheck_macros::quickcheck;

	use super::{
		AcceptedFollow, AcceptedLike, AcceptedUnfollow, AcceptedUnlike, FollowUser, LikeTweet,
		UnfollowUser, UnlikeTweet, validate_follow, validate_like, validate_unfollow,
		validate_unlike,
	};
	use crate::post_validation::{DenialReason, MalformedRequest, ValidationError, WireError};
	use crate::session::{SessionId, SessionLookup, SessionStatus, can_have_valid_session};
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
		followee: String,
	}

	impl SessionLookup for TestWorld {
		type Account = u8;

		fn session_status(&self, sid: SessionId) -> SessionStatus {
			if sid == self.known_sid {
				self.status.clone()
			} else {
				SessionStatus::Unused
			}
		}

		fn account_at(&self, username: &str) -> Option<u8> {
			if username == self.account_user {
				self.account
			} else {
				None
			}
		}
	}

	impl TimelineReadWorld for TestWorld {
		fn post_at(&self, id: TweetId) -> Option<PostView<'_>> {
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
			let followee = match &status {
				SessionStatus::Active(user) if bool::arbitrary(g) => user.clone(),
				_ => String::arbitrary(g),
			};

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
				followee,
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
			followee: "bob".to_owned(),
		}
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

	fn like_request(token: u64, tweet_id: u64) -> LikeTweet {
		LikeTweet {
			token: SessionId::new(token),
			tweet_id: TweetId::new(tweet_id),
		}
	}

	fn unlike_request(token: u64, tweet_id: u64) -> UnlikeTweet {
		UnlikeTweet {
			token: SessionId::new(token),
			tweet_id: TweetId::new(tweet_id),
		}
	}

	fn follow_request(token: u64, followee: &str) -> FollowUser {
		FollowUser {
			token: SessionId::new(token),
			followee: followee.to_owned(),
		}
	}

	fn unfollow_request(token: u64, followee: &str) -> UnfollowUser {
		UnfollowUser {
			token: SessionId::new(token),
			followee: followee.to_owned(),
		}
	}

	fn invalid_session_worlds() -> Vec<TestWorld> {
		let mut unused = test_world(Vec::new());
		unused.status = SessionStatus::Unused;

		let mut revoked = test_world(Vec::new());
		revoked.status = SessionStatus::Revoked;

		let mut active_without_account = test_world(Vec::new());
		active_without_account.account = None;

		let mut active_owner_missing = test_world(Vec::new());
		active_owner_missing.status = SessionStatus::Active("bob".to_owned());

		let mut unknown_sid = test_world(Vec::new());
		unknown_sid.known_sid = SessionId::new(2);
		unknown_sid.query_sid = SessionId::new(2);

		vec![
			unused,
			revoked,
			active_without_account,
			active_owner_missing,
			unknown_sid,
		]
	}

	#[test]
	fn like_and_unlike_accept_readable_public_and_followed_private_posts() {
		let public = test_world(vec![post(9, "bob", Visibility::Everyone, PostStatus::Live)]);
		let private = test_world(vec![post(
			9,
			"bob",
			Visibility::FollowersOnly,
			PostStatus::Live,
		)]);

		for world in [public, private] {
			assert_eq!(
				validate_like(&world, &like_request(1, 9)),
				Ok(AcceptedLike {
					username: "alice".to_owned(),
					tweet_id: TweetId::new(9),
				})
			);
			assert_eq!(
				validate_unlike(&world, &unlike_request(1, 9)),
				Ok(AcceptedUnlike {
					username: "alice".to_owned(),
					tweet_id: TweetId::new(9),
				})
			);
		}
	}

	#[test]
	fn like_and_unlike_accept_own_public_post() {
		let own_public = test_world(vec![post(
			1,
			"alice",
			Visibility::Everyone,
			PostStatus::Live,
		)]);

		assert_eq!(
			validate_like(&own_public, &like_request(1, 1)),
			Ok(AcceptedLike {
				username: "alice".to_owned(),
				tweet_id: TweetId::new(1),
			})
		);
		assert_eq!(
			validate_unlike(&own_public, &unlike_request(1, 1)),
			Ok(AcceptedUnlike {
				username: "alice".to_owned(),
				tweet_id: TweetId::new(1),
			})
		);
	}

	#[test]
	fn like_and_unlike_deny_missing_deleted_and_unfollowed_private_posts() {
		let missing = test_world(Vec::new());
		let deleted_public = test_world(vec![post(
			1,
			"bob",
			Visibility::Everyone,
			PostStatus::Deleted,
		)]);
		let deleted_private = test_world(vec![post(
			1,
			"bob",
			Visibility::FollowersOnly,
			PostStatus::Deleted,
		)]);
		let mut private_unfollowed = test_world(vec![post(
			1,
			"bob",
			Visibility::FollowersOnly,
			PostStatus::Live,
		)]);
		private_unfollowed.follow_result = false;

		for world in [missing, deleted_public, deleted_private, private_unfollowed] {
			assert_eq!(
				validate_like(&world, &like_request(1, 1)),
				Err(ValidationError::Denied(DenialReason::TargetUnreadable))
			);
			assert_eq!(
				validate_unlike(&world, &unlike_request(1, 1)),
				Err(ValidationError::Denied(DenialReason::TargetUnreadable))
			);
		}
	}

	#[test]
	fn like_and_unlike_self_follow_has_no_implicit_exception() {
		let private_self = test_world(vec![post(
			1,
			"alice",
			Visibility::FollowersOnly,
			PostStatus::Live,
		)]);

		assert_eq!(
			validate_like(&private_self, &like_request(1, 1)),
			Err(ValidationError::Denied(DenialReason::TargetUnreadable))
		);
		assert_eq!(
			validate_unlike(&private_self, &unlike_request(1, 1)),
			Err(ValidationError::Denied(DenialReason::TargetUnreadable))
		);
	}

	#[test]
	fn like_and_unlike_invalid_sessions_expire() {
		for mut world in invalid_session_worlds() {
			world.posts = vec![post(1, "bob", Visibility::Everyone, PostStatus::Live)];
			assert_eq!(
				validate_like(&world, &like_request(1, 1)),
				Err(ValidationError::Expired)
			);
			assert_eq!(
				validate_unlike(&world, &unlike_request(1, 1)),
				Err(ValidationError::Expired)
			);
		}
	}

	#[test]
	fn like_and_unlike_expired_dominates_denied() {
		for mut world in invalid_session_worlds() {
			world.posts = vec![post(1, "bob", Visibility::FollowersOnly, PostStatus::Live)];
			world.follow_result = false;

			assert_eq!(
				validate_like(&world, &like_request(1, 1)),
				Err(ValidationError::Expired)
			);
			assert_eq!(
				validate_unlike(&world, &unlike_request(1, 1)),
				Err(ValidationError::Expired)
			);
			assert_eq!(
				validate_like(&world, &like_request(1, 99)),
				Err(ValidationError::Expired)
			);
			assert_eq!(
				validate_unlike(&world, &unlike_request(1, 99)),
				Err(ValidationError::Expired)
			);
		}
	}

	#[test]
	fn follow_and_unfollow_accept_any_followee_and_preserve_it_exactly() {
		let world = test_world(Vec::new());
		let followees = [
			"bob".to_owned(),
			"brand-new".to_owned(),
			"alice".to_owned(),
			"nobody".to_owned(),
			String::new(),
			"  spaced  ".to_owned(),
			"héllo 😀 こんにちは \u{0000}".to_owned(),
			"x".repeat(100_000),
		];

		for followee in followees {
			assert_eq!(
				validate_follow(&world, &follow_request(1, &followee)),
				Ok(AcceptedFollow {
					follower: "alice".to_owned(),
					followee: followee.clone(),
				})
			);
			assert_eq!(
				validate_unfollow(&world, &unfollow_request(1, &followee)),
				Ok(AcceptedUnfollow {
					follower: "alice".to_owned(),
					followee,
				})
			);
		}
	}

	#[test]
	fn follow_and_unfollow_invalid_sessions_expire() {
		for world in invalid_session_worlds() {
			assert_eq!(
				validate_follow(&world, &follow_request(1, "bob")),
				Err(ValidationError::Expired)
			);
			assert_eq!(
				validate_unfollow(&world, &unfollow_request(1, "bob")),
				Err(ValidationError::Expired)
			);
		}
	}

	#[test]
	fn follow_and_unfollow_never_return_denied() {
		let valid = test_world(Vec::new());
		for followee in ["", "alice", "nobody", "  unbounded  ", "héllo 😀"] {
			assert!(validate_follow(&valid, &follow_request(1, followee)).is_ok());
			assert!(validate_unfollow(&valid, &unfollow_request(1, followee)).is_ok());
		}

		for world in invalid_session_worlds() {
			let follow = validate_follow(&world, &follow_request(1, "bob"));
			let unfollow = validate_unfollow(&world, &unfollow_request(1, "bob"));
			assert!(matches!(follow, Err(ValidationError::Expired)));
			assert!(matches!(unfollow, Err(ValidationError::Expired)));
			assert!(!matches!(follow, Err(ValidationError::Denied(_))));
			assert!(!matches!(unfollow, Err(ValidationError::Denied(_))));
		}
	}

	#[test]
	fn interaction_errors_map_to_the_shared_wire_classes() {
		assert_eq!(
			ValidationError::Expired.wire_error(),
			WireError::SessionExpired
		);
		assert_eq!(
			ValidationError::Denied(DenialReason::TargetUnreadable).wire_error(),
			WireError::AccessDenied
		);

		for malformed in [
			MalformedRequest::UnsupportedMethodOrRoute,
			MalformedRequest::WrongLineCount {
				expected: 2,
				actual: 1,
			},
			MalformedRequest::InvalidToken,
			MalformedRequest::InvalidTweetId,
		] {
			let error = ValidationError::Malformed(malformed);
			assert_eq!(error.wire_error(), WireError::Malformed);
			assert_ne!(error.wire_error(), WireError::SessionExpired);
			assert_ne!(error.wire_error(), WireError::AccessDenied);
		}
	}

	// Mirrors ImplProofs.like-decision-matches-spec.
	#[quickcheck]
	fn prop_like_decision_matches_spec(world: TestWorld) -> bool {
		let sid = world.query_sid;
		let tweet_id = world.query_post;
		let request = LikeTweet {
			token: sid,
			tweet_id,
		};
		let valid = expected_valid(&world, sid);
		let readable = expected_can_read(&world, sid, tweet_id);

		match validate_like(&world, &request) {
			Ok(accepted) => {
				readable
					&& valid.is_some_and(|user| {
						accepted.username == user && accepted.tweet_id == tweet_id
					})
			}
			Err(ValidationError::Expired) => valid.is_none(),
			Err(ValidationError::Denied(_)) => valid.is_some() && !readable,
			Err(ValidationError::Malformed(_)) => false,
		}
	}

	// Mirrors ImplProofs.unlike-decision-matches-spec.
	#[quickcheck]
	fn prop_unlike_decision_matches_spec(world: TestWorld) -> bool {
		let sid = world.query_sid;
		let tweet_id = world.query_post;
		let request = UnlikeTweet {
			token: sid,
			tweet_id,
		};
		let valid = expected_valid(&world, sid);
		let readable = expected_can_read(&world, sid, tweet_id);

		match validate_unlike(&world, &request) {
			Ok(accepted) => {
				readable
					&& valid.is_some_and(|user| {
						accepted.username == user && accepted.tweet_id == tweet_id
					})
			}
			Err(ValidationError::Expired) => valid.is_none(),
			Err(ValidationError::Denied(_)) => valid.is_some() && !readable,
			Err(ValidationError::Malformed(_)) => false,
		}
	}

	// Mirrors ImplProofs.follow-decision-matches-spec.
	#[quickcheck]
	fn prop_follow_decision_matches_spec(world: TestWorld) -> bool {
		let sid = world.query_sid;
		let followee = world.followee.clone();
		let request = FollowUser {
			token: sid,
			followee: followee.clone(),
		};
		let valid = expected_valid(&world, sid);

		match validate_follow(&world, &request) {
			Ok(accepted) => {
				valid.is_some_and(|user| accepted.follower == user && accepted.followee == followee)
			}
			Err(ValidationError::Expired) => valid.is_none(),
			Err(ValidationError::Denied(_)) => false,
			Err(ValidationError::Malformed(_)) => false,
		}
	}

	// Mirrors ImplProofs.unfollow-decision-matches-spec.
	#[quickcheck]
	fn prop_unfollow_decision_matches_spec(world: TestWorld) -> bool {
		let sid = world.query_sid;
		let followee = world.followee.clone();
		let request = UnfollowUser {
			token: sid,
			followee: followee.clone(),
		};
		let valid = expected_valid(&world, sid);

		match validate_unfollow(&world, &request) {
			Ok(accepted) => {
				valid.is_some_and(|user| accepted.follower == user && accepted.followee == followee)
			}
			Err(ValidationError::Expired) => valid.is_none(),
			Err(ValidationError::Denied(_)) => false,
			Err(ValidationError::Malformed(_)) => false,
		}
	}

	// Mirrors ImplProofs.interaction-expired-dominates-denied.
	#[quickcheck]
	fn prop_interaction_expired_dominates_denied(world: TestWorld) -> bool {
		let sid = world.query_sid;
		if expected_valid(&world, sid).is_some() {
			return true;
		}
		let tweet_id = world.query_post;
		let followee = world.followee.clone();

		matches!(
			validate_like(
				&world,
				&LikeTweet {
					token: sid,
					tweet_id,
				}
			),
			Err(ValidationError::Expired)
		) && matches!(
			validate_unlike(
				&world,
				&UnlikeTweet {
					token: sid,
					tweet_id,
				}
			),
			Err(ValidationError::Expired)
		) && matches!(
			validate_follow(
				&world,
				&FollowUser {
					token: sid,
					followee: followee.clone(),
				}
			),
			Err(ValidationError::Expired)
		) && matches!(
			validate_unfollow(
				&world,
				&UnfollowUser {
					token: sid,
					followee
				},
			),
			Err(ValidationError::Expired)
		)
	}
}
