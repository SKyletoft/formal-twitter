//! Validation rules and error contract for post, reply, and delete requests.
//!
//! This module is the canonical pure-domain contract for the three write
//! requests. It is derived from `spec/Interface.agda` and `spec/Twitter.agda`
//! and fixes the request shapes, structural rules, semantic precedence, and
//! error outcomes that the HTTP parser and dispatch layers must preserve.
//! Request parsing, Rocket handlers, persistence, and the final consolidated
//! error-body policy are separate layers defined by follow-on tasks.
//!
//! # Spec-derived request mapping
//!
//! | Request | Action (`Interface.agda:34-38`) | Command (`Interface.agda:340-350`) | Wire encoding (`Interface.agda:53-83`) | Result (`Interface.agda:329-338`) |
//! |---|---|---|---|---|
//! | Post | `post-tweet token txt` | `publish sid txt nothing` | `POST /api/post-tweet`, body lines: token, text | `created-post pid` -> `tweet-id` -> 200 `{"tweet_id":"..."}` |
//! | Reply | `post-reply token txt parent` | `publish sid txt (just parent)` | `POST /api/post-reply`, body lines: token, text, parent ID | `created-post pid` -> `tweet-id` -> 200 `{"tweet_id":"..."}` |
//! | Delete | `delete-tweet token id` | `delete sid id` | `POST /api/delete-tweet`, body lines: token, tweet ID | `success` -> `ok` -> 200 empty body |
//!
//! The reply body line order is **token, text, parent ID**; the parent ID is
//! the last line, not the middle line.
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
//!   - `POST /api/post-tweet`
//!   - `POST /api/post-reply`
//!   - `POST /api/delete-tweet`
//! - Extra or missing body lines are malformed. The body line counts are:
//!   - post: 2 lines (`token`, `text`)
//!   - reply: 3 lines (`token`, `text`, `parent`)
//!   - delete: 2 lines (`token`, `tweet_id`)
//! - Token and tweet/parent IDs are ASCII decimal digits fitting the
//!   implementation's `u64` ID type. Non-decimal, signed, whitespace-padded,
//!   empty, or overflowing values are malformed. They are never mapped to
//!   `expired` or `denied`.
//! - Text is a single body line. It may be empty and may contain arbitrary
//!   UTF-8 without length caps or normalization: `new-post` / `new-reply`
//!   impose no predicate on text (`Twitter.agda:207-215`). Line breaks are
//!   framing, so input that splits into extra lines violates the line-count
//!   rule above.
//! - Structural failures are detected before world/session inspection. They
//!   never mutate the world and never map to `expired` or `denied`.
//!
//! # Semantic validation and precedence
//!
//! For an already structurally valid request, all three endpoints share one
//! ordered decision procedure:
//!
//! 1. Validate the session with [`crate::session::can_have_valid_session`] (`ValidSession`,
//!    `Twitter.agda:145-154`). `Unused` (including unknown IDs), `Revoked`,
//!    and `Active` sessions without an account all yield [`ValidationError::Expired`],
//!    matching `failed-access` (`Twitter.agda:462-466`).
//! 2. Apply the endpoint-specific authorization/state check, yielding
//!    [`ValidationError::Denied`] or acceptance.
//!
//! `expired` always dominates `denied`: an invalid session on a reply to an
//! unreadable or missing parent, or on a delete of a missing or foreign post,
//! still returns `Expired`.
//!
//! ## Post
//!
//! A valid session is the only semantic requirement (`successful-post`,
//! `Twitter.agda:385-397`). There is no denial path, no client-supplied author
//! or visibility, and no text validation. The author is the validated session
//! username and visibility is the account default (`new-post`,
//! `Twitter.agda:207-209`).
//!
//! ## Reply
//!
//! After session validation, the parent must satisfy [`crate::visibility::can_read_post`]
//! (`CanReadPost`, `Twitter.agda:166-185`, `Twitter.agda:399-426`). Deny when
//! the parent does not exist, is deleted, or is `followers-only` and the
//! validated user does not follow the author. There is no implicit self-follow
//! exception: replying to one's own followers-only post still requires the
//! follow relation, matching `can_read_post`. An accepted reply gets a fresh
//! ID distinct from the parent, is prepended to `newest-first`, and is
//! prepended to the parent's replies list. Visibility is inherited by
//! `new-reply` (`Twitter.agda:211-215`): a followers-only parent yields a
//! followers-only reply; an everyone parent uses the account default.
//!
//! ## Delete
//!
//! After session validation, deny if the post does not exist or its author
//! differs from the validated session username (`Twitter.agda:428-460`).
//! There is no "already deleted" rejection: `delete-post` has no
//! `status ≡ live` premise, so deleting one's own already-deleted post is
//! accepted/idempotent. Success changes only `status` to `deleted`; text,
//! author, visibility, likes, replies, parent, and `newest-first` remain
//! unchanged. Deleting a reply does not remove it from the parent's replies
//! list or cascade.
//!
//! # Domain errors and wire outcome mapping
//!
//! [`ValidationError`] exposes no denial reason on the wire. Distinct internal
//! [`DenialReason`] values exist only for diagnostics and collapse through
//! [`ValidationError::wire_error`] to the same [`WireError::AccessDenied`].
//!
//! | Validation outcome | Spec `Result` | `Response` (`Interface.agda:203-309`) | HTTP |
//! |---|---|---|---|
//! | `Expired` | `expired` | `outdated-login-token` | 401 `{"error": "session_expired"}` |
//! | `Denied` | `denied` | `permission-error` | 403 `{"error": "access_denied"}` |
//! | Post/reply accepted | `created-post pid` | `tweet-id` | 200 `{"tweet_id":"<pid>"}` |
//! | Delete accepted | `success` | `ok` | 200 empty body |
//! | `Malformed` | not in spec | pending common malformed contract | not 401/403 |

use crate::session::{SessionId, SessionLookup, can_have_valid_session};
use crate::tweet_summary::TweetId;
use crate::visibility::{TimelineReadWorld, can_read_post};

/// A structurally valid post request.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PostTweet {
	pub token: SessionId,
	pub text: String,
}

/// A structurally valid reply request.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PostReply {
	pub token: SessionId,
	pub text: String,
	pub parent: TweetId,
}

/// A structurally valid delete request.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DeleteTweet {
	pub token: SessionId,
	pub tweet_id: TweetId,
}

/// Structural request failure detected before world or session inspection.
///
/// The common malformed-request task owns the exact HTTP status and body.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MalformedRequest {
	UnsupportedMethodOrRoute,
	WrongLineCount { expected: usize, actual: usize },
	InvalidToken,
	InvalidTweetId,
	InvalidLimit,
	InvalidSelection,
	ContradictorySession,
}

/// Internal denial cause. Never serialized; all values collapse to the same
/// `Denied` wire error.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DenialReason {
	ParentUnreadable,
	PostMissing,
	NotAuthor,
	TargetUnreadable,
}

/// Shared validation error for post, reply, and delete requests.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ValidationError {
	Malformed(MalformedRequest),
	Expired,
	Denied(DenialReason),
}

/// Coarse wire-visible error class.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum WireError {
	Malformed,
	SessionExpired,
	AccessDenied,
}

impl ValidationError {
	/// Collapses internal denial causes into the single wire-visible denial
	/// error and maps expiry/malformed requests to their own classes.
	pub fn wire_error(&self) -> WireError {
		match self {
			ValidationError::Malformed(_) => WireError::Malformed,
			ValidationError::Expired => WireError::SessionExpired,
			ValidationError::Denied(_) => WireError::AccessDenied,
		}
	}
}

/// Accepted post outcome handed to the mutation layer.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AcceptedPost {
	pub username: String,
	pub text: String,
}

/// Accepted reply outcome handed to the mutation layer.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AcceptedReply {
	pub username: String,
	pub text: String,
	pub parent: TweetId,
}

/// Accepted delete outcome handed to the mutation layer.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AcceptedDelete {
	pub tweet_id: TweetId,
}

/// Validates a post request after structural decoding.
pub fn validate_post<W: SessionLookup>(
	world: &W,
	request: &PostTweet,
) -> Result<AcceptedPost, ValidationError> {
	let Some(session) = can_have_valid_session(world, request.token) else {
		return Err(ValidationError::Expired);
	};

	Ok(AcceptedPost {
		username: session.username,
		text: request.text.clone(),
	})
}

/// Validates a reply request after structural decoding.
pub fn validate_reply<W: TimelineReadWorld>(
	world: &W,
	request: &PostReply,
) -> Result<AcceptedReply, ValidationError> {
	let Some(session) = can_have_valid_session(world, request.token) else {
		return Err(ValidationError::Expired);
	};

	if !can_read_post(world, request.token, request.parent) {
		return Err(ValidationError::Denied(DenialReason::ParentUnreadable));
	}

	Ok(AcceptedReply {
		username: session.username,
		text: request.text.clone(),
		parent: request.parent,
	})
}

/// Validates a delete request after structural decoding.
pub fn validate_delete<W: TimelineReadWorld>(
	world: &W,
	request: &DeleteTweet,
) -> Result<AcceptedDelete, ValidationError> {
	let Some(session) = can_have_valid_session(world, request.token) else {
		return Err(ValidationError::Expired);
	};

	let Some(post) = world.post_at(request.tweet_id) else {
		return Err(ValidationError::Denied(DenialReason::PostMissing));
	};
	if post.author != session.username {
		return Err(ValidationError::Denied(DenialReason::NotAuthor));
	}

	Ok(AcceptedDelete {
		tweet_id: request.tweet_id,
	})
}

#[cfg(test)]
mod tests {
	use quickcheck::{Arbitrary, Gen, empty_shrinker};
	use quickcheck_macros::quickcheck;

	use super::{
		AcceptedDelete, AcceptedPost, AcceptedReply, DeleteTweet, DenialReason, PostReply,
		PostTweet, ValidationError, WireError, validate_delete, validate_post, validate_reply,
	};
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
		text: String,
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
			let text = String::arbitrary(g);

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
				text,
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
			text: "hello".to_owned(),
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

	fn post_request(token: u64, text: &str) -> PostTweet {
		PostTweet {
			token: SessionId::new(token),
			text: text.to_owned(),
		}
	}

	fn reply_request(token: u64, text: &str, parent: u64) -> PostReply {
		PostReply {
			token: SessionId::new(token),
			text: text.to_owned(),
			parent: TweetId::new(parent),
		}
	}

	fn delete_request(token: u64, tweet_id: u64) -> DeleteTweet {
		DeleteTweet {
			token: SessionId::new(token),
			tweet_id: TweetId::new(tweet_id),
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
	fn post_accepts_valid_session_and_preserves_text() {
		let world = test_world(Vec::new());

		assert_eq!(
			validate_post(&world, &post_request(1, "hello")),
			Ok(AcceptedPost {
				username: "alice".to_owned(),
				text: "hello".to_owned(),
			})
		);
	}

	#[test]
	fn post_invalid_sessions_expire() {
		for world in invalid_session_worlds() {
			assert_eq!(
				validate_post(&world, &post_request(1, "hello")),
				Err(ValidationError::Expired)
			);
		}
	}

	#[test]
	fn post_accepts_empty_unicode_and_large_text() {
		let world = test_world(Vec::new());
		let texts = [
			String::new(),
			"héllo 😀 こんにちは \u{0000}".to_owned(),
			"x".repeat(100_000),
		];

		for text in texts {
			assert_eq!(
				validate_post(&world, &post_request(1, &text)),
				Ok(AcceptedPost {
					username: "alice".to_owned(),
					text,
				})
			);
		}
	}

	#[test]
	fn reply_accepts_readable_public_and_private_parents() {
		let public_world = test_world(vec![post(1, "bob", Visibility::Everyone, PostStatus::Live)]);
		assert_eq!(
			validate_reply(&public_world, &reply_request(1, "reply", 1)),
			Ok(AcceptedReply {
				username: "alice".to_owned(),
				text: "reply".to_owned(),
				parent: TweetId::new(1),
			})
		);

		let private_world = test_world(vec![post(
			1,
			"bob",
			Visibility::FollowersOnly,
			PostStatus::Live,
		)]);
		assert_eq!(
			validate_reply(&private_world, &reply_request(1, "reply", 1)),
			Ok(AcceptedReply {
				username: "alice".to_owned(),
				text: "reply".to_owned(),
				parent: TweetId::new(1),
			})
		);
	}

	#[test]
	fn reply_accepts_empty_unicode_and_large_text() {
		let world = test_world(vec![post(1, "bob", Visibility::Everyone, PostStatus::Live)]);
		let texts = [
			String::new(),
			"rêply 😀 こんにちは \u{0000}".to_owned(),
			"y".repeat(100_000),
		];

		for text in texts {
			assert_eq!(
				validate_reply(&world, &reply_request(1, &text, 1)),
				Ok(AcceptedReply {
					username: "alice".to_owned(),
					text,
					parent: TweetId::new(1),
				})
			);
		}
	}

	#[test]
	fn reply_denies_unreadable_parents() {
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
				validate_reply(&world, &reply_request(1, "reply", 1)),
				Err(ValidationError::Denied(DenialReason::ParentUnreadable))
			);
		}
	}

	#[test]
	fn reply_self_follow_has_no_implicit_exception() {
		let private_self = test_world(vec![post(
			1,
			"alice",
			Visibility::FollowersOnly,
			PostStatus::Live,
		)]);
		assert_eq!(
			validate_reply(&private_self, &reply_request(1, "reply", 1)),
			Err(ValidationError::Denied(DenialReason::ParentUnreadable))
		);

		let public_self = test_world(vec![post(
			1,
			"alice",
			Visibility::Everyone,
			PostStatus::Live,
		)]);
		assert_eq!(
			validate_reply(&public_self, &reply_request(1, "reply", 1)),
			Ok(AcceptedReply {
				username: "alice".to_owned(),
				text: "reply".to_owned(),
				parent: TweetId::new(1),
			})
		);
	}

	#[test]
	fn reply_invalid_sessions_expire() {
		for mut world in invalid_session_worlds() {
			world.posts = vec![post(1, "bob", Visibility::Everyone, PostStatus::Live)];
			assert_eq!(
				validate_reply(&world, &reply_request(1, "reply", 1)),
				Err(ValidationError::Expired)
			);
		}
	}

	#[test]
	fn reply_expired_dominates_denied_parent() {
		for mut world in invalid_session_worlds() {
			world.posts = vec![post(1, "bob", Visibility::FollowersOnly, PostStatus::Live)];
			world.follow_result = false;
			assert_eq!(
				validate_reply(&world, &reply_request(1, "reply", 1)),
				Err(ValidationError::Expired)
			);
			assert_eq!(
				validate_reply(&world, &reply_request(1, "reply", 99)),
				Err(ValidationError::Expired)
			);
		}
	}

	#[test]
	fn delete_accepts_own_live_and_already_deleted_posts() {
		for status in [PostStatus::Live, PostStatus::Deleted] {
			let world = test_world(vec![post(1, "alice", Visibility::Everyone, status)]);
			assert_eq!(
				validate_delete(&world, &delete_request(1, 1)),
				Ok(AcceptedDelete {
					tweet_id: TweetId::new(1),
				})
			);
		}
	}

	#[test]
	fn delete_denies_missing_and_foreign_posts() {
		let missing = test_world(Vec::new());
		assert_eq!(
			validate_delete(&missing, &delete_request(1, 1)),
			Err(ValidationError::Denied(DenialReason::PostMissing))
		);

		let foreign = test_world(vec![post(1, "bob", Visibility::Everyone, PostStatus::Live)]);
		assert_eq!(
			validate_delete(&foreign, &delete_request(1, 1)),
			Err(ValidationError::Denied(DenialReason::NotAuthor))
		);

		let foreign_deleted = test_world(vec![post(
			1,
			"bob",
			Visibility::Everyone,
			PostStatus::Deleted,
		)]);
		assert_eq!(
			validate_delete(&foreign_deleted, &delete_request(1, 1)),
			Err(ValidationError::Denied(DenialReason::NotAuthor))
		);
	}

	#[test]
	fn delete_invalid_sessions_expire() {
		for mut world in invalid_session_worlds() {
			world.posts = vec![post(1, "alice", Visibility::Everyone, PostStatus::Live)];
			assert_eq!(
				validate_delete(&world, &delete_request(1, 1)),
				Err(ValidationError::Expired)
			);
			assert_eq!(
				validate_delete(&world, &delete_request(1, 99)),
				Err(ValidationError::Expired)
			);
		}
	}

	#[test]
	fn delete_expired_dominates_denied_missing_or_foreign() {
		for mut world in invalid_session_worlds() {
			world.posts.clear();
			assert_eq!(
				validate_delete(&world, &delete_request(1, 1)),
				Err(ValidationError::Expired)
			);

			world.posts = vec![post(1, "bob", Visibility::Everyone, PostStatus::Live)];
			assert_eq!(
				validate_delete(&world, &delete_request(1, 1)),
				Err(ValidationError::Expired)
			);
		}
	}

	#[test]
	fn denial_reasons_are_indistinguishable_on_the_wire() {
		let denied = [
			ValidationError::Denied(DenialReason::ParentUnreadable),
			ValidationError::Denied(DenialReason::PostMissing),
			ValidationError::Denied(DenialReason::NotAuthor),
			ValidationError::Denied(DenialReason::TargetUnreadable),
		];

		for error in &denied {
			assert_eq!(error.wire_error(), WireError::AccessDenied);
		}
	}

	// Mirrors ImplProofs.post-decision-matches-spec.
	#[quickcheck]
	fn prop_post_decision_matches_spec(world: TestWorld) -> bool {
		let sid = world.query_sid;
		let text = world.text.clone();
		let request = PostTweet {
			token: sid,
			text: text.clone(),
		};

		match validate_post(&world, &request) {
			Ok(accepted) => expected_valid(&world, sid)
				.is_some_and(|user| accepted.username == user && accepted.text == text),
			Err(ValidationError::Expired) => expected_valid(&world, sid).is_none(),
			Err(_) => false,
		}
	}

	// Mirrors ImplProofs.reply-decision-matches-spec.
	#[quickcheck]
	fn prop_reply_decision_matches_spec(world: TestWorld) -> bool {
		let sid = world.query_sid;
		let parent = world.query_post;
		let text = world.text.clone();
		let request = PostReply {
			token: sid,
			text: text.clone(),
			parent,
		};
		let valid = expected_valid(&world, sid);
		let readable = expected_can_read(&world, sid, parent);

		match validate_reply(&world, &request) {
			Ok(accepted) => {
				readable
					&& valid.is_some_and(|user| {
						accepted.username == user
							&& accepted.text == text
							&& accepted.parent == parent
					})
			}
			Err(ValidationError::Expired) => valid.is_none(),
			Err(ValidationError::Denied(_)) => valid.is_some() && !readable,
			Err(ValidationError::Malformed(_)) => false,
		}
	}

	// Mirrors ImplProofs.delete-decision-matches-spec.
	#[quickcheck]
	fn prop_delete_decision_matches_spec(world: TestWorld) -> bool {
		let sid = world.query_sid;
		let tweet_id = world.query_post;
		let request = DeleteTweet {
			token: sid,
			tweet_id,
		};
		let valid = expected_valid(&world, sid);

		match validate_delete(&world, &request) {
			Ok(accepted) => {
				accepted.tweet_id == tweet_id
					&& valid.is_some_and(|user| {
						world
							.post_at(tweet_id)
							.is_some_and(|view| view.author == user)
					})
			}
			Err(ValidationError::Expired) => valid.is_none(),
			Err(ValidationError::Denied(_)) => {
				valid.is_some_and(|user| match world.post_at(tweet_id) {
					None => true,
					Some(view) => view.author != user,
				})
			}
			Err(ValidationError::Malformed(_)) => false,
		}
	}

	// Mirrors ImplProofs.expired-dominates-denied.
	#[quickcheck]
	fn prop_expired_dominates_denied(world: TestWorld) -> bool {
		let sid = world.query_sid;
		if expected_valid(&world, sid).is_some() {
			return true;
		}
		let text = world.text.clone();
		let parent = world.query_post;

		matches!(
			validate_post(
				&world,
				&PostTweet {
					token: sid,
					text: text.clone(),
				}
			),
			Err(ValidationError::Expired)
		) && matches!(
			validate_reply(
				&world,
				&PostReply {
					token: sid,
					text,
					parent,
				}
			),
			Err(ValidationError::Expired)
		) && matches!(
			validate_delete(
				&world,
				&DeleteTweet {
					token: sid,
					tweet_id: parent
				}
			),
			Err(ValidationError::Expired)
		)
	}
}
