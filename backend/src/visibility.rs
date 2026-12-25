use crate::session::{SessionId, SessionLookup, can_have_valid_session};
use crate::tweet_summary::TweetId;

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

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PostView<'a> {
	pub author: &'a str,
	pub visibility: Visibility,
	pub status: PostStatus,
}

pub trait TimelineReadWorld: SessionLookup {
	fn post_at(&self, id: TweetId) -> Option<PostView<'_>>;

	fn follows(&self, follower: &str, followee: &str) -> bool;
}

/// Returns whether `user` may read `pid`, given that `user` has already been
/// validated as the session's active account owner.
///
/// Callers that hold a session ID and have not validated it must use
/// [`can_read_post`] or first call [`can_have_valid_session`]. This helper is
/// for callers that already validated the session, avoiding a second session
/// and account lookup.
pub fn can_read_post_as<W: TimelineReadWorld>(world: &W, user: &str, pid: TweetId) -> bool {
	let Some(view) = world.post_at(pid) else {
		return false;
	};

	match (view.status, view.visibility) {
		(PostStatus::Deleted, _) => false,
		(PostStatus::Live, Visibility::Everyone) => true,
		(PostStatus::Live, Visibility::FollowersOnly) => world.follows(user, view.author),
	}
}

/// Returns whether `sid` may read `pid`.
///
/// This returns `bool`, so callers that must distinguish an expired session
/// from a normal empty timeline must validate the session with
/// [`can_have_valid_session`] before calling this helper or any of the
/// readable/filter helpers below.
pub fn can_read_post<W: TimelineReadWorld>(world: &W, sid: SessionId, pid: TweetId) -> bool {
	let Some(session) = can_have_valid_session(world, sid) else {
		return false;
	};
	can_read_post_as(world, &session.username, pid)
}

/// Returns whether `pid` exists, is live, and is visible to everyone,
/// independent of sessions and follow relationships.
pub fn is_post_public<W: TimelineReadWorld>(world: &W, pid: TweetId) -> bool {
	matches!(
		world.post_at(pid),
		Some(view)
			if view.status == PostStatus::Live
				&& view.visibility == Visibility::Everyone
	)
}

/// Returns `false` when `pid` is missing; otherwise whether `user` follows
/// the post author.
pub fn follows_post_author<W: TimelineReadWorld>(world: &W, user: &str, pid: TweetId) -> bool {
	match world.post_at(pid) {
		Some(view) => world.follows(user, view.author),
		None => false,
	}
}

/// Retains IDs readable by `user`, who must already be a validated active
/// account owner.
///
/// Callers that hold a session ID and have not validated it must use
/// [`filter_readable`] or first call [`can_have_valid_session`]. This helper
/// avoids a session and account lookup per candidate.
pub fn filter_readable_as<W: TimelineReadWorld>(
	world: &W,
	user: &str,
	ids: &[TweetId],
) -> Vec<TweetId> {
	ids.iter()
		.copied()
		.filter(|&id| can_read_post_as(world, user, id))
		.collect()
}

/// Retains readable IDs from the caller-supplied newest-first slice, preserving
/// input order.
///
/// Validates the session once and then evaluates every candidate against the
/// validated account owner.
pub fn filter_readable<W: TimelineReadWorld>(
	world: &W,
	sid: SessionId,
	ids: &[TweetId],
) -> Vec<TweetId> {
	let Some(session) = can_have_valid_session(world, sid) else {
		return Vec::new();
	};
	filter_readable_as(world, &session.username, ids)
}

/// Retains public IDs from the caller-supplied newest-first slice, preserving
/// input order.
pub fn filter_public<W: TimelineReadWorld>(world: &W, ids: &[TweetId]) -> Vec<TweetId> {
	ids.iter()
		.copied()
		.filter(|&id| is_post_public(world, id))
		.collect()
}

/// Retains IDs whose authors are followed by `user`, preserving input order.
pub fn filter_followed_authors<W: TimelineReadWorld>(
	world: &W,
	user: &str,
	ids: &[TweetId],
) -> Vec<TweetId> {
	ids.iter()
		.copied()
		.filter(|&id| follows_post_author(world, user, id))
		.collect()
}

/// Returns the first `limit` IDs as a prefix of `ids`.
pub fn take_first(ids: &[TweetId], limit: usize) -> Vec<TweetId> {
	ids.iter().copied().take(limit).collect()
}

#[cfg(test)]
mod tests {
	use quickcheck::{Arbitrary, Gen, empty_shrinker};
	use quickcheck_macros::quickcheck;

	use super::{
		PostStatus, PostView, TimelineReadWorld, Visibility, can_read_post,
		filter_followed_authors, filter_public, filter_readable, follows_post_author,
		is_post_public, take_first,
	};
	use crate::session::{SessionId, SessionLookup, SessionStatus, can_have_valid_session};
	use crate::tweet_summary::TweetId;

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
		filter_ids: Vec<TweetId>,
		query_user: String,
		follow_user: String,
		follow_author: String,
		follow_result: bool,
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
		match *g
			.choose(&[0u8, 1, 2])
			.expect("session status table is non-empty")
		{
			0 => SessionStatus::Unused,
			1 => SessionStatus::Active(String::arbitrary(g)),
			_ => SessionStatus::Revoked,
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
			let post_count = *g
				.choose(&[0usize, 1, 2, 3, 4, 5])
				.expect("post count table is non-empty");
			let posts: Vec<TestPost> = (0..post_count)
				.map(|index| TestPost {
					id: TweetId::new(index as u64),
					author: String::arbitrary(g),
					visibility: visibility(g),
					status: post_status(g),
				})
				.collect();
			let query_index = *g
				.choose(&(0..=post_count + 1).collect::<Vec<_>>())
				.expect("query index table is non-empty");
			let query_post = TweetId::new(query_index as u64);
			let filter_count = *g
				.choose(&[0usize, 1, 2, 4, 8])
				.expect("filter count table is non-empty");
			let filter_ids: Vec<TweetId> = (0..filter_count)
				.map(|_| {
					let index = *g
						.choose(&(0..=post_count + 1).collect::<Vec<_>>())
						.expect("filter id table is non-empty");
					TweetId::new(index as u64)
				})
				.collect();
			let query_user = if bool::arbitrary(g) {
				account_user.clone()
			} else {
				String::arbitrary(g)
			};
			let follow_user = if bool::arbitrary(g) {
				match &status {
					SessionStatus::Active(user) => user.clone(),
					_ => query_user.clone(),
				}
			} else if bool::arbitrary(g) {
				query_user.clone()
			} else {
				String::arbitrary(g)
			};
			let follow_author = match posts.iter().find(|post| post.id == query_post) {
				Some(post) if bool::arbitrary(g) => post.author.clone(),
				_ => String::arbitrary(g),
			};
			let follow_result = bool::arbitrary(g);

			Self {
				known_sid,
				query_sid,
				status,
				account_user,
				account,
				posts,
				query_post,
				filter_ids,
				query_user,
				follow_user,
				follow_author,
				follow_result,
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
			filter_ids: Vec::new(),
			query_user: "alice".to_owned(),
			follow_user: "alice".to_owned(),
			follow_author: "bob".to_owned(),
			follow_result: true,
		}
	}

	fn expected_can_read(world: &TestWorld, sid: SessionId, pid: TweetId) -> bool {
		let Some(valid) = can_have_valid_session(world, sid) else {
			return false;
		};
		let Some(view) = world.post_at(pid) else {
			return false;
		};

		view.status == PostStatus::Live
			&& (view.visibility == Visibility::Everyone
				|| world.follows(&valid.username, view.author))
	}

	fn expected_public(world: &TestWorld, pid: TweetId) -> bool {
		matches!(
			world.post_at(pid),
			Some(view)
				if view.status == PostStatus::Live
					&& view.visibility == Visibility::Everyone
		)
	}

	fn expected_follows_post_author(world: &TestWorld, user: &str, pid: TweetId) -> bool {
		match world.post_at(pid) {
			Some(view) => world.follows(user, view.author),
			None => false,
		}
	}

	#[test]
	fn missing_post_is_unreadable_and_not_public() {
		let world = test_world(Vec::new());
		let id = TweetId::new(1);

		assert!(!can_read_post(&world, world.query_sid, id));
		assert!(!is_post_public(&world, id));
		assert!(!follows_post_author(&world, "alice", id));
	}

	#[test]
	fn deleted_posts_are_unreadable_and_not_public() {
		let world = test_world(vec![
			post(1, "bob", Visibility::Everyone, PostStatus::Deleted),
			post(2, "bob", Visibility::FollowersOnly, PostStatus::Deleted),
		]);

		assert!(!can_read_post(&world, world.query_sid, TweetId::new(1)));
		assert!(!can_read_post(&world, world.query_sid, TweetId::new(2)));
		assert!(!is_post_public(&world, TweetId::new(1)));
		assert!(!is_post_public(&world, TweetId::new(2)));
	}

	#[test]
	fn public_live_post_is_readable_without_following_author() {
		let mut world = test_world(vec![post(1, "bob", Visibility::Everyone, PostStatus::Live)]);
		world.follow_result = false;

		assert!(can_read_post(&world, world.query_sid, TweetId::new(1)));
		assert!(is_post_public(&world, TweetId::new(1)));
		assert!(!follows_post_author(&world, "alice", TweetId::new(1)));
	}

	#[test]
	fn private_live_post_requires_following_author() {
		let mut world = test_world(vec![post(
			1,
			"bob",
			Visibility::FollowersOnly,
			PostStatus::Live,
		)]);

		assert!(can_read_post(&world, world.query_sid, TweetId::new(1)));
		assert!(!is_post_public(&world, TweetId::new(1)));
		assert!(follows_post_author(&world, "alice", TweetId::new(1)));

		world.follow_result = false;
		assert!(!can_read_post(&world, world.query_sid, TweetId::new(1)));
		assert!(!follows_post_author(&world, "alice", TweetId::new(1)));
	}

	#[test]
	fn private_post_has_no_implicit_self_follow_exception() {
		let world = test_world(vec![post(
			1,
			"alice",
			Visibility::FollowersOnly,
			PostStatus::Live,
		)]);

		assert!(!world.follows("alice", "alice"));
		assert!(!can_read_post(&world, world.query_sid, TweetId::new(1)));
		assert!(!is_post_public(&world, TweetId::new(1)));
	}

	#[test]
	fn invalid_sessions_cannot_read_even_public_posts() {
		let public = post(1, "bob", Visibility::Everyone, PostStatus::Live);
		let mut world = test_world(vec![public]);

		for status in [SessionStatus::Unused, SessionStatus::Revoked] {
			world.status = status;
			assert!(!can_read_post(&world, world.query_sid, TweetId::new(1)));
		}

		world.status = SessionStatus::Active("alice".to_owned());
		world.account = None;
		assert!(!can_read_post(&world, world.query_sid, TweetId::new(1)));

		world.account = Some(7);
		world.query_sid = SessionId::new(2);
		assert!(!can_read_post(&world, world.query_sid, TweetId::new(1)));

		// Public visibility is independent of session state and follows.
		assert!(is_post_public(&world, TweetId::new(1)));
	}

	#[test]
	fn filters_preserve_input_order_and_duplicates() {
		let mut world = test_world(vec![
			post(1, "bob", Visibility::Everyone, PostStatus::Live),
			post(2, "bob", Visibility::FollowersOnly, PostStatus::Live),
			post(3, "carol", Visibility::FollowersOnly, PostStatus::Live),
			post(4, "bob", Visibility::Everyone, PostStatus::Deleted),
			post(5, "dave", Visibility::Everyone, PostStatus::Live),
		]);
		world.follow_result = true;
		world.follow_user = "alice".to_owned();
		world.follow_author = "bob".to_owned();

		let ids = [
			TweetId::new(5),
			TweetId::new(2),
			TweetId::new(3),
			TweetId::new(1),
			TweetId::new(2),
			TweetId::new(99),
			TweetId::new(4),
		];

		assert_eq!(
			filter_readable(&world, world.query_sid, &ids),
			vec![
				TweetId::new(5),
				TweetId::new(2),
				TweetId::new(1),
				TweetId::new(2)
			]
		);
		assert_eq!(
			filter_public(&world, &ids),
			vec![TweetId::new(5), TweetId::new(1)]
		);
		assert_eq!(
			filter_followed_authors(&world, "alice", &ids),
			vec![
				TweetId::new(2),
				TweetId::new(1),
				TweetId::new(2),
				TweetId::new(4)
			]
		);
	}

	#[test]
	fn filters_return_empty_for_empty_input() {
		let world = test_world(vec![post(1, "bob", Visibility::Everyone, PostStatus::Live)]);

		assert!(filter_readable(&world, world.query_sid, &[]).is_empty());
		assert!(filter_public(&world, &[]).is_empty());
		assert!(filter_followed_authors(&world, "alice", &[]).is_empty());
	}

	#[test]
	fn take_first_truncation_boundaries() {
		let ids = [TweetId::new(1), TweetId::new(2), TweetId::new(3)];

		assert!(take_first(&ids, 0).is_empty());
		assert_eq!(take_first(&ids, 1), vec![TweetId::new(1)]);
		assert_eq!(
			take_first(&ids, 3),
			vec![TweetId::new(1), TweetId::new(2), TweetId::new(3)]
		);
		assert_eq!(take_first(&ids, 5), ids.to_vec());
		assert_eq!(take_first(&ids, usize::MAX), ids.to_vec());
		assert!(take_first(&[], 3).is_empty());
	}

	// Mirrors ImplProofs.can-read-post-iff-valid-live-and-readable.
	#[quickcheck]
	fn prop_can_read_post_iff_valid_live_and_public_or_followed(world: TestWorld) -> bool {
		can_read_post(&world, world.query_sid, world.query_post)
			== expected_can_read(&world, world.query_sid, world.query_post)
	}

	// Mirrors ImplProofs.is-post-public-iff-exists-live-public.
	#[quickcheck]
	fn prop_is_post_public_iff_exists_live_public(world: TestWorld) -> bool {
		is_post_public(&world, world.query_post) == expected_public(&world, world.query_post)
	}

	// Mirrors ImplProofs.follows-post-author-missing-and-equals-follows.
	#[quickcheck]
	fn prop_follows_post_author_missing_and_equals_follows(world: TestWorld) -> bool {
		let actual = follows_post_author(&world, &world.query_user, world.query_post);

		match world.post_at(world.query_post) {
			None => !actual,
			Some(view) => actual == world.follows(&world.query_user, view.author),
		}
	}

	// Mirrors ImplProofs.filters-retain-matching.
	#[quickcheck]
	fn prop_filters_retain_matching_ids_in_order(world: TestWorld) -> bool {
		let ids = &world.filter_ids;
		let expected_readable_ids: Vec<TweetId> = ids
			.iter()
			.copied()
			.filter(|id| expected_can_read(&world, world.query_sid, *id))
			.collect();
		let expected_public_ids: Vec<TweetId> = ids
			.iter()
			.copied()
			.filter(|id| expected_public(&world, *id))
			.collect();
		let expected_followed_ids: Vec<TweetId> = ids
			.iter()
			.copied()
			.filter(|id| expected_follows_post_author(&world, &world.query_user, *id))
			.collect();

		filter_readable(&world, world.query_sid, ids) == expected_readable_ids
			&& filter_public(&world, ids) == expected_public_ids
			&& filter_followed_authors(&world, &world.query_user, ids) == expected_followed_ids
	}
}
