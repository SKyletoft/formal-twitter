use std::collections::HashSet;

use crate::session::{SessionId, SessionLookup, SessionStatus, can_have_valid_session};
use crate::tweet_summary::TweetId;
use crate::visibility::{
	PostStatus, PostView, TimelineReadWorld, Visibility, filter_followed_authors, filter_public,
	filter_readable, take_first,
};

/// Authorization-relevant post fields loaded in a batch.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PostRecord {
	pub id: TweetId,
	pub author: String,
	pub visibility: Visibility,
	pub status: PostStatus,
}

/// Request-local decision snapshot for timeline selection.
///
/// It contains only authorization data: newest-first candidate IDs, the
/// requested session status with an active-owner account-existence marker,
/// post fields for candidate IDs, and follow edges for the viewer.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TimelineSnapshot {
	pub session_id: Option<SessionId>,
	pub session_status: SessionStatus,
	pub account_exists: bool,
	pub newest_first: Vec<TweetId>,
	pub posts: Vec<PostRecord>,
	pub follows: Vec<(String, String)>,
}

/// Loader boundary for one consistent request snapshot.
///
/// Implementations must read from one consistent snapshot/transaction and
/// batch their work; they must not be passed to the per-ID helper predicates.
pub trait TimelineSource {
	/// Loads the session status for `sid` once.
	fn load_session_status(&self, sid: SessionId) -> SessionStatus;

	/// Loads whether an account exists for `username` once.
	fn load_account_exists(&self, username: &str) -> bool;

	/// Loads candidate IDs in newest-first order once.
	fn load_newest_first(&self) -> Vec<TweetId>;

	/// Loads authorization fields for all requested IDs in one batch.
	fn load_post_records(&self, ids: &[TweetId]) -> Vec<PostRecord>;

	/// Loads which of `authors` are followed by `follower` in one batch.
	fn load_followed_authors(&self, follower: &str, authors: &[String]) -> Vec<String>;
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TimelineError {
	Expired,
}

pub type TimelineResult<T> = Result<T, TimelineError>;

impl SessionLookup for TimelineSnapshot {
	type Account = ();

	fn session_status(&self, sid: SessionId) -> SessionStatus {
		if self.session_id == Some(sid) {
			self.session_status.clone()
		} else {
			SessionStatus::Unused
		}
	}

	fn account_at(&self, username: &str) -> Option<Self::Account> {
		if self.account_exists
			&& matches!(&self.session_status, SessionStatus::Active(user) if user == username)
		{
			Some(())
		} else {
			None
		}
	}
}

impl TimelineReadWorld for TimelineSnapshot {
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
		self.follows
			.iter()
			.any(|(from, to)| from == follower && to == followee)
	}
}

fn unique_ids(ids: &[TweetId]) -> Vec<TweetId> {
	let mut seen = HashSet::new();
	let mut unique = Vec::with_capacity(ids.len());
	for &id in ids {
		if seen.insert(id.value()) {
			unique.push(id);
		}
	}
	unique
}

fn unique_authors(posts: &[PostRecord]) -> Vec<String> {
	let mut seen = HashSet::new();
	let mut authors = Vec::new();
	for post in posts {
		if seen.insert(post.author.as_str()) {
			authors.push(post.author.clone());
		}
	}
	authors
}

/// Loads a public timeline snapshot without touching session or follow data.
pub fn load_public_snapshot<S: TimelineSource>(source: &S) -> TimelineSnapshot {
	let newest_first = source.load_newest_first();
	let candidate_ids = unique_ids(&newest_first);
	let posts = source.load_post_records(&candidate_ids);

	TimelineSnapshot {
		session_id: None,
		session_status: SessionStatus::Unused,
		account_exists: false,
		newest_first,
		posts,
		follows: Vec::new(),
	}
}

/// Loads and validates an authenticated snapshot, rejecting immediately when
/// the session is invalid.
pub fn load_authenticated_snapshot<S: TimelineSource>(
	source: &S,
	sid: SessionId,
) -> TimelineResult<TimelineSnapshot> {
	let status = source.load_session_status(sid);
	let account_exists = match &status {
		SessionStatus::Active(username) => source.load_account_exists(username),
		SessionStatus::Unused | SessionStatus::Revoked => false,
	};

	let probe = TimelineSnapshot {
		session_id: Some(sid),
		session_status: status.clone(),
		account_exists,
		newest_first: Vec::new(),
		posts: Vec::new(),
		follows: Vec::new(),
	};
	let valid = can_have_valid_session(&probe, sid).ok_or(TimelineError::Expired)?;

	let newest_first = source.load_newest_first();
	let candidate_ids = unique_ids(&newest_first);
	let posts = source.load_post_records(&candidate_ids);
	let authors = unique_authors(&posts);
	let follows = if authors.is_empty() {
		Vec::new()
	} else {
		source
			.load_followed_authors(&valid.username, &authors)
			.into_iter()
			.map(|author| (valid.username.clone(), author))
			.collect()
	};

	Ok(TimelineSnapshot {
		session_id: Some(sid),
		session_status: status,
		account_exists,
		newest_first,
		posts,
		follows,
	})
}

/// Selects public IDs from `snapshot` as `filter_public` followed by
/// `take_first`.
pub fn select_public(snapshot: &TimelineSnapshot, limit: usize) -> TimelineResult<Vec<TweetId>> {
	let public = filter_public(snapshot, &snapshot.newest_first);
	Ok(take_first(&public, limit))
}

/// Validates `sid`, then selects readable IDs from `snapshot` as
/// `filter_readable` followed by `take_first`.
pub fn select_authenticated_global(
	snapshot: &TimelineSnapshot,
	sid: SessionId,
	limit: usize,
) -> TimelineResult<Vec<TweetId>> {
	if can_have_valid_session(snapshot, sid).is_none() {
		return Err(TimelineError::Expired);
	}
	let readable = filter_readable(snapshot, sid, &snapshot.newest_first);
	Ok(take_first(&readable, limit))
}

/// Validates `sid`, then selects personal IDs as `filter_readable` followed by
/// `filter_followed_authors` for the validated username, then `take_first`.
pub fn select_personal(
	snapshot: &TimelineSnapshot,
	sid: SessionId,
	limit: usize,
) -> TimelineResult<Vec<TweetId>> {
	let Some(valid) = can_have_valid_session(snapshot, sid) else {
		return Err(TimelineError::Expired);
	};
	let readable = filter_readable(snapshot, sid, &snapshot.newest_first);
	let followed = filter_followed_authors(snapshot, &valid.username, &readable);
	Ok(take_first(&followed, limit))
}

/// Maps `None` to public selection and `Some(sid)` to authenticated selection.
pub fn select_global(
	snapshot: &TimelineSnapshot,
	sid: Option<SessionId>,
	limit: usize,
) -> TimelineResult<Vec<TweetId>> {
	match sid {
		None => select_public(snapshot, limit),
		Some(sid) => select_authenticated_global(snapshot, sid, limit),
	}
}

/// Reads and selects a public timeline.
pub fn read_public_timeline<S: TimelineSource>(
	source: &S,
	limit: usize,
) -> TimelineResult<Vec<TweetId>> {
	let snapshot = load_public_snapshot(source);
	select_public(&snapshot, limit)
}

/// Reads and selects an authenticated global timeline.
pub fn read_authenticated_global_timeline<S: TimelineSource>(
	source: &S,
	sid: SessionId,
	limit: usize,
) -> TimelineResult<Vec<TweetId>> {
	let snapshot = load_authenticated_snapshot(source, sid)?;
	select_authenticated_global(&snapshot, sid, limit)
}

/// Reads and selects a personal timeline.
pub fn read_personal_timeline<S: TimelineSource>(
	source: &S,
	sid: SessionId,
	limit: usize,
) -> TimelineResult<Vec<TweetId>> {
	let snapshot = load_authenticated_snapshot(source, sid)?;
	select_personal(&snapshot, sid, limit)
}

/// Reads and selects a global timeline with an optional session.
pub fn read_global_timeline<S: TimelineSource>(
	source: &S,
	sid: Option<SessionId>,
	limit: usize,
) -> TimelineResult<Vec<TweetId>> {
	match sid {
		None => read_public_timeline(source, limit),
		Some(sid) => read_authenticated_global_timeline(source, sid, limit),
	}
}

#[cfg(test)]
mod tests {
	use std::cell::{Cell, RefCell};

	use quickcheck::{Arbitrary, Gen, empty_shrinker};
	use quickcheck_macros::quickcheck;

	use super::{
		PostRecord, TimelineError, TimelineResult, TimelineSnapshot, TimelineSource,
		read_authenticated_global_timeline, read_global_timeline, read_personal_timeline,
		read_public_timeline, select_authenticated_global, select_global, select_personal,
		select_public,
	};
	use crate::session::{SessionId, SessionStatus};
	use crate::tweet_summary::TweetId;
	use crate::visibility::{PostStatus, Visibility};

	fn record(id: u64, author: &str, visibility: Visibility, status: PostStatus) -> PostRecord {
		PostRecord {
			id: TweetId::new(id),
			author: author.to_owned(),
			visibility,
			status,
		}
	}

	fn visibility_arbitrary(g: &mut Gen) -> Visibility {
		if bool::arbitrary(g) {
			Visibility::Everyone
		} else {
			Visibility::FollowersOnly
		}
	}

	fn status_arbitrary(g: &mut Gen) -> PostStatus {
		if bool::arbitrary(g) {
			PostStatus::Live
		} else {
			PostStatus::Deleted
		}
	}

	#[derive(Debug)]
	struct RecordingSource {
		known_sid: SessionId,
		status: SessionStatus,
		account_exists: bool,
		newest_first: Vec<TweetId>,
		posts: Vec<PostRecord>,
		followed: Vec<String>,
		session_calls: Cell<usize>,
		account_calls: Cell<usize>,
		newest_first_calls: Cell<usize>,
		post_calls: RefCell<Vec<Vec<TweetId>>>,
		follow_calls: RefCell<Vec<(String, Vec<String>)>>,
	}

	impl RecordingSource {
		fn new(status: SessionStatus, account_exists: bool) -> Self {
			Self {
				known_sid: SessionId::new(1),
				status,
				account_exists,
				newest_first: Vec::new(),
				posts: Vec::new(),
				followed: Vec::new(),
				session_calls: Cell::new(0),
				account_calls: Cell::new(0),
				newest_first_calls: Cell::new(0),
				post_calls: RefCell::new(Vec::new()),
				follow_calls: RefCell::new(Vec::new()),
			}
		}

		fn with_posts(mut self, posts: Vec<PostRecord>) -> Self {
			self.posts = posts;
			self
		}

		fn with_newest_first(mut self, ids: Vec<TweetId>) -> Self {
			self.newest_first = ids;
			self
		}

		fn with_followed(mut self, authors: &[&str]) -> Self {
			self.followed = authors.iter().map(|author| (*author).to_owned()).collect();
			self
		}
	}

	impl TimelineSource for RecordingSource {
		fn load_session_status(&self, sid: SessionId) -> SessionStatus {
			self.session_calls.set(self.session_calls.get() + 1);
			if sid == self.known_sid {
				self.status.clone()
			} else {
				SessionStatus::Unused
			}
		}

		fn load_account_exists(&self, _username: &str) -> bool {
			self.account_calls.set(self.account_calls.get() + 1);
			self.account_exists
		}

		fn load_newest_first(&self) -> Vec<TweetId> {
			self.newest_first_calls
				.set(self.newest_first_calls.get() + 1);
			self.newest_first.clone()
		}

		fn load_post_records(&self, ids: &[TweetId]) -> Vec<PostRecord> {
			self.post_calls.borrow_mut().push(ids.to_vec());
			self.posts
				.iter()
				.filter(|post| ids.contains(&post.id))
				.cloned()
				.collect()
		}

		fn load_followed_authors(&self, follower: &str, authors: &[String]) -> Vec<String> {
			self.follow_calls
				.borrow_mut()
				.push((follower.to_owned(), authors.to_vec()));
			authors
				.iter()
				.filter(|author| self.followed.contains(author))
				.cloned()
				.collect()
		}
	}

	#[test]
	fn invalid_and_revoked_sessions_return_expired_without_post_or_follow_reads() {
		for status in [SessionStatus::Unused, SessionStatus::Revoked] {
			let source = RecordingSource::new(status, false)
				.with_newest_first(vec![TweetId::new(1)])
				.with_posts(vec![record(
					1,
					"bob",
					Visibility::Everyone,
					PostStatus::Live,
				)]);

			assert_eq!(
				read_authenticated_global_timeline(&source, SessionId::new(1), 10),
				Err(TimelineError::Expired)
			);
			assert_eq!(source.session_calls.get(), 1);
			assert_eq!(source.account_calls.get(), 0);
			assert_eq!(source.newest_first_calls.get(), 0);
			assert!(source.post_calls.borrow().is_empty());
			assert!(source.follow_calls.borrow().is_empty());
		}
	}

	#[test]
	fn active_session_without_account_returns_expired_before_reads() {
		let source = RecordingSource::new(SessionStatus::Active("alice".to_owned()), false)
			.with_newest_first(vec![TweetId::new(1)])
			.with_posts(vec![record(
				1,
				"alice",
				Visibility::Everyone,
				PostStatus::Live,
			)]);

		assert_eq!(
			read_personal_timeline(&source, SessionId::new(1), 10),
			Err(TimelineError::Expired)
		);
		assert_eq!(source.session_calls.get(), 1);
		assert_eq!(source.account_calls.get(), 1);
		assert_eq!(source.newest_first_calls.get(), 0);
		assert!(source.post_calls.borrow().is_empty());
		assert!(source.follow_calls.borrow().is_empty());
	}

	#[test]
	fn unknown_session_id_returns_expired_before_reads() {
		let source = RecordingSource::new(SessionStatus::Active("alice".to_owned()), true)
			.with_newest_first(vec![TweetId::new(1)]);

		assert_eq!(
			read_authenticated_global_timeline(&source, SessionId::new(99), 10),
			Err(TimelineError::Expired)
		);
		assert_eq!(source.session_calls.get(), 1);
		assert_eq!(source.account_calls.get(), 0);
		assert_eq!(source.newest_first_calls.get(), 0);
		assert!(source.post_calls.borrow().is_empty());
		assert!(source.follow_calls.borrow().is_empty());
	}

	#[test]
	fn valid_empty_timelines_return_empty_for_all_limits() {
		let source = RecordingSource::new(SessionStatus::Active("alice".to_owned()), true);

		for limit in [0usize, 10] {
			assert_eq!(read_public_timeline(&source, limit), Ok(Vec::new()));
			assert_eq!(
				read_authenticated_global_timeline(&source, SessionId::new(1), limit),
				Ok(Vec::new())
			);
			assert_eq!(
				read_personal_timeline(&source, SessionId::new(1), limit),
				Ok(Vec::new())
			);
			assert_eq!(
				read_global_timeline(&source, Some(SessionId::new(1)), limit),
				Ok(Vec::new())
			);
			assert_eq!(read_global_timeline(&source, None, limit), Ok(Vec::new()));
		}
	}

	#[test]
	fn zero_limit_returns_empty_but_still_validates() {
		let source = RecordingSource::new(SessionStatus::Revoked, false)
			.with_newest_first(vec![TweetId::new(1)])
			.with_posts(vec![record(
				1,
				"alice",
				Visibility::Everyone,
				PostStatus::Live,
			)]);

		assert_eq!(read_public_timeline(&source, 0), Ok(Vec::new()));
		assert_eq!(
			read_authenticated_global_timeline(&source, SessionId::new(1), 0),
			Err(TimelineError::Expired)
		);
		assert_eq!(
			read_personal_timeline(&source, SessionId::new(1), 0),
			Err(TimelineError::Expired)
		);
	}

	#[test]
	fn public_reads_ignore_invalid_sessions_and_never_query_follows() {
		let source = RecordingSource::new(SessionStatus::Revoked, false)
			.with_newest_first(vec![TweetId::new(2), TweetId::new(1)])
			.with_posts(vec![
				record(1, "bob", Visibility::Everyone, PostStatus::Live),
				record(2, "carol", Visibility::FollowersOnly, PostStatus::Live),
				record(3, "dave", Visibility::Everyone, PostStatus::Live),
			]);

		assert_eq!(read_public_timeline(&source, 10), Ok(vec![TweetId::new(1)]));
		assert_eq!(
			read_global_timeline(&source, None, 10),
			Ok(vec![TweetId::new(1)])
		);
		assert_eq!(source.session_calls.get(), 0);
		assert_eq!(source.account_calls.get(), 0);
		assert!(source.follow_calls.borrow().is_empty());
		assert_eq!(source.newest_first_calls.get(), 2);
		assert_eq!(source.post_calls.borrow().len(), 2);
	}

	#[test]
	fn authenticated_global_reads_include_public_and_readable_followed_private_posts() {
		let source = RecordingSource::new(SessionStatus::Active("alice".to_owned()), true)
			.with_newest_first(vec![
				TweetId::new(1),
				TweetId::new(2),
				TweetId::new(3),
				TweetId::new(4),
			])
			.with_posts(vec![
				record(1, "bob", Visibility::Everyone, PostStatus::Live),
				record(2, "bob", Visibility::FollowersOnly, PostStatus::Live),
				record(3, "carol", Visibility::FollowersOnly, PostStatus::Live),
				record(4, "alice", Visibility::FollowersOnly, PostStatus::Live),
			])
			.with_followed(&["bob"]);

		assert_eq!(
			read_authenticated_global_timeline(&source, SessionId::new(1), 10),
			Ok(vec![TweetId::new(1), TweetId::new(2)])
		);
	}

	#[test]
	fn personal_reads_only_include_followed_authors_and_exclude_unfollowed_private_posts() {
		let source = RecordingSource::new(SessionStatus::Active("alice".to_owned()), true)
			.with_newest_first(vec![
				TweetId::new(1),
				TweetId::new(2),
				TweetId::new(3),
				TweetId::new(4),
			])
			.with_posts(vec![
				record(1, "bob", Visibility::Everyone, PostStatus::Live),
				record(2, "bob", Visibility::FollowersOnly, PostStatus::Live),
				record(3, "carol", Visibility::Everyone, PostStatus::Live),
				record(4, "carol", Visibility::FollowersOnly, PostStatus::Live),
			])
			.with_followed(&["bob"]);

		assert_eq!(
			read_personal_timeline(&source, SessionId::new(1), 10),
			Ok(vec![TweetId::new(1), TweetId::new(2)])
		);
	}

	#[test]
	fn personal_timeline_does_not_imply_self_follow() {
		let source = RecordingSource::new(SessionStatus::Active("alice".to_owned()), true)
			.with_newest_first(vec![TweetId::new(1), TweetId::new(2)])
			.with_posts(vec![
				record(1, "alice", Visibility::Everyone, PostStatus::Live),
				record(2, "alice", Visibility::FollowersOnly, PostStatus::Live),
			]);

		assert_eq!(
			read_personal_timeline(&source, SessionId::new(1), 10),
			Ok(Vec::new())
		);
	}

	#[test]
	fn deleted_and_missing_posts_are_omitted() {
		let source = RecordingSource::new(SessionStatus::Active("alice".to_owned()), true)
			.with_newest_first(vec![
				TweetId::new(1),
				TweetId::new(2),
				TweetId::new(99),
				TweetId::new(3),
				TweetId::new(4),
			])
			.with_posts(vec![
				record(1, "bob", Visibility::Everyone, PostStatus::Deleted),
				record(2, "bob", Visibility::FollowersOnly, PostStatus::Deleted),
				record(3, "bob", Visibility::Everyone, PostStatus::Live),
				record(4, "bob", Visibility::FollowersOnly, PostStatus::Live),
			])
			.with_followed(&["bob"]);

		assert_eq!(read_public_timeline(&source, 10), Ok(vec![TweetId::new(3)]));
		assert_eq!(
			read_authenticated_global_timeline(&source, SessionId::new(1), 10),
			Ok(vec![TweetId::new(3), TweetId::new(4)])
		);
		assert_eq!(
			read_personal_timeline(&source, SessionId::new(1), 10),
			Ok(vec![TweetId::new(3), TweetId::new(4)])
		);
	}

	#[test]
	fn order_is_preserved_and_limit_is_applied_after_filtering() {
		let source = RecordingSource::new(SessionStatus::Active("alice".to_owned()), true)
			.with_newest_first(vec![
				TweetId::new(99),
				TweetId::new(1),
				TweetId::new(2),
				TweetId::new(3),
				TweetId::new(4),
			])
			.with_posts(vec![
				record(1, "bob", Visibility::Everyone, PostStatus::Live),
				record(2, "carol", Visibility::FollowersOnly, PostStatus::Live),
				record(3, "bob", Visibility::Everyone, PostStatus::Live),
				record(4, "bob", Visibility::Everyone, PostStatus::Live),
			])
			.with_followed(&["bob"]);

		assert_eq!(
			read_public_timeline(&source, 2),
			Ok(vec![TweetId::new(1), TweetId::new(3)])
		);
		assert_eq!(
			read_authenticated_global_timeline(&source, SessionId::new(1), 2),
			Ok(vec![TweetId::new(1), TweetId::new(3)])
		);
		assert_eq!(
			read_personal_timeline(&source, SessionId::new(1), 2),
			Ok(vec![TweetId::new(1), TweetId::new(3)])
		);
	}

	#[test]
	fn loader_batches_queries_without_per_id_reads() {
		let source = RecordingSource::new(SessionStatus::Active("alice".to_owned()), true)
			.with_newest_first(vec![
				TweetId::new(1),
				TweetId::new(2),
				TweetId::new(3),
				TweetId::new(1),
			])
			.with_posts(vec![
				record(1, "bob", Visibility::Everyone, PostStatus::Live),
				record(2, "bob", Visibility::FollowersOnly, PostStatus::Live),
				record(3, "carol", Visibility::FollowersOnly, PostStatus::Live),
			])
			.with_followed(&["bob"]);

		assert_eq!(
			read_authenticated_global_timeline(&source, SessionId::new(1), 10),
			Ok(vec![TweetId::new(1), TweetId::new(2), TweetId::new(1)])
		);
		assert_eq!(source.session_calls.get(), 1);
		assert_eq!(source.account_calls.get(), 1);
		assert_eq!(source.newest_first_calls.get(), 1);
		let post_calls = source.post_calls.borrow();
		assert_eq!(post_calls.len(), 1);
		assert!(post_calls[0].contains(&TweetId::new(1)));
		assert!(post_calls[0].contains(&TweetId::new(2)));
		assert!(post_calls[0].contains(&TweetId::new(3)));
		let follow_calls = source.follow_calls.borrow();
		assert_eq!(follow_calls.len(), 1);
		assert_eq!(follow_calls[0].0, "alice");
		assert!(follow_calls[0].1.contains(&"bob".to_owned()));
		assert!(follow_calls[0].1.contains(&"carol".to_owned()));
	}

	#[test]
	fn public_loader_skips_session_and_follow_queries() {
		let source = RecordingSource::new(SessionStatus::Revoked, false)
			.with_newest_first(vec![TweetId::new(1), TweetId::new(2)])
			.with_posts(vec![
				record(1, "bob", Visibility::Everyone, PostStatus::Live),
				record(2, "carol", Visibility::Everyone, PostStatus::Live),
			]);

		assert_eq!(
			read_public_timeline(&source, 10),
			Ok(vec![TweetId::new(1), TweetId::new(2)])
		);
		assert_eq!(source.session_calls.get(), 0);
		assert_eq!(source.account_calls.get(), 0);
		assert_eq!(source.newest_first_calls.get(), 1);
		assert_eq!(source.post_calls.borrow().len(), 1);
		assert!(source.follow_calls.borrow().is_empty());
	}

	#[test]
	fn global_optional_session_maps_none_to_public_and_some_to_authenticated() {
		let public_source = RecordingSource::new(SessionStatus::Revoked, false)
			.with_newest_first(vec![TweetId::new(1)])
			.with_posts(vec![record(
				1,
				"bob",
				Visibility::Everyone,
				PostStatus::Live,
			)]);
		assert_eq!(
			read_global_timeline(&public_source, None, 10),
			Ok(vec![TweetId::new(1)])
		);
		assert_eq!(public_source.session_calls.get(), 0);

		let invalid_source = RecordingSource::new(SessionStatus::Revoked, false)
			.with_newest_first(vec![TweetId::new(1)])
			.with_posts(vec![record(
				1,
				"bob",
				Visibility::Everyone,
				PostStatus::Live,
			)]);
		assert_eq!(
			read_global_timeline(&invalid_source, Some(SessionId::new(1)), 10),
			Err(TimelineError::Expired)
		);
		assert_eq!(invalid_source.session_calls.get(), 1);
	}

	#[test]
	fn select_global_uses_public_for_none_and_validates_for_some() {
		let snapshot = TimelineSnapshot {
			session_id: Some(SessionId::new(1)),
			session_status: SessionStatus::Revoked,
			account_exists: false,
			newest_first: vec![TweetId::new(1)],
			posts: vec![record(1, "bob", Visibility::Everyone, PostStatus::Live)],
			follows: Vec::new(),
		};

		assert_eq!(
			select_global(&snapshot, None, 10),
			Ok(vec![TweetId::new(1)])
		);
		assert_eq!(
			select_global(&snapshot, Some(SessionId::new(1)), 10),
			Err(TimelineError::Expired)
		);
	}

	#[test]
	fn snapshot_unknown_session_id_is_expired() {
		let snapshot = TimelineSnapshot {
			session_id: Some(SessionId::new(1)),
			session_status: SessionStatus::Active("alice".to_owned()),
			account_exists: true,
			newest_first: vec![TweetId::new(1)],
			posts: vec![record(1, "bob", Visibility::Everyone, PostStatus::Live)],
			follows: Vec::new(),
		};

		assert_eq!(
			select_authenticated_global(&snapshot, SessionId::new(2), 10),
			Err(TimelineError::Expired)
		);
		assert_eq!(
			select_personal(&snapshot, SessionId::new(2), 10),
			Err(TimelineError::Expired)
		);
	}

	#[derive(Debug, Clone)]
	struct TestWorld {
		snapshot: TimelineSnapshot,
		query_sid: SessionId,
		limit: usize,
	}

	impl Arbitrary for TestWorld {
		fn arbitrary(g: &mut Gen) -> Self {
			let sid = SessionId::arbitrary(g);
			let query_sid = if bool::arbitrary(g) {
				sid
			} else {
				SessionId::arbitrary(g)
			};
			let status = match *g.choose(&[0u8, 1, 2]).expect("status table is non-empty") {
				0 => SessionStatus::Unused,
				1 => SessionStatus::Active(String::arbitrary(g)),
				_ => SessionStatus::Revoked,
			};
			let account_exists = bool::arbitrary(g);
			let post_count = *g
				.choose(&[0usize, 1, 2, 3, 4, 5])
				.expect("post count table is non-empty");
			let posts: Vec<PostRecord> = (0..post_count)
				.map(|index| PostRecord {
					id: TweetId::new(index as u64),
					author: String::arbitrary(g),
					visibility: visibility_arbitrary(g),
					status: status_arbitrary(g),
				})
				.collect();
			let newest_count = *g
				.choose(&[0usize, 1, 2, 3, 4, 5, 6])
				.expect("newest count table is non-empty");
			let newest_first: Vec<TweetId> = (0..newest_count)
				.map(|_| {
					let index = *g
						.choose(&(0..=post_count + 1).collect::<Vec<_>>())
						.expect("newest id table is non-empty");
					TweetId::new(index as u64)
				})
				.collect();
			let viewer = match &status {
				SessionStatus::Active(user) => user.clone(),
				_ => String::arbitrary(g),
			};
			let mut follows = Vec::new();
			for post in &posts {
				if bool::arbitrary(g) {
					follows.push((viewer.clone(), post.author.clone()));
				}
			}
			let limit = *g
				.choose(&[0usize, 1, 2, 3, 4, 5, 6])
				.expect("limit table is non-empty");

			Self {
				snapshot: TimelineSnapshot {
					session_id: Some(sid),
					session_status: status,
					account_exists,
					newest_first,
					posts,
					follows,
				},
				query_sid,
				limit,
			}
		}

		fn shrink(&self) -> Box<dyn Iterator<Item = Self>> {
			empty_shrinker()
		}
	}

	fn find_post(snapshot: &TimelineSnapshot, id: TweetId) -> Option<&PostRecord> {
		snapshot.posts.iter().find(|post| post.id == id)
	}

	fn expected_valid(snapshot: &TimelineSnapshot, sid: SessionId) -> Option<&str> {
		if snapshot.session_id != Some(sid) {
			return None;
		}
		match &snapshot.session_status {
			SessionStatus::Active(user) if snapshot.account_exists => Some(user.as_str()),
			_ => None,
		}
	}

	fn expected_public(snapshot: &TimelineSnapshot, id: TweetId) -> bool {
		matches!(
			find_post(snapshot, id),
			Some(post)
				if post.status == PostStatus::Live
					&& post.visibility == Visibility::Everyone
		)
	}

	fn expected_follows(snapshot: &TimelineSnapshot, follower: &str, followee: &str) -> bool {
		snapshot
			.follows
			.iter()
			.any(|(f, e)| f == follower && e == followee)
	}

	fn expected_follows_post_author(snapshot: &TimelineSnapshot, user: &str, id: TweetId) -> bool {
		match find_post(snapshot, id) {
			Some(post) => expected_follows(snapshot, user, &post.author),
			None => false,
		}
	}

	fn expected_can_read(snapshot: &TimelineSnapshot, sid: SessionId, id: TweetId) -> bool {
		let Some(username) = expected_valid(snapshot, sid) else {
			return false;
		};
		let Some(post) = find_post(snapshot, id) else {
			return false;
		};

		post.status == PostStatus::Live
			&& (post.visibility == Visibility::Everyone
				|| expected_follows(snapshot, username, &post.author))
	}

	fn is_subsequence(candidate: &[TweetId], source: &[TweetId]) -> bool {
		let mut rest = source.iter();
		candidate
			.iter()
			.all(|id| rest.any(|candidate_source| candidate_source == id))
	}

	fn bounded_subsequence(
		result: &TimelineResult<Vec<TweetId>>,
		snapshot: &TimelineSnapshot,
		limit: usize,
	) -> bool {
		match result {
			Ok(ids) => {
				is_subsequence(ids, &snapshot.newest_first)
					&& ids.len() <= limit
					&& ids.len() <= snapshot.newest_first.len()
			}
			Err(TimelineError::Expired) => true,
		}
	}

	// Mirrors ImplProofs.public-selection-spec.
	#[quickcheck]
	fn prop_public_selection_matches_spec(world: TestWorld) -> bool {
		let snapshot = &world.snapshot;
		let expected: Vec<TweetId> = snapshot
			.newest_first
			.iter()
			.copied()
			.filter(|id| expected_public(snapshot, *id))
			.take(world.limit)
			.collect();

		select_public(snapshot, world.limit) == Ok(expected)
	}

	// Mirrors ImplProofs.authenticated-selection-spec.
	#[quickcheck]
	fn prop_authenticated_selection_matches_spec(world: TestWorld) -> bool {
		let snapshot = &world.snapshot;
		let expected = match expected_valid(snapshot, world.query_sid) {
			None => Err(TimelineError::Expired),
			Some(_) => {
				let readable: Vec<TweetId> = snapshot
					.newest_first
					.iter()
					.copied()
					.filter(|id| expected_can_read(snapshot, world.query_sid, *id))
					.collect();
				Ok(readable.into_iter().take(world.limit).collect())
			}
		};

		select_authenticated_global(snapshot, world.query_sid, world.limit) == expected
	}

	// Mirrors ImplProofs.personal-selection-spec.
	#[quickcheck]
	fn prop_personal_selection_matches_spec(world: TestWorld) -> bool {
		let snapshot = &world.snapshot;
		let expected = match expected_valid(snapshot, world.query_sid) {
			None => Err(TimelineError::Expired),
			Some(username) => {
				let readable: Vec<TweetId> = snapshot
					.newest_first
					.iter()
					.copied()
					.filter(|id| expected_can_read(snapshot, world.query_sid, *id))
					.collect();
				let followed: Vec<TweetId> = readable
					.into_iter()
					.filter(|id| expected_follows_post_author(snapshot, username, *id))
					.collect();
				Ok(followed.into_iter().take(world.limit).collect())
			}
		};

		select_personal(snapshot, world.query_sid, world.limit) == expected
	}

	// Mirrors ImplProofs.selection-bounded-subsequence.
	#[quickcheck]
	fn prop_selection_ids_are_bounded_order_preserving_subsequence(world: TestWorld) -> bool {
		let snapshot = &world.snapshot;
		let public = select_public(snapshot, world.limit);
		let authenticated = select_authenticated_global(snapshot, world.query_sid, world.limit);
		let personal = select_personal(snapshot, world.query_sid, world.limit);

		bounded_subsequence(&public, snapshot, world.limit)
			&& bounded_subsequence(&authenticated, snapshot, world.limit)
			&& bounded_subsequence(&personal, snapshot, world.limit)
	}
}
