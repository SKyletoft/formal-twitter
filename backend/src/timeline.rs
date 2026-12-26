//! Timeline selection request contract.
//!
//! This module is the canonical contract for choosing and reading a timeline.
//! It is derived from `spec/Interface.agda` and `spec/Twitter.agda` and fixes
//! the request fields, parameters, validation invariants, and selection
//! semantics. Transport parsing and the complete HTTP error-response contract
//! are owned by `crate::request_validation`; dispatch wiring, availability,
//! and frontend state are separate layers; this contract is what those layers
//! must preserve.
//!
//! The existing entry points implementing the contract are
//! [`read_public_timeline`], [`read_authenticated_global_timeline`],
//! [`read_personal_timeline`], [`read_global_timeline`],
//! [`select_public`], [`select_authenticated_global`],
//! [`select_personal`], [`select_global`], [`load_public_snapshot`], and
//! [`load_authenticated_snapshot`].
//!
//! # Canonical selections and wire mapping
//!
//! `spec/Interface.agda:43-44` defines the two timeline action constructors
//! `global-timeline (Maybe LoginToken) Nat` and `private-timeline LoginToken
//! Nat`; `spec/Interface.agda:345-347` maps them to
//! `read-global-timeline (just sid) n`, `read-global-timeline nothing n`, and
//! `read-personal-timeline sid n`. Those three spec commands are the three
//! canonical selections:
//!
//! | Selection | Spec command | Wire action and route | Request body lines | Session |
//! |---|---|---|---|---|
//! | `Public` | `read-global-timeline nothing n` | `global-timeline nothing n`, `POST /api/global-timeline` | `n` | absent |
//! | `AuthenticatedGlobal` | `read-global-timeline (just sid) n` | `global-timeline (just token) n`, `POST /api/global-timeline` | `token`, `n` | required |
//! | `Personal` | `read-personal-timeline sid n` | `private-timeline token n`, `POST /api/private-timeline` | `token`, `n` | required |
//!
//! `Personal` is the spec's `read-personal-timeline` and is exposed on the
//! wire as `private-timeline`; "private" here names the followed-author home
//! timeline, not a post visibility value.
//!
//! Request bodies are the text/plain decimal lines encoded by
//! `spec/Interface.agda:143-171`: the token first (when present), then `n`.
//! Selection is encoded by the action/route plus presence or absence of a
//! session token; the spec has no separate JSON `selection` field. On the
//! global route, no token means `Public` and a token means
//! `AuthenticatedGlobal`; a supplied but invalid token must never degrade to
//! public. `Personal` is reachable only through the private action, and a
//! token on the global route never implies personal selection. The current
//! frontend query-string convention is not part of this contract;
//! `spec/Interface.agda`'s request encoding remains canonical, with transport
//! adaptation left to the parser task.
//!
//! # Request fields and invariants
//!
//! The canonical request model has exactly these fields:
//!
//! - `selection`: required, one of `Public`, `AuthenticatedGlobal`, or
//!   `Personal`.
//! - `token`/session: optional only for `Public` and required for
//!   `AuthenticatedGlobal` and `Personal`. It is the spec `LoginToken`
//!   (`spec/Interface.agda:23-26`) / existing [`SessionId`], never a username
//!   or opaque credential.
//! - `len`/limit: required for every selection; this is the spec's `n`, a
//!   non-negative `Nat`, passed as the exact `take n` argument after filtering.
//!
//! Valid combinations are `Public` with no session, `AuthenticatedGlobal`
//! with one session, and `Personal` with one session. Contradictory
//! combinations (for example `Public` with a token, or an authenticated
//! selection without a token) are structurally invalid and must not be
//! coerced into another selection. No username, offset, cursor, sort
//! direction, filter, or hydration field is part of this contract; ordering
//! is always the spec's newest-first order.
//!
//! Validation is a separate layer, but it must cover at least: missing or
//! extra body lines/fields, malformed decimal token or length, overflow
//! beyond the implemented integer type, unknown selection or unsupported
//! route/action shape, and contradictory session presence. These structural
//! errors are distinct from a well-formed request whose session happens to
//! be expired, revoked, unknown, or active without an account: that is a
//! valid request and produces the `expired` result below. Exact HTTP statuses
//! and bodies are defined centrally by `crate::request_validation`.
//!
//! # Selection semantics
//!
//! Every selection reads from one consistent snapshot, starts from
//! `World.newest-first`, applies filters in the spec order, and then applies
//! `take n`. Filtering happens before truncation, so `n` counts returned
//! results after exclusions. Selected IDs preserve `World.newest-first`
//! order; the spec's no-duplicate-posts invariant means no deduplication step
//! is required.
//!
//! - **`Public`** (`spec/Twitter.agda:576-583`): no session validation and no
//!   follow lookup. Apply `is-post-public` (live and `everyone` only) via
//!   [`filter_public`], then `take n` via [`take_first`]. Implemented by
//!   [`read_public_timeline`] / [`select_public`], and by
//!   [`read_global_timeline`] / [`select_global`] when the optional session is
//!   `None`.
//! - **`AuthenticatedGlobal`** (`spec/Twitter.agda:566-574`): require a valid
//!   session first via `can_have_valid_session`. Apply `can-read-post` for
//!   that session via [`filter_readable_as`], then `take n`. It is not restricted
//!   to followed authors. Implemented by
//!   [`read_authenticated_global_timeline`] / [`select_authenticated_global`],
//!   and by [`read_global_timeline`] / [`select_global`] when the optional
//!   session is `Some(sid)`.
//! - **`Personal`** (`spec/Twitter.agda:555-564`): require a valid session
//!   first via `can_have_valid_session`. Apply `can-read-post` for that
//!   session via [`filter_readable_as`], then `follows-post-author` using the
//!   username from the validated session via [`filter_followed_authors`],
//!   then `take n`. Self is not implicitly followed. Implemented by
//!   [`read_personal_timeline`] / [`select_personal`]; it is reachable only
//!   through the private action, not through [`read_global_timeline`] or
//!   [`select_global`].
//!
//! Missing, deleted, or unreadable posts are omitted, not reported as
//! denials; timeline selection has no `denied` path for ordinary filtering.
//! Invalid, revoked, unknown, or active-without-account sessions produce
//! `expired` (spec `failed-access`, `spec/Twitter.agda:462-466`), represented
//! by [`TimelineError::Expired`] and mapped by the HTTP layer to the existing
//! `outdated-login-token` response (`spec/Interface.agda:206,240-248`, HTTP
//! 401). Session validation occurs before candidate reads, including when
//! `n = 0` or the timeline is empty. An empty valid timeline is a successful
//! empty selection (`Ok(Vec::new())`).
//!
//! Success maps to `returned-timeline` in the spec and then to the existing
//! `timeline` response (`spec/Interface.agda:258-265`): ordered tweet IDs,
//! `200 OK`, and `Cache-Control: no-store`. No tweet summaries or hydration
//! are added by this contract.
//!
//! # Downstream acceptance criteria
//!
//! Later parsing, dispatch, test, and integration tasks must preserve this
//! contract and can rely on the following checks:
//!
//! - **Dispatch matrix:** each valid selection maps to the matching existing
//!   entry point and argument shape:
//!
//!   | Selection and session | Spec action | Existing entry point |
//!   |---|---|---|
//!   | `Public`, no token | `global-timeline nothing n` | [`read_global_timeline`]`(source, None, n)` / [`read_public_timeline`]`(source, n)` |
//!   | `AuthenticatedGlobal`, `Some(token)` | `global-timeline (just token) n` | [`read_global_timeline`]`(source, Some(token), n)` / [`read_authenticated_global_timeline`]`(source, token, n)` |
//!   | `Personal`, `Some(token)` | `private-timeline token n` | [`read_personal_timeline`]`(source, token, n)` |
//!
//!   Contradictory session presence is rejected without coercion, an invalid
//!   token on the global route never falls back to `Public`, and `Personal`
//!   is reachable only through the private action.
//! - **Properties:** output IDs are an order-preserving subsequence of
//!   `World.newest-first`; result length is bounded by both `n` and the
//!   candidate count; filtering precedes truncation so `n` counts post-
//!   exclusion results; invalid sessions return `Expired` for both
//!   authenticated selections (including `n = 0` and empty timelines);
//!   `Personal` filters with the validated session username's follows and
//!   never treats self as followed; `AuthenticatedGlobal` is not restricted
//!   to followed authors; `Public` depends only on `is-post-public`; empty
//!   valid timelines return `Ok(Vec::new())`; structural validation succeeds
//!   exactly when the selection/session pair encodes one of the three spec
//!   actions.
//! - **Tests and proofs:** unit and QuickCheck properties for these rules are
//!   specified together with matching statements in
//!   `backend/ImplProofs.agda`, checking the same condition for every spec
//!   `forall` in the timeline rules.
//! - **Network integration:** exercise public success, authenticated-global
//!   success, personal success, invalid/revoked/unknown token rejection with
//!   the spec's `outdated-login-token` response, and non-fallback for an
//!   invalid token on the global route.
//!
//! # Out of scope
//!
//! Parser and dispatcher implementation, HTTP status/error-body policy,
//! frontend selector/default state, availability rules, hydration, and
//! persistence are not specified here.

use std::collections::{HashMap, HashSet};

use crate::post_order::PostOrderError;
use crate::session::{SessionId, SessionLookup, SessionStatus, can_have_valid_session};
use crate::tweet_summary::TweetId;
use crate::visibility::{
	PostStatus, PostView, TimelineReadWorld, Visibility, filter_followed_authors, filter_public,
	filter_readable_as, take_first,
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

/// Fallible timeline source whose newest-first order load can surface storage
/// failures instead of turning them into an empty timeline.
pub trait FallibleTimelineSource: TimelineSource {
	/// Loads candidate IDs in newest-first order once, propagating storage
	/// failures to the caller.
	fn try_load_newest_first(&self) -> Result<Vec<TweetId>, PostOrderError>;
}

/// Timeline selection failure.
///
/// [`TimelineError::Expired`] is the contract result for a well-formed
/// authenticated timeline request whose session is `Unused` (unknown or
/// missing), `Revoked`, or `Active` without an existing account
/// (`spec/Twitter.agda:462-466`). It is distinct from a structurally invalid
/// request and from a valid empty timeline, which is `Ok(Vec::new())`.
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

/// One-pass index over a [`TimelineSnapshot`] for selection filtering.
///
/// Selection builds this view once per request so `post_at` and `follows`
/// become O(1) lookups instead of scanning `posts` and `follows` per
/// candidate.
struct IndexedSnapshot<'a> {
	snapshot: &'a TimelineSnapshot,
	posts: HashMap<u64, &'a PostRecord>,
	follows: HashMap<&'a str, HashSet<&'a str>>,
}

impl<'a> IndexedSnapshot<'a> {
	fn new(snapshot: &'a TimelineSnapshot) -> Self {
		let mut posts = HashMap::with_capacity(snapshot.posts.len());
		for post in &snapshot.posts {
			posts.entry(post.id.value()).or_insert(post);
		}
		let mut follows: HashMap<&str, HashSet<&str>> = HashMap::new();
		for (follower, followee) in &snapshot.follows {
			follows
				.entry(follower.as_str())
				.or_default()
				.insert(followee.as_str());
		}
		Self {
			snapshot,
			posts,
			follows,
		}
	}
}

impl SessionLookup for IndexedSnapshot<'_> {
	type Account = ();

	fn session_status(&self, sid: SessionId) -> SessionStatus {
		self.snapshot.session_status(sid)
	}

	fn account_at(&self, username: &str) -> Option<Self::Account> {
		self.snapshot.account_at(username)
	}
}

impl TimelineReadWorld for IndexedSnapshot<'_> {
	fn post_at(&self, id: TweetId) -> Option<PostView<'_>> {
		self.posts.get(&id.value()).map(|post| PostView {
			author: &post.author,
			visibility: post.visibility,
			status: post.status,
		})
	}

	fn follows(&self, follower: &str, followee: &str) -> bool {
		self.follows
			.get(follower)
			.is_some_and(|followees| followees.contains(followee))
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

/// Which post authors need follow edges loaded for a selection.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum FollowScope {
	/// `AuthenticatedGlobal` checks follows only for live followers-only posts.
	ReadablePrivateAuthors,
	/// `Personal` also filters readable public posts by followed author.
	LiveAuthors,
}

fn follow_author_targets(posts: &[PostRecord], scope: FollowScope) -> Vec<String> {
	let mut seen = HashSet::new();
	let mut authors = Vec::new();
	for post in posts {
		let needed = match scope {
			FollowScope::ReadablePrivateAuthors => {
				post.status == PostStatus::Live && post.visibility == Visibility::FollowersOnly
			}
			FollowScope::LiveAuthors => post.status == PostStatus::Live,
		};
		if needed && seen.insert(post.author.as_str()) {
			authors.push(post.author.clone());
		}
	}
	authors
}

/// Loads a public timeline snapshot from a fallible source, loading the
/// newest-first order first and propagating any storage failure.
pub fn load_public_snapshot_fallible<S: FallibleTimelineSource>(
	source: &S,
) -> Result<TimelineSnapshot, PostOrderError> {
	let newest_first = source.try_load_newest_first()?;
	let candidate_ids = unique_ids(&newest_first);
	let posts = source.load_post_records(&candidate_ids);

	Ok(TimelineSnapshot {
		session_id: None,
		session_status: SessionStatus::Unused,
		account_exists: false,
		newest_first,
		posts,
		follows: Vec::new(),
	})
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
///
/// Follow edges are loaded in one batch for the authors of live posts, which
/// is the full set needed by personal selection for the snapshot returned
/// here. Global authenticated reads use the narrower private helpers below.
pub fn load_authenticated_snapshot<S: TimelineSource>(
	source: &S,
	sid: SessionId,
) -> TimelineResult<TimelineSnapshot> {
	load_authenticated_snapshot_for(source, sid, FollowScope::LiveAuthors)
}

fn load_authenticated_snapshot_for<S: TimelineSource>(
	source: &S,
	sid: SessionId,
	scope: FollowScope,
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
	let authors = follow_author_targets(&posts, scope);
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

/// Selects `Public` (`read-global-timeline nothing n`) IDs from `snapshot`.
///
/// Applies `spec/Twitter.agda:576-583`: [`filter_public`] (`is-post-public`)
/// first, then [`take_first`] (`take n`). No session validation or follow
/// lookup is performed.
pub fn select_public(snapshot: &TimelineSnapshot, limit: usize) -> TimelineResult<Vec<TweetId>> {
	if limit == 0 || snapshot.newest_first.is_empty() {
		return Ok(Vec::new());
	}
	let indexed = IndexedSnapshot::new(snapshot);
	let public = filter_public(&indexed, &snapshot.newest_first);
	Ok(take_first(&public, limit))
}

/// Selects `AuthenticatedGlobal` (`read-global-timeline (just sid) n`) IDs.
///
/// Validates `sid` first, returning [`TimelineError::Expired`] when invalid,
/// then applies `spec/Twitter.agda:566-574`: [`filter_readable_as`]
/// (`can-read-post`) followed by [`take_first`] (`take n`). The result is not
/// restricted to followed authors.
pub fn select_authenticated_global(
	snapshot: &TimelineSnapshot,
	sid: SessionId,
	limit: usize,
) -> TimelineResult<Vec<TweetId>> {
	let Some(valid) = can_have_valid_session(snapshot, sid) else {
		return Err(TimelineError::Expired);
	};
	if limit == 0 || snapshot.newest_first.is_empty() {
		return Ok(Vec::new());
	}
	let indexed = IndexedSnapshot::new(snapshot);
	let readable = filter_readable_as(&indexed, &valid.username, &snapshot.newest_first);
	Ok(take_first(&readable, limit))
}

/// Selects `Personal` (`read-personal-timeline sid n`) IDs from `snapshot`.
///
/// Validates `sid` first, returning [`TimelineError::Expired`] when invalid,
/// then applies `spec/Twitter.agda:555-564`: [`filter_readable_as`]
/// (`can-read-post`), [`filter_followed_authors`] using the validated
/// session username (`follows-post-author`), then [`take_first`] (`take n`).
/// Self is not implicitly followed.
pub fn select_personal(
	snapshot: &TimelineSnapshot,
	sid: SessionId,
	limit: usize,
) -> TimelineResult<Vec<TweetId>> {
	let Some(valid) = can_have_valid_session(snapshot, sid) else {
		return Err(TimelineError::Expired);
	};
	if limit == 0 || snapshot.newest_first.is_empty() {
		return Ok(Vec::new());
	}
	let indexed = IndexedSnapshot::new(snapshot);
	let readable = filter_readable_as(&indexed, &valid.username, &snapshot.newest_first);
	let followed = filter_followed_authors(&indexed, &valid.username, &readable);
	Ok(take_first(&followed, limit))
}

/// Selects `Public` for `None` and `AuthenticatedGlobal` for `Some(sid)`.
///
/// This is the global route's optional-session mapping
/// (`spec/Interface.agda:345-346`). `Some(sid)` never falls back to public when
/// the session is invalid, and the global route cannot select `Personal`.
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

/// Reads and selects a `Public` timeline (`read-global-timeline nothing n`).
///
/// Uses the `spec/Twitter.agda:576-583` pipeline: one consistent snapshot,
/// `is-post-public` filter, then `take n`. Session- and follow-related loads
/// are skipped.
pub fn read_public_timeline<S: TimelineSource>(
	source: &S,
	limit: usize,
) -> TimelineResult<Vec<TweetId>> {
	let snapshot = load_public_snapshot(source);
	select_public(&snapshot, limit)
}

/// Reads and selects an `AuthenticatedGlobal` timeline
/// (`read-global-timeline (just sid) n`).
///
/// Validates `sid` before any candidate/post/follow read, including for
/// `limit == 0` or an empty timeline, then applies the
/// `spec/Twitter.agda:566-574` pipeline: `can-read-post` filter, then `take n`.
/// Follow edges are loaded only for authors of live followers-only posts,
/// which are the only candidates that need a follow lookup for this selection.
pub fn read_authenticated_global_timeline<S: TimelineSource>(
	source: &S,
	sid: SessionId,
	limit: usize,
) -> TimelineResult<Vec<TweetId>> {
	let snapshot =
		load_authenticated_snapshot_for(source, sid, FollowScope::ReadablePrivateAuthors)?;
	select_authenticated_global(&snapshot, sid, limit)
}

/// Reads and selects a `Personal` timeline (`read-personal-timeline sid n`).
///
/// Validates `sid` before any candidate/post/follow read, including for
/// `limit == 0` or an empty timeline, then applies the
/// `spec/Twitter.agda:555-564` pipeline: `can-read-post` filter,
/// `follows-post-author` filter using the validated session username, then
/// `take n`. Reached only by the private action.
pub fn read_personal_timeline<S: TimelineSource>(
	source: &S,
	sid: SessionId,
	limit: usize,
) -> TimelineResult<Vec<TweetId>> {
	let snapshot = load_authenticated_snapshot(source, sid)?;
	select_personal(&snapshot, sid, limit)
}

/// Reads and selects the global timeline with an optional session.
///
/// `None` dispatches to [`read_public_timeline`] (`Public`);
/// `Some(sid)` dispatches to [`read_authenticated_global_timeline`]
/// (`AuthenticatedGlobal`), never silently falling back to public when the
/// session is invalid. `Personal` is not reachable through this entry point.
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
		FallibleTimelineSource, PostRecord, TimelineError, TimelineResult, TimelineSnapshot,
		TimelineSource, load_public_snapshot_fallible, read_authenticated_global_timeline,
		read_global_timeline, read_personal_timeline, read_public_timeline,
		select_authenticated_global, select_global, select_personal, select_public,
	};
	use crate::post_order::PostOrderError;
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
		order_error: Option<PostOrderError>,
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
				order_error: None,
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

		fn with_order_error(mut self, error: PostOrderError) -> Self {
			self.order_error = Some(error);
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

	impl FallibleTimelineSource for RecordingSource {
		fn try_load_newest_first(&self) -> Result<Vec<TweetId>, PostOrderError> {
			if let Some(error) = self.order_error {
				return Err(error);
			}
			self.newest_first_calls
				.set(self.newest_first_calls.get() + 1);
			Ok(self.newest_first.clone())
		}
	}

	#[test]
	fn fallible_public_snapshot_propagates_order_error_without_post_reads() {
		for error in [
			PostOrderError::DuplicatePostId,
			PostOrderError::CorruptPostId,
			PostOrderError::Internal,
		] {
			let source = RecordingSource::new(SessionStatus::Unused, false)
				.with_newest_first(vec![TweetId::new(1)])
				.with_posts(vec![record(
					1,
					"alice",
					Visibility::Everyone,
					PostStatus::Live,
				)])
				.with_order_error(error);

			assert_eq!(load_public_snapshot_fallible(&source), Err(error));
			assert!(source.post_calls.borrow().is_empty());
		}
	}

	#[test]
	fn fallible_public_snapshot_loads_newest_first_and_post_records() {
		let source = RecordingSource::new(SessionStatus::Unused, false)
			.with_newest_first(vec![TweetId::new(2), TweetId::new(1)])
			.with_posts(vec![record(
				1,
				"alice",
				Visibility::Everyone,
				PostStatus::Live,
			)]);

		let snapshot = load_public_snapshot_fallible(&source)
			.expect("fallible snapshot should load when order succeeds");
		assert_eq!(
			snapshot.newest_first,
			vec![TweetId::new(2), TweetId::new(1)]
		);
		assert_eq!(
			snapshot.posts,
			vec![record(1, "alice", Visibility::Everyone, PostStatus::Live,)]
		);
		assert_eq!(source.post_calls.borrow().len(), 1);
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

		let valid_source = RecordingSource::new(SessionStatus::Active("alice".to_owned()), true)
			.with_newest_first(vec![TweetId::new(1), TweetId::new(2)])
			.with_posts(vec![
				record(1, "bob", Visibility::Everyone, PostStatus::Live),
				record(2, "alice", Visibility::Everyone, PostStatus::Live),
			]);
		assert_eq!(read_public_timeline(&valid_source, 0), Ok(Vec::new()));
		assert_eq!(
			read_authenticated_global_timeline(&valid_source, SessionId::new(1), 0),
			Ok(Vec::new())
		);
		assert_eq!(
			read_personal_timeline(&valid_source, SessionId::new(1), 0),
			Ok(Vec::new())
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
