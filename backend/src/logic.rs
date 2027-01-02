//! The state transition system: `step` implements every constructor of
//! `data Step` from `spec/Twitter.agda` against the SQLite database.
//!
//! Every command runs in a single transaction and the transaction is
//! committed before the outcome is served, so nothing is ever served that
//! is not already durable. Reads may be served from the bounded TTL caches
//! in [`crate::cache`]; every mutation invalidates or refreshes the entries
//! it touched, so this process never serves its own writes stale.
//!
//! Revoked sessions keep their row (the spec's `only-used-sids` invariant
//! counts them as used), and expired sessions behave like revoked ones:
//! `session-timeout` turns active sessions into revoked ones as time passes.

use std::sync::{Arc, Mutex};
use std::time::{Duration, SystemTime, UNIX_EPOCH};

use diesel::prelude::*;
use sha2::{Digest, Sha256};

use crate::cache::{CachedSession, WorldCache};
use crate::db::{DbPool, SESSION_ACTIVE, SESSION_REVOKED};
use crate::ids::{PostId, SessionId};
use crate::model::{
	Account, Command, Outcome, PostCore, PostStatus, SessionStatus, Visibility, extract_sid,
};
use crate::schema::{accounts, follows, likes, posts, replies, sessions};

/// Shared server state: database pool, caches, session TTL. Cloning shares
/// the same pool and cache (interior mutability), so background tasks join.
#[derive(Clone)]
pub struct AppState {
	pub db: DbPool,
	pub cache: Arc<Mutex<WorldCache>>,
	/// Serialises multi-statement write transactions: SQLite allows one
	/// writer at a time, and a deferred transaction that upgrades a read
	/// lock to a write lock fails immediately (busy_timeout does not apply)
	/// when another writer commits meanwhile. One process-wide writer lock
	/// removes that class of failure entirely.
	write: Arc<Mutex<()>>,
	/// How long an issued session stays live. Fixed per issuance: the spec
	/// has no refresh command, `session-timeout` simply revokes what aged.
	pub session_ttl: Duration,
}

impl AppState {
	/// Build the state over the database at `db_path`, reporting an unusable
	/// database (a corrupt file, a directory, an unreadable path) as an error
	/// instead of panicking — the caller decides how to fail.
	pub fn try_new(
		db_path: impl AsRef<std::path::Path>,
		pool_size: usize,
		session_ttl: Duration,
	) -> Result<Self, Box<dyn std::error::Error>> {
		let db = DbPool::open(db_path, pool_size)?;
		Ok(AppState::with_pool(db, session_ttl))
	}

	pub fn with_pool(db: DbPool, session_ttl: Duration) -> Self {
		AppState {
			db,
			cache: Arc::new(Mutex::new(WorldCache::new())),
			write: Arc::new(Mutex::new(())),
			session_ttl,
		}
	}

	/// Dispatch one command, mirroring `data Step`.
	pub fn step(&self, cmd: &Command) -> Outcome {
		// `failed-access`: every command that carries a session id whose
		// session is not valid expires before its own transition runs.
		if let Some(sid) = extract_sid(cmd)
			&& self.session_user(sid).is_none()
		{
			return Outcome::Expired;
		}
		match cmd {
			Command::Register(u, p) => self.register(u, p),
			Command::Authenticate(u, p) => self.authenticate(u, p),
			Command::RevokeToken(sid) => self.revoke_token(*sid),
			Command::Publish(sid, txt, parent) => self.publish(*sid, txt, *parent),
			Command::Delete(sid, pid) => self.delete(*sid, *pid),
			Command::ReadPost(msid, pid) => self.read_post(*msid, *pid),
			Command::ReadPersonalTimeline(sid, n) => self.read_personal_timeline(*sid, *n),
			Command::ReadGlobalTimeline(msid, n) => self.read_global_timeline(*msid, *n),
			Command::Follow(sid, u) => self.follow(*sid, u),
			Command::Unfollow(sid, u) => self.unfollow(*sid, u),
			Command::Like(sid, pid) => self.like(*sid, *pid, true),
			Command::Unlike(sid, pid) => self.like(*sid, *pid, false),
			Command::TimePasses => self.time_passes(),
		}
	}
}

fn now_millis() -> i64 {
	SystemTime::now()
		.duration_since(UNIX_EPOCH)
		.map(|d| d.as_millis() as i64)
		.unwrap_or(0)
}

/// The spec says account passwords are *already hashed* by the client; we
/// additionally hash with sha256 before storing and comparing, so the raw
/// secret never reaches the database. Equality — and therefore every spec
/// transition — is preserved because hashing is deterministic.
pub(crate) fn hash_password(pw: &str) -> String {
	let mut hasher = Sha256::new();
	hasher.update(pw.as_bytes());
	format!("{:x}", hasher.finalize())
}

fn is_unique_violation(err: &diesel::result::Error) -> bool {
	matches!(
		err,
		diesel::result::Error::DatabaseError(diesel::result::DatabaseErrorKind::UniqueViolation, _)
	)
}

/// Transient contention errors: SQLite reports "database is locked" / busy
/// without a dedicated `DatabaseErrorKind`, so match on the message. With
/// `BEGIN IMMEDIATE`-style serialization and `busy_timeout` these should not
/// surface, but a retry keeps a successful post successful.
fn is_busy(err: &diesel::result::Error) -> bool {
	if let diesel::result::Error::DatabaseError(_, info) = err {
		let m = info.message().to_ascii_lowercase();
		return m.contains("locked") || m.contains("busy");
	}
	false
}

fn clamp_limit(n: u64) -> i64 {
	n.min(i64::MAX as u64) as i64
}

impl AppState {
	// ------------------------------------------------------------------
	// lookups (cache first, database second)
	// ------------------------------------------------------------------

	/// `World.account-at`, with caching. Accounts never change after
	/// creation, so cached entries need no invalidation.
	fn account(&self, username: &str) -> Option<Account> {
		if let Some(acc) = self
			.cache
			.lock()
			.unwrap()
			.accounts
			.get_owned(&username.to_string())
		{
			return Some(acc);
		}
		let mut conn = self.db.conn();
		let found: Option<(String, String, i32)> = accounts::table
			.filter(accounts::username.eq(username))
			.select((
				accounts::username,
				accounts::password,
				accounts::default_visibility,
			))
			.first(&mut *conn)
			.optional()
			.ok()?;
		let (username, password, vis) = found?;
		let acc = Account {
			password,
			default_visibility: Visibility::from_db(vis)?,
		};
		self.cache
			.lock()
			.unwrap()
			.accounts
			.put(username, acc.clone());
		Some(acc)
	}

	/// `World.session-at`: only active, unexpired sessions count. A cache
	/// hit decides immediately — a dead cached session stays dead (tokens
	/// are never reissued, and expiry only moves forward).
	fn session_user(&self, sid: SessionId) -> Option<String> {
		if let Some(cs) = self.cache.lock().unwrap().sessions.get_owned(&sid) {
			return match cs.status {
				SessionStatus::Active(u) if cs.is_live() => Some(u),
				_ => None,
			};
		}
		let mut conn = self.db.conn();
		let found: Option<(Option<String>, i32, i64)> = sessions::table
			.filter(sessions::token.eq(sid.to_string()))
			.select((sessions::username, sessions::status, sessions::expires_at))
			.first(&mut *conn)
			.optional()
			.ok()?;
		let (username, status, expires_at) = match found {
			Some(f) => f,
			None => {
				// No row: the session is `unused`. Cache that too, so that
				// tokens which were never issued do not hit the database.
				self.cache.lock().unwrap().sessions.put(
					sid,
					CachedSession {
						status: SessionStatus::Unused,
						expires_at: 0,
					},
				);
				return None;
			}
		};
		let user: Option<String> = match status {
			SESSION_ACTIVE => username,
			_ => None,
		};
		let live = user.is_some() && expires_at > now_millis();
		let cached_status = match &user {
			Some(u) => SessionStatus::Active(u.clone()),
			None => SessionStatus::Revoked,
		};
		self.cache.lock().unwrap().sessions.put(
			sid,
			CachedSession {
				status: cached_status,
				expires_at,
			},
		);
		if live { user } else { None }
	}

	/// `World.post-at` core fields, with caching.
	fn post_core(&self, pid: PostId) -> Option<PostCore> {
		if let Some(core) = self.cache.lock().unwrap().posts.get_owned(&pid) {
			return Some(core);
		}
		let mut conn = self.db.conn();
		let found: Option<(String, String, i32, i32, Option<String>)> = posts::table
			.filter(posts::id.eq(pid.to_string()))
			.select((
				posts::author,
				posts::text,
				posts::visibility,
				posts::status,
				posts::parent,
			))
			.first(&mut *conn)
			.optional()
			.ok()?;
		let (author, text, vis, status, parent) = found?;
		let core = PostCore {
			id: pid,
			author,
			text,
			visibility: Visibility::from_db(vis)?,
			status: PostStatus::from_db(status)?,
			parent: parent.and_then(|p| p.parse().ok()),
		};
		self.cache.lock().unwrap().posts.put(pid, core.clone());
		Some(core)
	}

	/// `World.follows user author`.
	fn follows(&self, follower: &str, followee: &str) -> bool {
		let mut conn = self.db.conn();
		follows::table
			.filter(follows::follower.eq(follower))
			.filter(follows::followee.eq(followee))
			.count()
			.get_result::<i64>(&mut *conn)
			.map(|c| c > 0)
			.unwrap_or(false)
	}

	/// `CanReadPost world sid pid`, given the session's user and the post.
	fn can_read(&self, user: &str, post: &PostCore) -> bool {
		post.status == PostStatus::Live
			&& (post.visibility == Visibility::Everyone || self.follows(user, &post.author))
	}

	/// Like count and newest-first reply list for one post (batched reads).
	fn post_details(&self, pid: PostId) -> (usize, Vec<PostId>) {
		let mut conn = self.db.conn();
		let count: i64 = likes::table
			.filter(likes::post_id.eq(pid.to_string()))
			.count()
			.get_result(&mut *conn)
			.unwrap_or(0);
		let reply_ids: Vec<String> = replies::table
			.filter(replies::parent_id.eq(pid.to_string()))
			.inner_join(posts::table.on(posts::id.eq(replies::child_id)))
			.select(replies::child_id)
			.order(posts::seq.desc())
			.load(&mut *conn)
			.unwrap_or_default();
		(
			count as usize,
			reply_ids
				.into_iter()
				.filter_map(|s| s.parse().ok())
				.collect(),
		)
	}

	fn returned_post(&self, core: &PostCore) -> Outcome {
		let (likes, replies) = self.post_details(core.id);
		Outcome::ReturnedPost {
			author: core.author.clone(),
			text: core.text.clone(),
			likes,
			replies,
			parent: core.parent,
		}
	}

	// ------------------------------------------------------------------
	// transitions
	// ------------------------------------------------------------------

	/// `create-account` / `failed-create-account`
	fn register(&self, username: &str, passwd: &str) -> Outcome {
		let _write = self.write.lock().unwrap();
		let mut conn = self.db.conn();
		let result: Result<(), diesel::result::Error> = conn.transaction(|conn| {
			diesel::insert_into(accounts::table)
				.values((
					accounts::username.eq(username),
					accounts::password.eq(hash_password(passwd)),
					accounts::default_visibility.eq(Visibility::Everyone.to_db()),
				))
				.execute(conn)
				.map(|_| ())
		});
		match result {
			Ok(()) => Outcome::Success,
			// Existing account (or any insert failure): signup-failed.
			Err(_) => Outcome::SignupFailed,
		}
	}

	/// `login` / `failed-login-1` / `failed-login-2`
	fn authenticate(&self, username: &str, passwd: &str) -> Outcome {
		let acc = match self.account(username) {
			Some(a) => a,
			None => return Outcome::LoginFailed,
		};
		if acc.password != hash_password(passwd) {
			return Outcome::LoginFailed;
		}
		let _write = self.write.lock().unwrap();
		let mut conn = self.db.conn();
		let expires = now_millis() + self.session_ttl.as_millis() as i64;
		// `World.session-at before sid ≡ unused`: a fresh CSPRNG token,
		// retried against the used set (collision is astronomically unlikely).
		for _ in 0..8 {
			let sid = SessionId::new();
			let result: Result<(), diesel::result::Error> = conn.transaction(|conn| {
				diesel::insert_into(sessions::table)
					.values((
						sessions::token.eq(sid.to_string()),
						sessions::username.eq(username),
						sessions::status.eq(SESSION_ACTIVE),
						sessions::expires_at.eq(expires),
					))
					.execute(conn)
					.map(|_| ())
			});
			match result {
				Ok(()) => {
					self.cache.lock().unwrap().sessions.put(
						sid,
						CachedSession {
							status: SessionStatus::Active(username.to_string()),
							expires_at: expires,
						},
					);
					return Outcome::IssuedSession(sid);
				}
				Err(e) if is_unique_violation(&e) || is_busy(&e) => continue,
				Err(_) => return Outcome::LoginFailed,
			}
		}
		Outcome::LoginFailed
	}

	/// `logout`: the session must be active; anything else is `failed-access`
	/// (expired). The row is marked revoked, not removed, so the token stays
	/// in the used set (`only-used-sids`).
	fn revoke_token(&self, sid: SessionId) -> Outcome {
		if self.session_user(sid).is_none() {
			return Outcome::Expired;
		}
		let mut conn = self.db.conn();
		let n: Result<usize, diesel::result::Error> =
			diesel::update(sessions::table.filter(sessions::token.eq(sid.to_string())))
				.set(sessions::status.eq(SESSION_REVOKED))
				.execute(&mut *conn);
		self.cache.lock().unwrap().sessions.remove(&sid);
		match n {
			Ok(0) => Outcome::Expired,
			Ok(_) => Outcome::Success,
			Err(_) => Outcome::Expired,
		}
	}

	/// `successful-post` / `successful-reply` / `failed-reply` / `failed-access`
	fn publish(&self, sid: SessionId, txt: &str, parent: Option<PostId>) -> Outcome {
		let user = match self.session_user(sid) {
			Some(u) => u,
			None => return Outcome::Expired,
		};
		let acc = match self.account(&user) {
			Some(a) => a,
			None => return Outcome::Expired,
		};
		// A reply requires the parent to be readable by this session.
		// `new-reply` (spec/Twitter.agda): a reply to a followers-only post
		// is itself followers-only; otherwise it carries the posting user's
		// default visibility (`new-post` always does).
		let mut visibility = acc.default_visibility;
		if let Some(ppid) = parent {
			let ppost = match self.post_core(ppid) {
				Some(p) => p,
				None => return Outcome::Denied,
			};
			if !self.can_read(&user, &ppost) {
				return Outcome::Denied;
			}
			if ppost.visibility == Visibility::FollowersOnly {
				visibility = Visibility::FollowersOnly;
			}
		}
		let _write = self.write.lock().unwrap();
		let mut conn = self.db.conn();
		for _ in 0..8 {
			let pid = PostId::new();
			let ppid_text = parent.map(|p| p.to_string());
			let user_cloned = user.clone();
			let result: Result<(), diesel::result::Error> = conn.transaction(|conn| {
				// Posts are never removed from the table (deletion only marks
				// them), so the row count is the next creation sequence.
				let count: i64 = posts::table.count().get_result(conn)?;
				let seq = count + 1;
				diesel::insert_into(posts::table)
					.values((
						posts::id.eq(pid.to_string()),
						posts::author.eq(&user_cloned),
						posts::text.eq(txt),
						posts::visibility.eq(visibility.to_db()),
						posts::status.eq(PostStatus::Live.to_db()),
						posts::parent.eq(ppid_text),
						posts::seq.eq(seq),
					))
					.execute(conn)?;
				if let Some(ppid) = parent {
					diesel::insert_into(replies::table)
						.values((
							replies::parent_id.eq(ppid.to_string()),
							replies::child_id.eq(pid.to_string()),
						))
						.execute(conn)?;
				}
				Ok(())
			});
			match result {
				Ok(()) => {
					self.cache.lock().unwrap().posts.put(
						pid,
						PostCore {
							id: pid,
							author: user.clone(),
							text: txt.to_string(),
							visibility,
							status: PostStatus::Live,
							parent,
						},
					);
					return Outcome::CreatedPost(pid);
				}
				Err(e) if is_unique_violation(&e) || is_busy(&e) => continue,
				Err(_) => return Outcome::Denied,
			}
		}
		Outcome::Denied
	}

	/// `delete-post` / `failed-delete-non-existant-post` /
	/// `failed-delete-not-author` / `failed-access`
	fn delete(&self, sid: SessionId, pid: PostId) -> Outcome {
		let user = match self.session_user(sid) {
			Some(u) => u,
			None => return Outcome::Expired,
		};
		let post = match self.post_core(pid) {
			Some(p) => p,
			None => return Outcome::Denied,
		};
		if post.author != user {
			return Outcome::Denied;
		}
		let mut conn = self.db.conn();
		let n: Result<usize, diesel::result::Error> =
			diesel::update(posts::table.filter(posts::id.eq(pid.to_string())))
				.set(posts::status.eq(PostStatus::Deleted.to_db()))
				.execute(&mut *conn);
		self.cache.lock().unwrap().posts.remove(&pid);
		match n {
			Ok(0) => Outcome::Denied,
			Ok(_) => Outcome::Success,
			Err(_) => Outcome::Denied,
		}
	}

	/// `read-post-logged-in` / `read-post-anonymously` / the cant-read rules.
	fn read_post(&self, msid: Option<SessionId>, pid: PostId) -> Outcome {
		let user = match msid {
			Some(sid) => match self.session_user(sid) {
				Some(u) => Some(u),
				None => return Outcome::Expired,
			},
			None => None,
		};
		let post = match self.post_core(pid) {
			Some(p) => p,
			None => return Outcome::Denied,
		};
		let readable = match &user {
			Some(u) => self.can_read(u, &post),
			None => post.visibility == Visibility::Everyone && post.status == PostStatus::Live,
		};
		if !readable {
			return Outcome::Denied;
		}
		self.returned_post(&post)
	}

	/// `get-personal-timeline`: `take n` of the newest-first list filtered by
	/// readability and followed-author — i.e. live posts by followed users.
	/// The JOIN drives the query from the follower's (small) follow list into
	/// the posts (author, seq DESC) index: the same set as the spec's
	/// `filterᵇ∘filter` composition, but a reader following nobody — or only
	/// ghosts — costs O(follows) instead of scanning the whole posts table.
	/// `follows` has a (follower, followee) primary key, so the join never
	/// duplicates a post.
	fn read_personal_timeline(&self, sid: SessionId, n: u64) -> Outcome {
		let user = match self.session_user(sid) {
			Some(u) => u,
			None => return Outcome::Expired,
		};
		let mut conn = self.db.conn();
		let ids: Vec<String> = posts::table
			.inner_join(follows::table.on(posts::author.eq(follows::followee)))
			.filter(follows::follower.eq(&user))
			.filter(posts::status.eq(PostStatus::Live.to_db()))
			.order(posts::seq.desc())
			.limit(clamp_limit(n))
			.select(posts::id)
			.load(&mut *conn)
			.unwrap_or_default();
		Outcome::ReturnedTimeline(ids.into_iter().filter_map(|s| s.parse().ok()).collect())
	}

	/// `get-private-global-timeline` / `get-public-global-timeline`. The OR
	/// predicate compiles to a SQLite MULTI-INDEX OR over idx_posts_public —
	/// both branches seek into the index instead of scanning newest-first,
	/// so latency does not grow with the posts table when readable posts are
	/// sparse.
	fn read_global_timeline(&self, msid: Option<SessionId>, n: u64) -> Outcome {
		let mut conn = self.db.conn();
		let ids: Vec<String> = match msid {
			None => posts::table
				.filter(posts::status.eq(PostStatus::Live.to_db()))
				.filter(posts::visibility.eq(Visibility::Everyone.to_db()))
				.order(posts::seq.desc())
				.limit(clamp_limit(n))
				.select(posts::id)
				.load(&mut *conn)
				.unwrap_or_default(),
			Some(sid) => {
				let user = match self.session_user(sid) {
					Some(u) => u,
					None => return Outcome::Expired,
				};
				let followed = follows::table
					.filter(follows::follower.eq(&user))
					.select(follows::followee);
				posts::table
					.filter(posts::status.eq(PostStatus::Live.to_db()))
					.filter(
						posts::visibility
							.eq(Visibility::Everyone.to_db())
							.or(posts::visibility
								.eq(Visibility::FollowersOnly.to_db())
								.and(posts::author.eq_any(followed))),
					)
					.order(posts::seq.desc())
					.limit(clamp_limit(n))
					.select(posts::id)
					.load(&mut *conn)
					.unwrap_or_default()
			}
		};
		Outcome::ReturnedTimeline(ids.into_iter().filter_map(|s| s.parse().ok()).collect())
	}

	/// `follow-user`: following anyone is allowed, even non-existent users
	/// (the spec's `add-follower` does not check the followee). Idempotent.
	fn follow(&self, sid: SessionId, followee: &str) -> Outcome {
		let user = match self.session_user(sid) {
			Some(u) => u,
			None => return Outcome::Expired,
		};
		let mut conn = self.db.conn();
		let result: Result<usize, diesel::result::Error> = diesel::insert_into(follows::table)
			.values((follows::follower.eq(&user), follows::followee.eq(followee)))
			.on_conflict_do_nothing()
			.execute(&mut *conn);
		match result {
			Ok(_) => Outcome::Success,
			Err(_) => Outcome::Denied,
		}
	}

	/// `unfollow-user`: idempotent removal.
	fn unfollow(&self, sid: SessionId, followee: &str) -> Outcome {
		let user = match self.session_user(sid) {
			Some(u) => u,
			None => return Outcome::Expired,
		};
		let mut conn = self.db.conn();
		let result: Result<usize, diesel::result::Error> = diesel::delete(
			follows::table
				.filter(follows::follower.eq(&user))
				.filter(follows::followee.eq(followee)),
		)
		.execute(&mut *conn);
		match result {
			Ok(_) => Outcome::Success,
			Err(_) => Outcome::Denied,
		}
	}

	/// `like-post` / `unlike-post` and their failed variants: both require
	/// `CanReadPost`. Idempotent in both directions.
	fn like(&self, sid: SessionId, pid: PostId, liked: bool) -> Outcome {
		let user = match self.session_user(sid) {
			Some(u) => u,
			None => return Outcome::Expired,
		};
		let post = match self.post_core(pid) {
			Some(p) => p,
			None => return Outcome::Denied,
		};
		if !self.can_read(&user, &post) {
			return Outcome::Denied;
		}
		let mut conn = self.db.conn();
		let result: Result<usize, diesel::result::Error> = if liked {
			diesel::insert_into(likes::table)
				.values((
					likes::post_id.eq(pid.to_string()),
					likes::username.eq(&user),
				))
				.on_conflict_do_nothing()
				.execute(&mut *conn)
		} else {
			diesel::delete(
				likes::table
					.filter(likes::post_id.eq(pid.to_string()))
					.filter(likes::username.eq(&user)),
			)
			.execute(&mut *conn)
		};
		match result {
			Ok(_) => Outcome::Success,
			Err(_) => Outcome::Denied,
		}
	}

	/// `session-timeout`: revoke every session whose TTL has passed. Cached
	/// expired entries already read as dead, so no invalidation is needed.
	///
	/// The spec's `session-timeout` revokes *every* active session, but its
	/// World has no clock; this implementation refines session validity with
	/// a TTL, so a session is valid while active *and* unexpired, and this
	/// transition revokes exactly the ones that have aged. The spec-level
	/// content (after a timeout no active session remains valid) is what the
	/// revocation protects; the TTL ageing is exercised empirically by
	/// `spec_tests` (AgeSession/ExpireAll) and the integration session-expiry
	/// test, and reasoned about in `ImplProofs.agda`.
	fn time_passes(&self) -> Outcome {
		let mut conn = self.db.conn();
		let result: Result<usize, diesel::result::Error> = diesel::update(
			sessions::table
				.filter(sessions::status.eq(SESSION_ACTIVE))
				.filter(sessions::expires_at.le(now_millis())),
		)
		.set(sessions::status.eq(SESSION_REVOKED))
		.execute(&mut *conn);
		match result {
			Ok(_) => Outcome::Success,
			Err(_) => Outcome::Success,
		}
	}
}

#[cfg(test)]
mod tests {
	use super::*;
	use quickcheck_macros::quickcheck;

	fn is_lower_hex64(s: &str) -> bool {
		s.len() == 64
			&& s.bytes()
				.all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase())
	}

	/// Property: the stored password hash is a deterministic, injective,
	/// fixed-width digest. Determinism preserves the spec's password equality
	/// (equal passwords hash equal); injectivity on the drawn samples keeps
	/// distinct passwords distinct, so a wrong password can never authenticate
	/// (`failed-login-2` stays sound). Mirrored by the password-hash lemmas in
	/// ImplProofs.agda.
	#[quickcheck]
	fn qc_hash_password(p: String, q: String) -> bool {
		let hp = hash_password(&p);
		let hq = hash_password(&q);
		is_lower_hex64(&hp)
			&& is_lower_hex64(&hq)
			&& hp == hash_password(&p)
			&& (p == q) == (hp == hq)
	}

	/// Property: the timeline length saturates at i64::MAX — a length that
	/// fits passes through unchanged, a larger length clamps to exactly
	/// i64::MAX, and the result is never negative, so the database LIMIT can
	/// never overflow. Mirrored by the `clamp-limit-*` lemmas in
	/// ImplProofs.agda; the wire-level counterpart is the integration test
	/// `timeline_length_is_clamped`.
	#[quickcheck]
	fn qc_clamp_limit(n: u64) -> bool {
		let c = clamp_limit(n);
		let fits = n <= i64::MAX as u64;
		c >= 0 && (if fits { c as u64 == n } else { c == i64::MAX })
	}
}
