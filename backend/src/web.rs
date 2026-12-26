//! Rocket bootstrap: managed persistent SQLite state, reentrant startup, and
//! a request guard that hands handlers the database connection.
//!
//! Spec anchors (`spec/Twitter.agda`, `spec/Interface.agda`): the bootstrap
//! adds no new spec invariants. Its job is to make the persistent `World`
//! (stored in SQLite — see [`crate::schema`] for the entity mapping) available
//! to request handlers as Rocket *managed state*, and to do so **reentrantly**:
//! starting from an existing database must succeed and preserve the stored
//! `World` (the embedded migrations are idempotent, so re-running them is the
//! identity on stored data — `ImplProofs.migration-preserves-post-invariants`).
//! Persist-before-serving (a write is durable before the response goes out) is
//! what lets a later task wire the spec's `Step` transitions over HTTP.
//!
//! Wiring: `main.rs` (the binary) calls [`bootstrap`] before `rocket::build()`,
//! [`manage`](rocket::Rocket::manage)s the result, and mounts routes; routes
//! take a [`Db`] guard to reach the connection — or a [`DbRef`] guard (which
//! locks in the handler) when the route reads a request body, since a [`Db`]
//! lock cannot be held across the body-read await (see [`DbRef`]'s docs).
//!
//! Note: the task plan mentions a Rocket *rosette*, but `rocket` 0.5.2 (the
//! pinned version) has no `Rosette` type. The equivalent is a request guard
//! that pulls the managed [`ManagedDb`] state from `request.rocket()` and locks
//! it for the duration of the request (the plan's own fallback: "have the
//! rosette yield the guard by value via `&'r Mutex<SqliteConnection>` locking
//! inside `FromRequest`").

use std::ops::{Deref, DerefMut};
use std::path::Path;
use std::sync::{LockResult, Mutex, MutexGuard};

use diesel::prelude::*;
use diesel::sqlite::SqliteConnection;
use rocket::request::{FromRequest, Outcome, Request};

use crate::db::establish;

/// The managed database state: the single persistent SQLite connection from
/// [`crate::db::establish`], serialized by a mutex. SQLite is single-writer and
/// `establish` enables WAL, so a mutex (rather than a pool) is the conservative
/// choice; all requests serialize on the lock. `Mutex<SqliteConnection>` is
/// `Send + Sync + 'static` (`SqliteConnection` is `Send`), satisfying Rocket's
/// [`manage`](rocket::Rocket::manage) bounds.
pub type ManagedDb = Mutex<SqliteConnection>;

/// Opens (creating it if necessary) the persistent database at `path`, enables
/// foreign keys + WAL, runs any pending embedded migrations, and wraps the
/// connection in the [`ManagedDb`] mutex state that the server manages.
///
/// Reentrant: calling this on an existing database succeeds and preserves the
/// stored data (migrations are idempotent), so the program can start from an
/// existing database. The caller is expected to `manage` the result (see
/// `main.rs`: `bootstrap` before `rocket::build()`).
pub fn bootstrap(path: &Path) -> QueryResult<ManagedDb> {
	Ok(Mutex::new(establish(path)?))
}

/// A request guard giving a handler exclusive access to the managed
/// [`SqliteConnection`] for the duration of the request. Rocket constructs it
/// via [`FromRequest`], which locks the managed [`ManagedDb`] state; the guard
/// derefs to `SqliteConnection`, so handlers write naturally
/// (`posts::table.filter(..).get_result(&mut db)`).
pub struct Db<'r>(MutexGuard<'r, SqliteConnection>);

impl<'r> Deref for Db<'r> {
	type Target = SqliteConnection;

	fn deref(&self) -> &Self::Target {
		&self.0
	}
}

impl<'r> DerefMut for Db<'r> {
	fn deref_mut(&mut self) -> &mut Self::Target {
		&mut self.0
	}
}

#[rocket::async_trait]
impl<'r> FromRequest<'r> for Db<'r> {
	type Error = ();

	async fn from_request(request: &'r Request<'_>) -> Outcome<Self, Self::Error> {
		// The managed state outlives the request (`'static`), and `request` is
		// borrowed for `'r`, so the guard's lifetime lines up with the request
		// scope: one request at a time holds the connection.
		let Some(db) = request.rocket().state::<ManagedDb>() else {
			return Outcome::Error((rocket::http::Status::InternalServerError, ()));
		};
		match db.lock() {
			Ok(guard) => Outcome::Success(Db(guard)),
			// A poisoned lock means an earlier request panicked while holding
			// the connection; fail the request rather than serve stale state.
			Err(_) => Outcome::Error((rocket::http::Status::InternalServerError, ())),
		}
	}
}

/// A request guard giving a handler a shared reference to the managed
/// [`ManagedDb`] **without** taking the lock.
///
/// [`Db`] gives exclusive access for the duration of the request, but Rocket
/// 0.5 resolves a route's request guards *before* its data guard (the request
/// body — `rocket_codegen`'s `monomorphized_function` emits the request-guard
/// resolutions first), and the route future must be `Send`: a [`Db`] lock is a
/// `MutexGuard`, which is not `Send`, so holding it across the body-read
/// `await` makes the future non-`Send` and any route combining a [`Db`] guard
/// with a body data guard fails to compile. Routes that read a body — e.g.
/// [`crate::api::post_tweet`] — therefore take this guard and lock inside the
/// (synchronous) handler, right before the database work; this also keeps the
/// lock held for the minimum time.
pub struct DbRef<'r>(&'r ManagedDb);

impl<'r> DbRef<'r> {
	/// Locks the managed connection for as long as the returned guard is
	/// alive. Like [`Db`]'s guard, a poisoned lock (an earlier request panicked
	/// while holding the connection) is the handler's problem to deal with.
	pub fn lock(&self) -> LockResult<MutexGuard<'_, SqliteConnection>> {
		self.0.lock()
	}
}

#[rocket::async_trait]
impl<'r> FromRequest<'r> for DbRef<'r> {
	type Error = ();

	async fn from_request(request: &'r Request<'_>) -> Outcome<Self, Self::Error> {
		// Same lifetime reasoning as [`Db::from_request`]: the managed state
		// outlives the request, so the reference lines up with the request
		// scope. This guard only hands out the reference — no lock is taken
		// here, so the guard is `Send` and safe across later awaits.
		let Some(db) = request.rocket().state::<ManagedDb>() else {
			return Outcome::Error((rocket::http::Status::InternalServerError, ()));
		};
		Outcome::Success(DbRef(db))
	}
}

#[cfg(test)]
mod tests {
	use std::sync::Mutex;

	use diesel::prelude::*;

	use super::{ManagedDb, bootstrap};
	use crate::db::establish;
	use crate::schema::{posts, sessions};

	/// A fresh, unique database path per invocation (pid + counter), so
	/// re-running the suite in the same session never collides with a leftover
	/// database: two of these tests seed via `establish` *before* the stub
	/// panics, and a fixed path would make the second run fail for the wrong
	/// reason (count == 2 ≠ 1).
	fn temp_db(name: &str) -> std::path::PathBuf {
		use std::sync::atomic::{AtomicU64, Ordering};
		static COUNTER: AtomicU64 = AtomicU64::new(0);
		let n = COUNTER.fetch_add(1, Ordering::SeqCst);
		let dir = std::env::temp_dir().join(format!(
			"formal-twitter-web-{name}-{}-{n}",
			std::process::id()
		));
		std::fs::create_dir_all(&dir).expect("create temp dir");
		dir.join("test.db")
	}

	/// Removes the test's temp directory when dropped — also on panic, so a
	/// failing stub run leaves no residue that could affect a later run.
	/// Declared before the test's connections so it drops last (the database
	/// files are closed first).
	struct TempDir(std::path::PathBuf);

	impl Drop for TempDir {
		fn drop(&mut self) {
			if let Some(dir) = self.0.parent() {
				let _ = std::fs::remove_dir_all(dir);
			}
		}
	}

	fn cleanup(db_path: &std::path::Path) -> TempDir {
		TempDir(db_path.to_path_buf())
	}

	fn seed_one_post(conn: &mut SqliteConnection) {
		diesel::sql_query(
			"INSERT INTO posts (author, text, visibility, status) \
			 VALUES ('a', 't', 'everyone', 'live')",
		)
		.execute(conn)
		.expect("seed post");
	}

	/// The bootstrap opens a fresh persistent database and the managed
	/// connection is a working, migrated SQLite database (the `posts` table
	/// from the embedded migrations exists and accepts a row).
	///
	/// Spec content: none new — the bootstrap only exposes the persistent
	/// `World`; the stored-data invariants are `World.only-valid-posts` /
	/// `World.no-duplicate-posts` / `World.only-valid-replies`, preserved by
	/// `ImplProofs.migration-preserves-post-invariants`.
	#[test]
	fn bootstrap_creates_persistent_db() {
		let path = temp_db("fresh");
		let _cleanup = cleanup(&path);
		let managed = bootstrap(&path).expect("bootstrap a fresh database");
		let mut conn = managed.lock().expect("lock managed connection");
		seed_one_post(&mut conn);
		let count: i64 = posts::table
			.count()
			.get_result(&mut *conn)
			.expect("count posts");
		assert_eq!(count, 1);
	}

	/// Reentrant startup: bootstrapping from an existing database succeeds and
	/// preserves the stored data (embedded migrations are idempotent).
	///
	/// Spec content: `ImplProofs.migration-preserves-post-invariants` — a
	/// data-preserving startup leaves the stored `World` (and its invariants)
	/// unchanged.
	#[test]
	fn bootstrap_is_reentrant_on_existing_db() {
		let path = temp_db("reentrant");
		let _cleanup = cleanup(&path);
		{
			let mut conn = establish(&path).expect("establish");
			seed_one_post(&mut conn);
		}
		let managed: ManagedDb =
			bootstrap(&path).expect("bootstrap from an existing database must succeed");
		let mut conn = managed.lock().expect("lock managed connection");
		let count: i64 = posts::table
			.count()
			.get_result(&mut *conn)
			.expect("count posts");
		assert_eq!(count, 1, "data must survive a reentrant startup");
	}

	/// The `Db` request guard gives a handler exclusive access to the managed
	/// connection: a route that reads through the guard sees the stored rows.
	///
	/// Spec content: the guard is the handler's window onto the persistent
	/// `World` (`World.post-at` etc.); it must expose exactly the stored state.
	#[test]
	fn db_guard_provides_db_access() {
		use rocket::local::blocking::Client;

		#[rocket::get("/count")]
		fn count(mut db: super::Db<'_>) -> String {
			let n: i64 = posts::table
				.count()
				.get_result(&mut *db)
				.expect("count posts");
			n.to_string()
		}

		let path = temp_db("guard");
		let _cleanup = cleanup(&path);
		let mut conn = establish(&path).expect("establish");
		seed_one_post(&mut conn);
		let rocket = rocket::build()
			.manage(Mutex::new(conn))
			.mount("/", rocket::routes![count]);
		let client = Client::tracked(rocket).expect("valid rocket instance");
		let resp = client.get("/count").dispatch();
		assert_eq!(resp.into_string(), Some("1".to_string()));
	}

	/// Persist-before-serving at the request level: two sequential requests
	/// share the managed database, and a write through the guard in the first
	/// request is visible in the second — the response only goes out after the
	/// row is committed, so the stored `World` is what later requests serve.
	/// A second Rocket instance built on the same database file reads the row
	/// back, confirming the write was durable (and that startup is reentrant).
	///
	/// Spec content: the stored world is the served world — a created post is
	/// present at its pid before the response is emitted
	/// (`ImplProofs.published-tweet-fields` fixes the fields of the stored
	/// post), and a reentrant startup preserves the stored `World`
	/// (`ImplProofs.migration-preserves-post-invariants`).
	#[test]
	fn db_guard_write_is_persisted_and_visible_across_requests() {
		use rocket::local::blocking::Client;

		#[rocket::get("/seed")]
		fn seed(mut db: super::Db<'_>) -> String {
			diesel::sql_query(
				"INSERT INTO posts (author, text, visibility, status) \
				 VALUES ('a', 't', 'everyone', 'live')",
			)
			.execute(&mut *db)
			.expect("seed post");
			"ok".to_string()
		}

		#[rocket::get("/count")]
		fn count(mut db: super::Db<'_>) -> String {
			let n: i64 = posts::table
				.count()
				.get_result(&mut *db)
				.expect("count posts");
			n.to_string()
		}

		let path = temp_db("guard-persist");
		let _cleanup = cleanup(&path);
		let rocket = rocket::build()
			.manage(Mutex::new(establish(&path).expect("establish")))
			.mount("/", rocket::routes![seed, count]);
		let client = Client::tracked(rocket).expect("valid rocket instance");

		// First request: write through the guard.
		assert_eq!(
			client.get("/seed").dispatch().into_string(),
			Some("ok".to_string())
		);
		// Second request: the write is visible (persist-before-serving).
		assert_eq!(
			client.get("/count").dispatch().into_string(),
			Some("1".to_string())
		);

		// A second Rocket instance on the same database file serves the same
		// stored state: the row written through the first instance's guard is
		// still there.
		let rocket2 = rocket::build()
			.manage(Mutex::new(
				establish(&path).expect("establish second instance"),
			))
			.mount("/", rocket::routes![count]);
		let client2 = Client::tracked(rocket2).expect("valid rocket instance");
		assert_eq!(
			client2.get("/count").dispatch().into_string(),
			Some("1".to_string())
		);
	}

	/// Persist-before-serving across a restart, observed through the request
	/// guard: a post published on one server instance — committed by `publish`
	/// before the response that reports it is served — is *served* by a second
	/// instance bootstrapped reentrantly from the same database file (the guard
	/// sees the row, and the derived `newest-first` still heads with its pid).
	///
	/// Spec content: `ImplProofs.published-post-survives-restart` — the post
	/// `Step.successful-post` stored is present in the restarted world
	/// (`World.post-at after' pid ≢ nothing`, `pid ∈ World.newest-first after'`)
	/// with the `new-post` fields.
	#[test]
	fn published_post_is_served_after_reentrant_bootstrap() {
		use rocket::local::blocking::Client;

		use crate::posts::{PostStatus, PublishOutcome, publish};
		use crate::sessions::SessionStatus;
		use crate::users::register;

		#[rocket::get("/served/<pid>")]
		fn served(mut db: super::Db<'_>, pid: i64) -> String {
			let stored: i64 = posts::table
				.filter(posts::id.eq(pid))
				.count()
				.get_result(&mut *db)
				.expect("count the post");
			let head: Option<i64> = posts::table
				.select(posts::id)
				.order(posts::id.desc())
				.first::<i64>(&mut *db)
				.optional()
				.expect("newest-first head");
			format!("{stored}:{head:?}")
		}

		let path = temp_db("reentrant-served");
		let _cleanup = cleanup(&path);
		let pid = {
			let managed = bootstrap(&path).expect("first bootstrap");
			let mut conn = managed.lock().expect("lock managed connection");
			register(&mut conn, "alice", "secret").expect("register");
			diesel::insert_into(sessions::table)
				.values((
					sessions::id.eq(1),
					sessions::username.eq("alice"),
					sessions::status.eq(SessionStatus::Active),
				))
				.execute(&mut *conn)
				.expect("seed session");
			let PublishOutcome::Created { pid } = publish(&mut conn, 1, "served").expect("publish")
			else {
				panic!("a valid session must create a post");
			};
			pid
		};

		// Reentrant startup on the same file: the served post is in the world
		// the new instance hands to its handlers.
		let rocket = rocket::build()
			.manage(bootstrap(&path).expect("bootstrap from an existing database"))
			.mount("/", rocket::routes![served]);
		let client = Client::tracked(rocket).expect("valid rocket instance");
		let body = client
			.get(format!("/served/{pid}"))
			.dispatch()
			.into_string()
			.expect("response body");
		assert_eq!(
			body,
			format!("1:Some({pid})"),
			"the post written before serving must be served after a reentrant bootstrap"
		);

		// Sanity: the stored row is a `new-post` (`published-tweet-fields`).
		let mut conn = establish(&path).expect("establish after the restart");
		let post = posts::table
			.filter(posts::id.eq(pid))
			.first::<crate::posts::Post>(&mut conn)
			.optional()
			.expect("load post");
		assert_eq!(post.as_ref().map(|p| p.author.as_str()), Some("alice"));
		assert_eq!(post.map(|p| p.status), Some(PostStatus::Live));
	}
}
