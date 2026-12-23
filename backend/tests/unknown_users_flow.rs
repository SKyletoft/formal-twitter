//! Network integration tests for unknown users over the wire: duplicate
//! `signup` handling and `follow-user` / `unfollow-user` targeting names that
//! do not exist, against a persistent database file.
//!
//! Every request goes out on the local Rocket client as the spec's
//! `to-request` (`Interface.agda:52`) body — the endpoint's lines joined by
//! `unlines-crlf` — and comes back as the JSON of the [`Outcome`] the
//! `Step` constructor `spec/Twitter.agda` prescribes. The flow runs over a
//! database *file* that is opened, migrated and served by one server
//! instance, closed, and reopened by another: the account rows a duplicate
//! `signup` runs into, the follow edges, the sessions and the `AUTOINCREMENT`
//! counters a flow leaves behind must live in the file, not in the
//! connection.
//!
//! # What is wired here, and why
//!
//! `server::rocket()` mounts the thirteen routes but answers the *parsed
//! command* only — executing it against the database is a separate task
//! (`src/server.rs:28-30`). This crate therefore mounts the same routes over
//! the same production pieces, with the execution stage the wired server
//! will get: [`server::rebuild`] rebuilds the raw request, the production
//! [`parse_action`] decodes it, `Command::from` applies `from-input`
//! (`Interface.agda:346`), and the production [`step::step`] runs the
//! command on a `Mutex<SqliteConnection>` opened from the file. Nothing here
//! reimplements parsing or stepping. The answer on the wire is the spec's
//! own: [`wire_of`] is the `to-output ∘ to-response` equation of
//! `Interface.agda`, and [`Wire`] answers with it. The route table and the
//! parse-error mapping are mirrored from `server.rs`; the parity test
//! `the_mirrored_routes_are_the_production_routes` pins them against the
//! production `server::rocket()`, so the mirror cannot drift from it.
//!
//! # The three unknown-user behaviours
//!
//! * A duplicate `signup` answers `signup-failed` — 400 with the error body
//!   `to-response` prescribes — and stores nothing (`failed-create-account`,
//!   `spec/Twitter.agda:485`): the original password survives, the world the
//!   duplicate saw is the world that stays, and the `AUTOINCREMENT` counters
//!   are not consumed, so the next session and the next post carry the ids
//!   the counter would have handed out anyway.
//! * A `follow-user` of an unregistered name answers `denied` — a
//!   **documented deviation**: the schema's foreign keys require the followee
//!   registered while the spec's `follow-user` has no existence premise
//!   (`src/step.rs:456-459`, proof `t-follow-deviation`). The tests below
//!   assert the implementation's wire behaviour and cite the deviation, not
//!   the spec's premise-free success.
//! * An `unfollow-user` of a never-registered name answers `ok` and is inert:
//!   `remove-follower` is total, the `DELETE` matches no row and has no
//!   foreign key to violate (only `INSERT` does).
//!
//! And the precedence between the two failures: `failed-access` decides
//! first, so a `follow` of an unregistered name over an expired or revoked
//! session answers `expired` (401), not the deviation's `denied` (403).
//!
//! # Proofs
//!
//! The wire half of the pipeline is `backend/ImplProofs.agda` section 10:
//! `wd-signup`, `wd-login`, `wd-logout`, `wd-follow`, `wd-unfollow` and
//! `wd-post-tweet` decode the bodies to `register`, `authenticate`,
//! `revoke-token`, `follow`, `unfollow` and `publish`. The step half is
//! section 8: `t-register-fresh`, `t-register-duplicate`, `t-login-success`,
//! `t-login-failed`, `t-logout`, `t-follow`, `t-follow-deviation`,
//! `t-unfollow`, `t-access-inert` (the `tc-follow` branch — no followee
//! premise, so it covers the unknown-name-over-expired combination) and
//! `t-publish-post`. The sequence-level facts are section 14 — the flow's
//! six endpoints are six of the seven constructors of `WFFollow`, so its
//! sequence is `wff-seq` and `wf-follow-unregistered-inert`,
//! `wf-follow-expired-inert`, `wf-unfollow-expired-inert`, `wf-follow-success`
//! and `wf-unfollow-success` apply verbatim — plus section 18, which states
//! what this flow adds: `wff-signup-failed-inert` (the duplicate signup's
//! inertness over this flow's sequence, counters included) and the freshness
//! preservation lemmas (`wf-fresh-follow-sess`, `wf-fresh-unfollow-sess`,
//! `wf-fresh-publish-sess`, `wf-fresh-revoke-pid`,
//! `wf-fresh-unfollow-pid`, composed into `wf-fresh-wff` and
//! `wf-fresh-pid-wff`) that carry the two id invariants across every step of
//! the flow — the proof of the "the issued id was unused before the step"
//! check below, together with section 11's `wf-fresh` lemmas and section
//! 12's `wf-fresh-pid` ones. The edge set's deduplication is section 5
//! (`prop_duplicate_inserts_are_deduplicated`, `uniq-dedup-on`). The restart
//! checks are transport contracts of the reentrancy the loop requires
//! (`boot-dbⁿ-idem`, `boot-preserves-data` in section 1), not spec `∀`s.
//!
//! Session and post ids start at one: `AUTOINCREMENT` counts from one, so
//! the model's `next_sid`/`next_pid` mirror the stored ids one for one.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, OnceLock};

use diesel::QueryableByName;
use diesel::prelude::*;
use diesel::sql_query;
use diesel::sql_types::{Integer, Nullable, Text};
use diesel::sqlite::SqliteConnection;
use quickcheck::{Arbitrary, Gen, quickcheck};
use rocket::data::{Data, ToByteUnit};
use rocket::http::{Header, Status};
use rocket::local::asynchronous::Client;
use rocket::request::Request;
use rocket::response::{Responder, Response};
use rocket::serde::json::Json;
use rocket::serde::json::{Value, serde_json};
use rocket::{Build, Rocket, State, routes};

use formal_twitter::db::connect;
use formal_twitter::request::{Action, LoginToken, ParseError, parse_action};
use formal_twitter::server::{self, ApiError, Raw};
use formal_twitter::step::{self, Command, Outcome};

/// The spec's postulated `unlines-crlf`, mirrored: a CRLF after every line.
fn unlines_crlf(lines: &[String]) -> String {
	let mut s = String::new();
	for line in lines {
		s.push_str(line);
		s.push_str("\r\n");
	}
	s
}

/// The body lines per endpoint, exactly the lists `to-request` of
/// `Interface.agda:52` joins (the mirror in `tests/server.rs`): the flow
/// posts the auth endpoints, the two follow endpoints under test and
/// `post-tweet` — the last one only to observe the post counter a duplicate
/// `signup` must not consume.
fn body_lines(a: &Action) -> (&'static str, Vec<String>) {
	let n = |x: i32| x.to_string();
	match a {
		Action::Follow(LoginToken(tk), u) => ("follow-user", vec![n(*tk), u.clone()]),
		Action::Unfollow(LoginToken(tk), u) => ("unfollow-user", vec![n(*tk), u.clone()]),
		Action::PostTweet(LoginToken(tk), txt) => ("post-tweet", vec![n(*tk), txt.clone()]),
		Action::Signup(u, p) => ("signup", vec![u.clone(), p.clone()]),
		Action::Login(u, p) => ("login", vec![u.clone(), p.clone()]),
		Action::Logout(LoginToken(tk)) => ("logout", vec![n(*tk)]),
		Action::PostReply(..)
		| Action::DeleteTweet(..)
		| Action::Like(..)
		| Action::Unlike(..)
		| Action::GetTweet(..)
		| Action::GlobalTimeline(..)
		| Action::PrivateTimeline(..) => panic!("the unknown-users flow posts none of these: {a:?}"),
	}
}

/// A database file that removes itself (and its WAL sidecars) on drop.
/// Integration tests are separate crates and cannot see the crate's
/// `#[cfg(test)]` `testutil::TempDb`, so this is a deliberate copy.
struct TempDb {
	path: PathBuf,
}

impl TempDb {
	fn new(tag: &str) -> Self {
		static COUNTER: AtomicUsize = AtomicUsize::new(0);
		let n = COUNTER.fetch_add(1, Ordering::SeqCst);
		let path = std::env::temp_dir().join(format!(
			"formal-twitter-{tag}-{}-{n}.sqlite3",
			std::process::id()
		));
		let _ = std::fs::remove_file(&path);
		Self { path }
	}
}

impl Drop for TempDb {
	fn drop(&mut self) {
		let _ = std::fs::remove_file(&self.path);
		let _ = std::fs::remove_file(with_suffix(&self.path, "-wal"));
		let _ = std::fs::remove_file(with_suffix(&self.path, "-shm"));
	}
}

fn with_suffix(path: &Path, suffix: &str) -> PathBuf {
	let mut s = path.as_os_str().to_os_string();
	s.push(suffix);
	PathBuf::from(s)
}

// ---------------------------------------------------------------------------
// The server under test: the unknown-users flow's routes, executing on a file
// ---------------------------------------------------------------------------

/// The status and JSON body `to-output ∘ to-response` of `Interface.agda`
/// prescribes for an [`Outcome`]: `success` is `ok` (200 and no body at
/// all), the failures answer the error bodies of `to-response` under their
/// own status — `signup-failed` a 400, `denied` a 403, `expired` a 401 — and
/// the issued session and the created post answer the JSON objects
/// `to-response` spells out, the ids as quoted strings.
fn wire_of(outcome: &Outcome) -> (Status, Option<Value>) {
	match outcome {
		Outcome::Success => (Status::Ok, None),
		Outcome::Denied => (
			Status::Forbidden,
			Some(serde_json::json!({ "error": "access_denied" })),
		),
		Outcome::Expired => (
			Status::Unauthorized,
			Some(serde_json::json!({ "error": "session_expired" })),
		),
		Outcome::LoginFailed => (
			Status::Unauthorized,
			Some(serde_json::json!({ "error": "login_failed" })),
		),
		Outcome::SignupFailed => (
			Status::BadRequest,
			Some(serde_json::json!({ "error": "signup_failed" })),
		),
		Outcome::IssuedSession(sid) => (
			Status::Ok,
			Some(serde_json::json!({ "session_token": sid.to_string() })),
		),
		Outcome::ReturnedTimeline(xs) => (Status::Ok, Some(serde_json::json!({ "timeline": xs }))),
		Outcome::CreatedPost(pid) => (
			Status::Ok,
			Some(serde_json::json!({ "tweet_id": pid.to_string() })),
		),
		Outcome::ReturnedPost {
			author,
			text,
			likes,
			replies,
		} => (
			Status::Ok,
			Some(serde_json::json!({
				"username": author,
				"text": text,
				"likes": likes,
				"replies": replies,
			})),
		),
	}
}

/// The responder that answers with the wire contract: the status and the
/// JSON body [`wire_of`] prescribes, or no body at all for `ok`.
struct Wire {
	status: Status,
	body: Option<Value>,
}

impl<'r> Responder<'r, 'static> for Wire {
	fn respond_to(self, req: &'r Request<'_>) -> rocket::response::Result<'static> {
		match self.body {
			None => Response::build().status(self.status).ok(),
			Some(body) => (self.status, Json(body)).respond_to(req),
		}
	}
}

/// The status and JSON body a [`ParseError`] maps to, mirroring
/// `server.rs`: an unknown route is a 404, every other rejection a 400.
fn parse_error_response(e: ParseError) -> (Status, Json<ApiError>) {
	let (status, error, message) = match e {
		ParseError::BadRoute => (
			Status::NotFound,
			"BadRoute",
			"the route or method is not one of the thirteen API endpoints",
		),
		ParseError::MissingContentLength => (
			Status::BadRequest,
			"MissingContentLength",
			"the request has no Content-Length header",
		),
		ParseError::BadContentLength => (
			Status::BadRequest,
			"BadContentLength",
			"the body does not match the advertised Content-Length",
		),
		ParseError::TruncatedBody => (
			Status::BadRequest,
			"TruncatedBody",
			"the request ends before the advertised body",
		),
		ParseError::WrongFieldCount => (
			Status::BadRequest,
			"WrongFieldCount",
			"the body does not have the field count the endpoint expects",
		),
		ParseError::BadNumber => (
			Status::BadRequest,
			"BadNumber",
			"a numeric field is not a canonical decimal within the i32 bound",
		),
	};
	(status, Json(ApiError { error, message }))
}

/// One request: rebuild the raw text, parse it, run the command on the
/// database, and answer with the wire the outcome maps to. The connection is
/// locked for the synchronous step only — never across an `await`.
async fn execute(
	raw: Raw<'_>,
	data: Data<'_>,
	conn: &State<Arc<Mutex<SqliteConnection>>>,
) -> Result<Wire, (Status, Json<ApiError>)> {
	let req = raw.0;
	let uri = req.uri();
	let target = match uri.query() {
		Some(query) => format!("{}?{}", uri.path().as_str(), query.as_str()),
		None => uri.path().as_str().to_string(),
	};
	let body = match data.open(1.mebibytes()).into_string().await {
		Ok(capped) if capped.is_complete() => capped.into_inner(),
		Ok(_) => {
			return Err((
				Status::PayloadTooLarge,
				Json(ApiError {
					error: "BodyTooLarge",
					message: "the request body exceeds the accepted limit",
				}),
			));
		}
		Err(_) => {
			return Err((
				Status::BadRequest,
				Json(ApiError {
					error: "InvalidBody",
					message: "the request body is not valid UTF-8",
				}),
			));
		}
	};
	let request = server::rebuild(req.method(), &target, req.headers(), &body);
	let action = match parse_action(&request) {
		Ok(action) => action,
		Err(e) => return Err(parse_error_response(e)),
	};
	let outcome = {
		let mut conn = conn.lock().unwrap_or_else(|e| e.into_inner());
		match step::step(&mut conn, Command::from(action)) {
			Ok(outcome) => outcome,
			Err(e) => {
				eprintln!("the step failed: {e}");
				return Err((
					Status::InternalServerError,
					Json(ApiError {
						error: "StepFailed",
						message: "the database rejected the step",
					}),
				));
			}
		}
	};
	let (status, body) = wire_of(&outcome);
	Ok(Wire { status, body })
}

macro_rules! api_route {
	($name:ident, $route:literal) => {
		#[rocket::post($route, data = "<data>")]
		async fn $name(
			raw: Raw<'_>,
			data: Data<'_>,
			conn: &State<Arc<Mutex<SqliteConnection>>>,
		) -> Result<Wire, (Status, Json<ApiError>)> {
			execute(raw, data, conn).await
		}
	};
}

api_route!(signup, "/api/signup");
api_route!(login, "/api/login");
api_route!(logout, "/api/logout");
api_route!(follow_user, "/api/follow-user");
api_route!(unfollow_user, "/api/unfollow-user");
api_route!(post_tweet, "/api/post-tweet");

/// The endpoints the flow needs: the three auth endpoints to establish
/// accounts and sessions (and to revoke one — the expired half of the
/// precedence check), the two follow endpoints under test, and `post-tweet`
/// to observe the post counter a duplicate `signup` must not consume.
fn unknown_users_app() -> Rocket<Build> {
	rocket::build().mount(
		"/",
		routes![
			signup,
			login,
			logout,
			follow_user,
			unfollow_user,
			post_tweet
		],
	)
}

// ---------------------------------------------------------------------------
// The stored state, and the model of the spec it is compared against
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq, Eq)]
struct Stored {
	/// `accounts`: username → (password, `default-visibility`).
	accounts: BTreeMap<String, (String, i32)>,
	/// `sessions`: id → (username, revoked).
	sessions: BTreeMap<i32, (String, bool)>,
	/// `posts`: id → the stored post.
	posts: BTreeMap<i32, UPost>,
	/// `follows`: the stored (follower, followee) edges.
	follows: BTreeSet<(String, String)>,
	/// `likes`: post id → the stored likers (the flow never likes, so this
	/// stays empty — the comparison pins that too).
	likes: BTreeMap<i32, BTreeSet<String>>,
	/// `timelines`: post id → its `seq` (one entry per stored post).
	timelines: BTreeMap<i32, i32>,
}

/// A stored post: `posts.author`, `posts.text`, `posts.visibility` (0
/// `everyone`, 1 `followers-only`), `posts.status` (0 `live`, 1 `deleted`)
/// and `posts.parent`.
#[derive(Clone, Debug, PartialEq, Eq)]
struct UPost {
	author: String,
	text: String,
	visibility: i32,
	status: i32,
	parent: Option<i32>,
}

#[derive(QueryableByName)]
struct AccRow {
	#[diesel(sql_type = Text)]
	username: String,
	#[diesel(sql_type = Text)]
	password: String,
	#[diesel(sql_type = Integer)]
	default_visibility: i32,
}

#[derive(QueryableByName)]
struct SessRow {
	#[diesel(sql_type = Integer)]
	id: i32,
	#[diesel(sql_type = Text)]
	username: String,
	#[diesel(sql_type = Integer)]
	revoked: i32,
}

#[derive(QueryableByName)]
struct PostRow {
	#[diesel(sql_type = Integer)]
	id: i32,
	#[diesel(sql_type = Text)]
	author: String,
	#[diesel(sql_type = Text)]
	text: String,
	#[diesel(sql_type = Integer)]
	visibility: i32,
	#[diesel(sql_type = Integer)]
	status: i32,
	#[diesel(sql_type = Nullable<Integer>)]
	parent: Option<i32>,
}

#[derive(QueryableByName)]
struct FollowRow {
	#[diesel(sql_type = Text)]
	follower: String,
	#[diesel(sql_type = Text)]
	followee: String,
}

#[derive(QueryableByName)]
struct LikeRow {
	#[diesel(sql_type = Integer)]
	post_id: i32,
	#[diesel(sql_type = Text)]
	username: String,
}

#[derive(QueryableByName)]
struct TimelineRow {
	#[diesel(sql_type = Integer)]
	post_id: i32,
	#[diesel(sql_type = Integer)]
	seq: i32,
}

/// The stored state, read off the tables through a connection of its own —
/// what the reader sees is what the file holds, not what the server cached.
fn stored(conn: &mut SqliteConnection) -> Stored {
	let accounts: Vec<AccRow> =
		sql_query("SELECT username, password, default_visibility FROM accounts ORDER BY username")
			.load(conn)
			.expect("accounts are readable");
	let sessions: Vec<SessRow> =
		sql_query("SELECT id, username, revoked FROM sessions ORDER BY id")
			.load(conn)
			.expect("sessions are readable");
	let posts: Vec<PostRow> =
		sql_query("SELECT id, author, text, visibility, status, parent FROM posts ORDER BY id")
			.load(conn)
			.expect("posts are readable");
	let follows: Vec<FollowRow> =
		sql_query("SELECT follower, followee FROM follows ORDER BY follower, followee")
			.load(conn)
			.expect("follows are readable");
	let likes: Vec<LikeRow> =
		sql_query("SELECT post_id, username FROM likes ORDER BY post_id, username")
			.load(conn)
			.expect("likes are readable");
	let timelines: Vec<TimelineRow> =
		sql_query("SELECT post_id, seq FROM timelines ORDER BY post_id")
			.load(conn)
			.expect("timelines are readable");
	let mut like_map: BTreeMap<i32, BTreeSet<String>> = BTreeMap::new();
	for row in likes {
		like_map
			.entry(row.post_id)
			.or_default()
			.insert(row.username);
	}
	Stored {
		accounts: accounts
			.into_iter()
			.map(|row| (row.username, (row.password, row.default_visibility)))
			.collect(),
		sessions: sessions
			.into_iter()
			.map(|row| (row.id, (row.username, row.revoked != 0)))
			.collect(),
		posts: posts
			.into_iter()
			.map(|row| {
				(
					row.id,
					UPost {
						author: row.author,
						text: row.text,
						visibility: row.visibility,
						status: row.status,
						parent: row.parent,
					},
				)
			})
			.collect(),
		follows: follows
			.into_iter()
			.map(|row| (row.follower, row.followee))
			.collect(),
		likes: like_map,
		timelines: timelines
			.into_iter()
			.map(|row| (row.post_id, row.seq))
			.collect(),
	}
}

/// The model of the spec's `Step` constructors the unknown-users flow
/// drives: an account is a username, its password and its default
/// visibility, a session an id, its user and its revoked flag, a post the
/// stored fields, an edge the (follower, followee) pair, and ids are handed
/// out by counters. Written from the `Step` constructors —
/// `create-account`, `failed-create-account`, `login`, `follow-user`,
/// `unfollow-user`, `add-follower`/`remove-follower`, `failed-access` —
/// not from the code.
#[derive(Clone, Debug)]
struct UnknownUsersModel {
	accounts: BTreeMap<String, (String, i32)>,
	sessions: BTreeMap<i32, (String, bool)>,
	posts: BTreeMap<i32, UPost>,
	follows: BTreeSet<(String, String)>,
	likes: BTreeMap<i32, BTreeSet<String>>,
	timelines: BTreeMap<i32, i32>,
	next_pid: i32,
	next_sid: i32,
}

impl UnknownUsersModel {
	fn new() -> Self {
		Self {
			accounts: BTreeMap::new(),
			sessions: BTreeMap::new(),
			posts: BTreeMap::new(),
			follows: BTreeSet::new(),
			likes: BTreeMap::new(),
			timelines: BTreeMap::new(),
			next_pid: 1,
			next_sid: 1,
		}
	}

	/// `can-have-valid-session`: the session is active and its user has an
	/// account; the user it names, when there is one.
	fn valid(&self, sid: i32) -> Option<String> {
		self.sessions.get(&sid).and_then(|(user, revoked)| {
			(!*revoked && self.accounts.contains_key(user)).then(|| user.clone())
		})
	}

	/// `create-account` / `failed-create-account`: a duplicate name answers
	/// `SignupFailed` and changes nothing — not the account, not the
	/// counters. Proof: `t-register-duplicate`, `wff-signup-failed-inert`.
	fn signup(&mut self, username: &str, password: &str) -> Outcome {
		if self.accounts.contains_key(username) {
			return Outcome::SignupFailed;
		}
		self.accounts
			.insert(username.to_string(), (password.to_string(), 0));
		Outcome::Success
	}

	/// `login` / `failed-login-1` / `failed-login-2`.
	fn login(&mut self, username: &str, password: &str) -> Outcome {
		match self.accounts.get(username) {
			None => Outcome::LoginFailed,
			Some((stored, _)) if stored != password => Outcome::LoginFailed,
			Some(_) => {
				let sid = self.next_sid;
				self.next_sid += 1;
				self.sessions.insert(sid, (username.to_string(), false));
				Outcome::IssuedSession(sid)
			}
		}
	}

	/// `logout` / `failed-access`: the row is kept and its flag flips; an
	/// invalid or already revoked session is `Expired`.
	fn logout(&mut self, sid: i32) -> Outcome {
		match self.sessions.get_mut(&sid) {
			Some((_, revoked)) if !*revoked => {
				self.sessions.get_mut(&sid).unwrap().1 = true;
				Outcome::Success
			}
			_ => Outcome::Expired,
		}
	}

	/// `follow-user` / `failed-access`, and the schema's foreign keys: an
	/// unregistered followee is `Denied` (documented deviation — the spec's
	/// `follow-user` has no existence premise). The edge set is set-like
	/// (`add-follower` is idempotent, and the `follows` primary key
	/// `(follower, followee)` collapses a repeat), so following a name the
	/// user already follows stores nothing new. Proof: `t-follow`,
	/// `t-follow-deviation`, `wf-follow-success`,
	/// `wf-follow-unregistered-inert`.
	fn follow(&mut self, sid: i32, followee: &str) -> Outcome {
		let Some(user) = self.valid(sid) else {
			return Outcome::Expired;
		};
		if !self.accounts.contains_key(followee) {
			return Outcome::Denied;
		}
		self.follows.insert((user, followee.to_string()));
		Outcome::Success
	}

	/// `unfollow-user` / `failed-access`: the edge is removed if present
	/// (`remove-follower`), and the answer is `Success` whatever the edge
	/// was — an unfollow of a name the user does not follow stores nothing.
	/// There is no registration premise: the `DELETE` has no foreign key to
	/// violate, so an unfollow of an unregistered name is `Success` too.
	/// Proof: `t-unfollow`, `wf-unfollow-success`.
	fn unfollow(&mut self, sid: i32, followee: &str) -> Outcome {
		let Some(user) = self.valid(sid) else {
			return Outcome::Expired;
		};
		self.follows.remove(&(user, followee.to_string()));
		Outcome::Success
	}

	/// `successful-post` / `failed-access`: a top-level post takes the
	/// account's default visibility (`new-post`) and is stored live under a
	/// fresh id, with its timeline entry (`seq = pid`). The flow posts only
	/// to observe the counter a duplicate `signup` must not consume. Proof:
	/// `t-publish-post`.
	fn publish(&mut self, sid: i32, text: &str) -> Outcome {
		let Some(user) = self.valid(sid) else {
			return Outcome::Expired;
		};
		let default = self
			.accounts
			.get(&user)
			.expect("a valid session has an account")
			.1;
		let pid = self.next_pid;
		self.next_pid += 1;
		self.posts.insert(
			pid,
			UPost {
				author: user,
				text: text.to_string(),
				visibility: default,
				status: 0,
				parent: None,
			},
		);
		self.timelines.insert(pid, pid);
		Outcome::CreatedPost(pid)
	}

	fn stored(&self) -> Stored {
		Stored {
			accounts: self.accounts.clone(),
			sessions: self.sessions.clone(),
			posts: self.posts.clone(),
			follows: self.follows.clone(),
			likes: self.likes.clone(),
			timelines: self.timelines.clone(),
		}
	}
}

// ---------------------------------------------------------------------------
// One server instance over the file
// ---------------------------------------------------------------------------

/// A server instance over a persistent database file, with the local client
/// that dispatches to it and a reader connection of its own.
struct Flow {
	db: TempDb,
	client: Client,
	reader: Mutex<SqliteConnection>,
}

impl Flow {
	async fn launch(db: TempDb) -> Self {
		// Open (and migrate) the file before serving: reentrant, and the
		// state always starts from the existing database.
		let conn =
			connect(&db.path).unwrap_or_else(|e| panic!("cannot open {}: {e}", db.path.display()));
		let reader =
			connect(&db.path).unwrap_or_else(|e| panic!("cannot open {}: {e}", db.path.display()));
		let client = Client::tracked(unknown_users_app().manage(Arc::new(Mutex::new(conn))))
			.await
			.expect("the local client cannot launch the unknown-users server");
		Self {
			db,
			client,
			reader: Mutex::new(reader),
		}
	}

	async fn new(tag: &str) -> Self {
		Self::launch(TempDb::new(tag)).await
	}

	/// POST `body` to `/api/<route>`: the status and the JSON body. The
	/// local client does not synthesize `Content-Length`; a real client
	/// always sends it.
	async fn call(&self, route: &str, body: &str) -> (Status, Option<Value>) {
		let mut request = self.client.post(format!("/api/{route}"));
		request.add_header(Header::new("Content-Length", body.len().to_string()));
		let request = request.body(body);
		let response = request.dispatch().await;
		(response.status(), response.into_json::<Value>().await)
	}

	async fn signup(&self, username: &str, password: &str) -> (Status, Option<Value>) {
		let lines = vec![username.to_string(), password.to_string()];
		self.call("signup", &unlines_crlf(&lines)).await
	}

	async fn login(&self, username: &str, password: &str) -> (Status, Option<Value>) {
		let lines = vec![username.to_string(), password.to_string()];
		self.call("login", &unlines_crlf(&lines)).await
	}

	async fn logout(&self, sid: i32) -> (Status, Option<Value>) {
		let lines = vec![sid.to_string()];
		self.call("logout", &unlines_crlf(&lines)).await
	}

	async fn follow(&self, sid: i32, followee: &str) -> (Status, Option<Value>) {
		let lines = vec![sid.to_string(), followee.to_string()];
		self.call("follow-user", &unlines_crlf(&lines)).await
	}

	async fn unfollow(&self, sid: i32, followee: &str) -> (Status, Option<Value>) {
		let lines = vec![sid.to_string(), followee.to_string()];
		self.call("unfollow-user", &unlines_crlf(&lines)).await
	}

	async fn post_tweet(&self, sid: i32, text: &str) -> (Status, Option<Value>) {
		let lines = vec![sid.to_string(), text.to_string()];
		self.call("post-tweet", &unlines_crlf(&lines)).await
	}

	/// The stored state, through the reader connection.
	fn state(&self) -> Stored {
		let mut reader = self.reader.lock().unwrap_or_else(|e| e.into_inner());
		stored(&mut reader)
	}

	/// Shut the instance down, which closes its connection.
	async fn shutdown(self) {
		let rocket = self.client.terminate().await;
		drop(rocket);
	}

	/// Shut the instance down — which closes its connection — and serve the
	/// same file again from a fresh instance.
	async fn restart(self) -> Self {
		let rocket = self.client.terminate().await;
		drop(rocket);
		Self::launch(self.db).await
	}
}

/// Run a future on a dedicated runtime: the QuickCheck harness is synchronous
/// and the local client needs an async context.
fn run_sync<F: std::future::Future>(f: F) -> F::Output {
	static RUNTIME: OnceLock<rocket::tokio::runtime::Runtime> = OnceLock::new();
	RUNTIME
		.get_or_init(|| {
			rocket::tokio::runtime::Builder::new_multi_thread()
				.worker_threads(1)
				.enable_all()
				.build()
				.expect("cannot build the test runtime")
		})
		.block_on(f)
}

// ---------------------------------------------------------------------------
// The generated flow
// ---------------------------------------------------------------------------

/// The users the flow signs up and logs in with: a small pool, so duplicates,
/// wrong passwords and repeated logins all show up. Disjoint from
/// `follow_flow.rs`'s and `auth_flow.rs`'s pools, so a failure points at the
/// right flow.
const USERS: [&str; 3] = ["ada", "bea", "cleo"];
const PASSWORDS: [&str; 3] = ["pwA", "pwB", ""];

/// The names the flow follows and unfollows: the user pool plus two names
/// the flow never registers (`ghost`, `void`), so the unknown-user branches
/// show up — a follow of one is `Denied` (`t-follow-deviation`), an unfollow
/// of one is `Success` and stores nothing (`t-unfollow`). The generator picks
/// an unknown name half of the time, so the property drives the branches
/// often enough to hit them.
const FOLLOWEES: [&str; 5] = ["ada", "bea", "cleo", "ghost", "void"];

/// The texts the flow posts: only to observe the post counter.
const TEXTS: [&str; 2] = ["hello", "world"];

/// A session id the flow has issued, or one it has not (an out-of-range
/// index resolves to an unused id, the `failed-access` on `unused`).
fn sid_of(index: i32, sids: &[i32]) -> i32 {
	if index < 0 || index as usize >= sids.len() {
		9999
	} else {
		sids[index as usize]
	}
}

/// One step of the flow, with its session id as an index into the ids
/// issued so far. A negative index means "not issued" and resolves to the
/// unused id `9999`.
#[derive(Clone, Debug)]
enum Cmd {
	Signup(usize, usize),
	Login(usize, usize),
	Logout(i32),
	Follow(i32, usize),
	Unfollow(i32, usize),
	Post(i32, usize),
}

impl Cmd {
	fn to_action(&self, sids: &[i32]) -> Action {
		match self {
			Cmd::Signup(u, p) => Action::Signup(USERS[*u].to_string(), PASSWORDS[*p].to_string()),
			Cmd::Login(u, p) => Action::Login(USERS[*u].to_string(), PASSWORDS[*p].to_string()),
			Cmd::Logout(sid) => Action::Logout(LoginToken(sid_of(*sid, sids))),
			Cmd::Follow(sid, f) => {
				Action::Follow(LoginToken(sid_of(*sid, sids)), FOLLOWEES[*f].to_string())
			}
			Cmd::Unfollow(sid, f) => {
				Action::Unfollow(LoginToken(sid_of(*sid, sids)), FOLLOWEES[*f].to_string())
			}
			Cmd::Post(sid, txt) => {
				Action::PostTweet(LoginToken(sid_of(*sid, sids)), TEXTS[*txt].to_string())
			}
		}
	}

	/// The same step through the model of the spec.
	fn apply(&self, model: &mut UnknownUsersModel, sids: &[i32]) -> Outcome {
		match self {
			Cmd::Signup(u, p) => model.signup(USERS[*u], PASSWORDS[*p]),
			Cmd::Login(u, p) => model.login(USERS[*u], PASSWORDS[*p]),
			Cmd::Logout(sid) => model.logout(sid_of(*sid, sids)),
			Cmd::Follow(sid, f) => model.follow(sid_of(*sid, sids), FOLLOWEES[*f]),
			Cmd::Unfollow(sid, f) => model.unfollow(sid_of(*sid, sids), FOLLOWEES[*f]),
			Cmd::Post(sid, txt) => model.publish(sid_of(*sid, sids), TEXTS[*txt]),
		}
	}
}

impl Arbitrary for Cmd {
	fn arbitrary(g: &mut Gen) -> Self {
		// An index is either in `0..6` — naming an id the flow may have
		// issued — or negative, which resolves to the unused id `9999`.
		let idx = |g: &mut Gen| {
			if bool::arbitrary(g) {
				(i64::arbitrary(g).rem_euclid(6)) as i32 - 1
			} else {
				(usize::arbitrary(g) % 6) as i32
			}
		};
		// The followee is biased towards the unknown names: half the time one
		// of the two the flow never registers, half the time a registered
		// one — so the deviation and its precedence show up often enough.
		let followee = |g: &mut Gen| {
			if bool::arbitrary(g) {
				3 + usize::arbitrary(g) % 2
			} else {
				usize::arbitrary(g) % 3
			}
		};
		match usize::arbitrary(g) % 6 {
			0 => Cmd::Signup(
				usize::arbitrary(g) % USERS.len(),
				usize::arbitrary(g) % PASSWORDS.len(),
			),
			1 => Cmd::Login(
				usize::arbitrary(g) % USERS.len(),
				usize::arbitrary(g) % PASSWORDS.len(),
			),
			2 => Cmd::Logout(idx(g)),
			3 => Cmd::Follow(idx(g), followee(g)),
			4 => Cmd::Unfollow(idx(g), followee(g)),
			_ => Cmd::Post(idx(g), usize::arbitrary(g) % TEXTS.len()),
		}
	}
}

/// A generated flow: the steps, and the point at which the database is
/// closed and reopened (`None` for a flow that never restarts).
#[derive(Clone, Debug)]
struct Scenario {
	actions: Vec<Cmd>,
	cut: Option<usize>,
}

impl Arbitrary for Scenario {
	fn arbitrary(g: &mut Gen) -> Self {
		let actions: Vec<Cmd> = (0..usize::arbitrary(g) % 14)
			.map(|_| Cmd::arbitrary(g))
			.collect();
		let cut = match actions.is_empty() {
			true => None,
			false => Some(usize::arbitrary(g) % actions.len()),
		};
		Scenario { actions, cut }
	}
}

// ---------------------------------------------------------------------------
// The lockstep runner
// ---------------------------------------------------------------------------

/// Drive a flow over the wire, one step at a time, and check every answer and
/// the stored state against the model. At `cut` the server instance is shut
/// down and a new one serves the same file, so everything after that point
/// runs on a database the flow has already left behind.
async fn run(sc: &Scenario, restart: bool) -> Result<(), String> {
	let mut flow = Flow::new("unknown-users-flow").await;
	let mut model = UnknownUsersModel::new();
	let mut sids: Vec<i32> = Vec::new();

	for (i, cmd) in sc.actions.iter().enumerate() {
		if restart && sc.cut == Some(i) {
			flow = flow.restart().await;
			// The reopened file holds exactly what the flow stored: nothing
			// of it lived in the connection that just closed.
			let reopened = flow.state();
			if reopened != model.stored() {
				return Err(format!(
					"restart at {i}: the reopened database disagrees:\nstored {reopened:?}\nmodel {:?}",
					model.stored()
				));
			}
		}
		let action = cmd.to_action(&sids);
		let (route, lines) = body_lines(&action);
		let body = unlines_crlf(&lines);
		let before = flow.state();
		let expected = cmd.apply(&mut model, &sids);
		let ctx = format!("action {i} {cmd:?} over /api/{route}");
		let (status, json) = flow.call(route, &body).await;
		let (want_status, want_body) = wire_of(&expected);
		if status != want_status || json != want_body {
			return Err(format!(
				"{ctx}: answered {} {}, expected {} {}",
				status,
				render(&json),
				want_status,
				render(&want_body)
			));
		}
		// `login`'s premise `session-at before sid ≡ unused`: the id it
		// issues was not in the store before the step. Proof:
		// `wf-login-issues-unused` under the `wf-fresh` invariant, carried
		// across every step of this flow by `wf-fresh-wff` (section 18).
		if let Outcome::IssuedSession(sid) = expected
			&& before.sessions.contains_key(&sid)
		{
			return Err(format!(
				"{ctx}: the session id {sid} was used before the step"
			));
		}
		// `successful-post`'s premise `post-at before pid ≡ unused`: the id
		// it issues was not in the store before the step. Proof:
		// `wf-publish-issues-unused` under the `wf-fresh-pid` invariant,
		// carried across every step of this flow by `wf-fresh-pid-wff`
		// (section 18).
		if let Outcome::CreatedPost(pid) = expected
			&& before.posts.contains_key(&pid)
		{
			return Err(format!("{ctx}: the post id {pid} was used before the step"));
		}
		if let Outcome::IssuedSession(sid) = expected {
			sids.push(sid);
		}
		// The stored world equals the modelled one after every step, which is
		// also what makes every `failed-*` constructor's "world unchanged"
		// clause hold — a `signup-failed` duplicate leaves the accounts,
		// sessions, posts, edges and the counters exactly as they were
		// (`wff-signup-failed-inert`, section 18), a denied follow of an
		// unregistered name stores no edge
		// (`wf-follow-unregistered-inert`, section 14), an expired follow or
		// unfollow stores nothing (`wf-follow-expired-inert`,
		// `wf-unfollow-expired-inert`), a successful follow adds the edge to
		// the follow set and nothing else (`wf-follow-success`), and a
		// successful unfollow takes it out and nothing else
		// (`wf-unfollow-success`).
		let after = flow.state();
		if after != model.stored() {
			return Err(format!(
				"{ctx}: the worlds disagree after {expected:?}:\nstored {after:?}\nmodel {:?}",
				model.stored()
			));
		}
	}
	flow.shutdown().await;
	Ok(())
}

fn render(value: &Option<Value>) -> String {
	match value {
		Some(v) => v.to_string(),
		None => "no body".to_string(),
	}
}

// ---------------------------------------------------------------------------
// Properties (proofs in ImplProofs.agda sections 8, 10, 11, 12, 14 and 18)
// ---------------------------------------------------------------------------

quickcheck! {
	/// The unknown-users flow over the wire: a random sequence of signup,
	/// login, logout, follow-user, unfollow-user and post-tweet, dispatched
	/// over the local client to a server that executes on a database file,
	/// with a name pool that includes names the flow never registers. Every
	/// answer is the `Step` constructor the model prescribes, on the wire
	/// `to-output ∘ to-response` maps it to; every issued post and session
	/// id was unused before the step; the stored accounts, sessions, posts,
	/// follows, likes and timelines equal the modelled ones after every step
	/// — so a `signup-failed` duplicate leaves the world unchanged, counters
	/// included, a `denied` follow of an unregistered name stores no edge,
	/// an `expired` follow or unfollow — even of an unregistered name —
	/// stores nothing, and a successful follow or unfollow moves only the
	/// edge set.
	/// Proofs: `wd-signup`, `wd-login`, `wd-logout`, `wd-follow`,
	/// `wd-unfollow`, `wd-post-tweet` (section 10) for the wire half;
	/// `t-register-fresh`, `t-register-duplicate`, `t-login-success`,
	/// `t-login-failed`, `t-logout`, `t-follow`, `t-follow-deviation`,
	/// `t-unfollow`, `t-access-inert`, `t-publish-post` (section 8) for the
	/// steps; section 14: `wff-seq`, `wf-follow-success`,
	/// `wf-unfollow-success`, `wf-follow-unregistered-inert`,
	/// `wf-follow-expired-inert`, `wf-unfollow-expired-inert`; section 18:
	/// `wff-signup-failed-inert`, `wf-fresh-wff`, `wf-fresh-pid-wff` (the
	/// freshness of the issued ids, carried across every step of the flow);
	/// section 11's `wf-fresh` lemmas and section 12's `wf-fresh-pid` ones;
	/// the follow set's deduplication is section 5
	/// (`prop_duplicate_inserts_are_deduplicated`, `uniq-dedup-on`).
	fn prop_unknown_users_flow(sc: Scenario) -> bool {
		run_sync(run(&sc, false)).unwrap_or_else(|e| panic!("{e}"));
		true
	}

	/// The same flow with the database closed and reopened halfway: the new
	/// server instance reads the accounts, sessions, follow edges, posts and
	/// timeline entries the flow already left behind — including the account
	/// rows a duplicate `signup` ran into and the revoked sessions a `logout`
	/// flipped — and the rest of the sequence behaves exactly as if the
	/// restart had not happened: the same duplicate still fails and the same
	/// unknown-name follow is still denied, decided by the file, not by the
	/// connection. The reentrancy is the loop's contract
	/// (`boot-dbⁿ-idem`, `boot-preserves-data`, section 1); the steps after
	/// the restart are proved by the same lemmas as above.
	fn prop_unknown_users_flow_restarts(sc: Scenario) -> bool {
		run_sync(run(&sc, true)).unwrap_or_else(|e| panic!("{e}"));
		true
	}
}

// ---------------------------------------------------------------------------
// Unit tests: the flow, endpoint by endpoint
// ---------------------------------------------------------------------------

/// The session id an `issued-session` answer carries: `to-response` quotes
/// the token, so the wire holds it as a JSON string.
fn issued_sid(json: &Option<Value>) -> i32 {
	json.as_ref()
		.expect("an issued session")
		.get("session_token")
		.expect("a session token")
		.as_str()
		.expect("a quoted session token")
		.parse()
		.expect("a session id")
}

/// The post id a `created-post` answer carries: `to-response` quotes the
/// id, so the wire holds it as a JSON string.
fn issued_pid(json: &Option<Value>) -> i32 {
	json.as_ref()
		.expect("a created post")
		.get("tweet_id")
		.expect("a tweet id")
		.as_str()
		.expect("a quoted tweet id")
		.parse()
		.expect("a post id")
}

/// The `success` wire: `200` with no body at all.
fn ok() -> (Status, Option<Value>) {
	(Status::Ok, None)
}

/// The `denied` wire: 403 with the error body `to-response` prescribes.
fn denied() -> (Status, Option<Value>) {
	(
		Status::Forbidden,
		Some(serde_json::json!({ "error": "access_denied" })),
	)
}

/// The `expired` wire: 401 with the error body `to-response` prescribes.
fn expired() -> (Status, Option<Value>) {
	(
		Status::Unauthorized,
		Some(serde_json::json!({ "error": "session_expired" })),
	)
}

/// The `login-failed` wire: 401 with the error body `to-response` prescribes.
fn login_failed() -> (Status, Option<Value>) {
	(
		Status::Unauthorized,
		Some(serde_json::json!({ "error": "login_failed" })),
	)
}

/// The `signup-failed` wire: 400 with the error body `to-response`
/// prescribes.
fn signup_failed() -> (Status, Option<Value>) {
	(
		Status::BadRequest,
		Some(serde_json::json!({ "error": "signup_failed" })),
	)
}

#[rocket::async_test]
async fn duplicate_signup_keeps_the_original_account() {
	let flow = Flow::new("unknown-users-dup").await;
	// `create-account`: both names register with the `everyone` default,
	// and `to-output success = ok` answers 200 with no body at all. Proof:
	// `t-register-fresh` on the `register` command `wd-signup` decodes the
	// body to.
	let (status, json) = flow.signup("ada", "pwA").await;
	assert_eq!((status, json), ok(), "signup ada");
	let (status, json) = flow.signup("bea", "pwA").await;
	assert_eq!((status, json), ok(), "signup bea");

	// `login`: the original password issues the first session. Proof:
	// `t-login-success`, `wf-login-issues-unused`.
	let (status, json) = flow.login("ada", "pwA").await;
	assert_eq!(status, Status::Ok, "login");
	let sid1 = issued_sid(&json);
	assert_eq!(sid1, 1);

	// A post under that session: the first post id. Proof: `t-publish-post`.
	let (status, json) = flow.post_tweet(sid1, "first").await;
	assert_eq!(status, Status::Ok, "post");
	assert_eq!(issued_pid(&json), 1);
	let before = flow.state();

	// `failed-create-account`: the duplicate answers `signup-failed` —
	// `to-output signup-failed = signup-error`, 400 with the error body —
	// and stores nothing: the world is exactly as it was. Proof:
	// `t-register-duplicate`, `wff-signup-failed-inert` (section 18 — over
	// this flow's sequence, counters included).
	let (status, json) = flow.signup("ada", "pwB").await;
	assert_eq!((status, json), signup_failed(), "duplicate signup");
	assert_eq!(flow.state(), before);

	// The rejected password did not become the account's: the old session
	// still answers (a follow through it stores the edge), and a login with
	// the original password still works. Proof: `t-follow`, `t-login-success`
	// — and the failed register consumed no id: the next login gets the id
	// the counter would have handed out anyway (`wf-login-issues-unused`
	// under `wf-fresh`, carried across the duplicate by
	// `wff-signup-failed-inert`).
	let (status, json) = flow.follow(sid1, "bea").await;
	assert_eq!((status, json), ok(), "old session answers");
	let (status, json) = flow.login("ada", "pwA").await;
	assert_eq!(status, Status::Ok, "login again");
	let sid2 = issued_sid(&json);
	assert_eq!(sid2, 2, "the failed register consumed no session id");

	// The rejected password is not the account's: `failed-login-2`, and no
	// session row is stored. Proof: `t-login-failed`, `wf-login-wrong-inert`
	// (section 11).
	let (status, json) = flow.login("ada", "pwB").await;
	assert_eq!(
		(status, json),
		login_failed(),
		"login with the rejected password"
	);

	// The post counter survived the failed register too: the next post gets
	// the id the counter would have handed out anyway. Proof:
	// `t-register-duplicate` (the store — the `AUTOINCREMENT` counters
	// included — is untouched), `wf-fresh-pid-wff` (section 18).
	let (status, json) = flow.post_tweet(sid2, "second").await;
	assert_eq!(status, Status::Ok, "post after");
	assert_eq!(issued_pid(&json), 2);

	// The account kept its original password and the `everyone` default
	// (`create-account`), and the world holds exactly what the flow built.
	// Proof: `t-register-fresh`, `t-register-duplicate`.
	let state = flow.state();
	assert_eq!(
		state.accounts,
		BTreeMap::from([
			("ada".to_string(), ("pwA".to_string(), 0)),
			("bea".to_string(), ("pwA".to_string(), 0)),
		])
	);
	assert_eq!(state.sessions.len(), 2);
	assert_eq!(state.posts.len(), 2);
	assert_eq!(
		state.follows,
		BTreeSet::from([("ada".to_string(), "bea".to_string())])
	);
	flow.shutdown().await;
}

#[rocket::async_test]
async fn duplicate_signup_of_a_logged_in_user_is_inert() {
	let flow = Flow::new("unknown-users-inert").await;
	flow.signup("ada", "pwA").await;
	flow.signup("bea", "pwA").await;
	let (_status, json) = flow.login("ada", "pwA").await;
	let sid = issued_sid(&json);
	let (status, json) = flow.follow(sid, "bea").await;
	assert_eq!((status, json), ok(), "follow");
	let before = flow.state();

	// Two duplicates, with two different passwords: both answer
	// `signup-failed`, and the world — accounts, sessions, posts, follows,
	// likes and timelines — is exactly as it was both times. Proof:
	// `t-register-duplicate`, `wff-signup-failed-inert` (section 18 — the
	// failed step's world is the world the rest of the flow starts from).
	let (status, json) = flow.signup("ada", "pwB").await;
	assert_eq!((status, json), signup_failed(), "duplicate");
	assert_eq!(flow.state(), before);
	let (status, json) = flow.signup("ada", "").await;
	assert_eq!((status, json), signup_failed(), "second duplicate");
	assert_eq!(flow.state(), before);

	// The account kept its original password: a login with it issues a fresh
	// session — the counter was not consumed — and the account table still
	// holds one row with `pwA`. Proof: `t-login-success`,
	// `wf-login-issues-unused`, `wf-fresh-wff` (section 18).
	let (status, json) = flow.login("ada", "pwA").await;
	assert_eq!(status, Status::Ok, "login");
	let sid2 = issued_sid(&json);
	assert_eq!(sid2, 2);
	let state = flow.state();
	assert_eq!(state.accounts["ada"].0, "pwA");
	assert_eq!(state.sessions[&sid2], ("ada".to_string(), false));
	assert_eq!(state.follows, before.follows);
	flow.shutdown().await;
}

#[rocket::async_test]
async fn unknown_name_lifecycle_denied_then_registering_makes_it_followable() {
	let flow = Flow::new("unknown-users-lifecycle").await;
	flow.signup("ada", "pwA").await;
	let (_status, json) = flow.login("ada", "pwA").await;
	let sid = issued_sid(&json);
	let before = flow.state();

	// `t-follow-deviation`: following a name the account table does not hold
	// is `Denied` — the schema's foreign keys, while the spec's `follow-user`
	// has no existence premise — and no row is stored. (The denied-then-
	// register-then-follow angle is `follow_flow.rs`'s
	// `following_an_unregistered_name_is_denied_until_it_registers`; this
	// test adds the unfollow lifecycle and the exact edge count.) Proof:
	// `t-follow-deviation`, `wf-follow-unregistered-inert` (section 14).
	let (status, json) = flow.follow(sid, "ghost").await;
	assert_eq!((status, json), denied(), "unknown followee");
	let (status, json) = flow.follow(sid, "void").await;
	assert_eq!((status, json), denied(), "unknown followee");
	assert_eq!(flow.state(), before);

	// The denial is decided by the account table *now*, not by a snapshot
	// taken when the session was issued: once `ghost` registers, the same
	// follow succeeds and stores exactly one edge. Proof: `t-register-fresh`,
	// `t-follow` (its only premise is a valid session), `wf-follow-success`
	// (section 14 — the edge joins the set and nothing else moves).
	flow.signup("ghost", "pwA").await;
	let (status, json) = flow.follow(sid, "ghost").await;
	assert_eq!((status, json), ok(), "follow after registration");
	let state = flow.state();
	assert_eq!(
		state.follows,
		BTreeSet::from([("ada".to_string(), "ghost".to_string())])
	);

	// And the edge comes back out again: `unfollow-user` removes it, and the
	// world is the pre-follow one plus the new account. Proof: `t-unfollow`,
	// `wf-unfollow-success` (section 14).
	let (status, json) = flow.unfollow(sid, "ghost").await;
	assert_eq!((status, json), ok(), "unfollow");
	let state = flow.state();
	assert!(state.follows.is_empty());
	assert_eq!(state.accounts.len(), before.accounts.len() + 1);
	assert_eq!(state.sessions, before.sessions);
	flow.shutdown().await;
}

#[rocket::async_test]
async fn follow_of_an_unknown_name_over_an_expired_session_is_expired() {
	let flow = Flow::new("unknown-users-precedence").await;
	flow.signup("ada", "pwA").await;
	flow.signup("bea", "pwA").await;
	let (_status, json) = flow.login("ada", "pwA").await;
	let sid = issued_sid(&json);

	// With a valid session, the unknown name is the deviation: `Denied`.
	// Proof: `t-follow-deviation`.
	let (status, json) = flow.follow(sid, "ghost").await;
	assert_eq!((status, json), denied(), "valid session, unknown name");

	// `logout` revokes the session (`wf-logout-invalidates`, section 11),
	// and the unknown-name follow over the revoked id answers `expired` —
	// 401, not the deviation's 403: `failed-access` decides first, and the
	// deviation's `accs-lookup` is never driven. The precedence holds for
	// every followee, registered or not, and for the unfollow too. Proof:
	// the `tc-follow` branch of `t-access-inert` (no followee premise),
	// `wf-follow-expired-inert` and `wf-unfollow-expired-inert` (section 14 —
	// the same facts over the sequence, for every followee).
	let (status, json) = flow.logout(sid).await;
	assert_eq!((status, json), ok(), "logout");
	let (status, json) = flow.follow(sid, "ghost").await;
	assert_eq!((status, json), expired(), "revoked session, unknown name");
	let (status, json) = flow.follow(sid, "bea").await;
	assert_eq!(
		(status, json),
		expired(),
		"revoked session, registered name"
	);
	let (status, json) = flow.follow(9999, "ghost").await;
	assert_eq!((status, json), expired(), "unused id, unknown name");
	let (status, json) = flow.unfollow(sid, "ghost").await;
	assert_eq!((status, json), expired(), "revoked unfollow");

	// The world is exactly as the failed steps left it: the two accounts,
	// the revoked session (kept — `logout` flips the flag, the id stays used,
	// `wf-revoke-fresh` section 11), no edges. Proof: `wf-follow-expired-inert`,
	// `wf-unfollow-expired-inert`.
	let state = flow.state();
	assert_eq!(state.sessions[&sid], ("ada".to_string(), true));
	assert!(state.follows.is_empty());
	assert_eq!(state.accounts.len(), 2);
	flow.shutdown().await;
}

#[rocket::async_test]
async fn unfollow_of_a_never_registered_name_is_ok_and_inert() {
	let flow = Flow::new("unknown-users-unfollow").await;
	flow.signup("ada", "pwA").await;
	flow.signup("bea", "pwA").await;
	let (_status, json) = flow.login("ada", "pwA").await;
	let sid = issued_sid(&json);
	let (status, json) = flow.follow(sid, "bea").await;
	assert_eq!((status, json), ok(), "follow");
	let before = flow.state();

	// `unfollow-user` of a name the user never followed — registered or not —
	// is `Success` and stores nothing: `remove-follower` is total, the
	// `DELETE` matches no row, and it has no foreign key to violate (only
	// `INSERT` does), so the unregistered case is not the follow's deviation
	// here. (`follow_flow.rs`'s `unfollow_user_of_absent_edge_is_inert`
	// asserts the same for one unregistered name; this test makes it a
	// first-class case, twice over, and follows it with the full lifecycle.)
	// Proof: `t-unfollow` (no registration premise), `wf-unfollow-success`
	// (section 14 — the post-state over the sequence).
	let (status, json) = flow.unfollow(sid, "ghost").await;
	assert_eq!((status, json), ok(), "unfollow an unregistered name");
	assert_eq!(flow.state(), before);
	let (status, json) = flow.unfollow(sid, "void").await;
	assert_eq!((status, json), ok(), "unfollow another unregistered name");
	assert_eq!(flow.state(), before);

	// The real edge still comes out: unfollowing `bea` removes exactly that
	// edge and leaves the rest. Proof: `t-unfollow`, `wf-unfollow-success`.
	let (status, json) = flow.unfollow(sid, "bea").await;
	assert_eq!((status, json), ok(), "unfollow");
	let state = flow.state();
	assert!(state.follows.is_empty());
	assert_eq!(state.accounts, before.accounts);
	assert_eq!(state.sessions, before.sessions);

	// And the same lifecycle the follow test drives: an unregistered name
	// becomes followable once it registers, and unfollowing it afterwards is
	// `ok` again, edge gone. Proof: `t-register-fresh`, `t-follow`,
	// `t-unfollow`.
	flow.signup("ghost", "pwA").await;
	let (status, json) = flow.follow(sid, "ghost").await;
	assert_eq!((status, json), ok(), "follow after registration");
	let (status, json) = flow.unfollow(sid, "ghost").await;
	assert_eq!((status, json), ok(), "unfollow after registration");
	assert!(flow.state().follows.is_empty());
	flow.shutdown().await;
}

#[rocket::async_test]
async fn unknown_user_decisions_survive_a_restart() {
	let flow = Flow::new("unknown-users-restart").await;
	flow.signup("ada", "pwA").await;
	let (_status, json) = flow.login("ada", "pwA").await;
	let sid = issued_sid(&json);
	let (status, json) = flow.signup("ada", "pwB").await;
	assert_eq!((status, json), signup_failed(), "duplicate signup");
	let (status, json) = flow.follow(sid, "ghost").await;
	assert_eq!((status, json), denied(), "unknown followee");
	let (status, json) = flow.unfollow(sid, "ghost").await;
	assert_eq!((status, json), ok(), "unfollow an unregistered name");
	let stored = flow.state();

	// A second instance over the same file: the connection closed, the file
	// still holds everything. Proof: the reentrancy contract
	// (`boot-dbⁿ-idem`, `boot-preserves-data`, section 1).
	let flow = flow.restart().await;
	assert_eq!(flow.state(), stored);

	// The duplicate still fails: the second instance reads the account table
	// the flow left behind, so `failed-create-account`'s premise holds
	// across the restart and nothing is stored. Proof:
	// `t-register-duplicate`, `wff-signup-failed-inert` (section 18).
	let (status, json) = flow.signup("ada", "pwB").await;
	assert_eq!((status, json), signup_failed(), "duplicate after restart");
	assert_eq!(flow.state(), stored);

	// The unknown-name follow is still denied — the foreign keys see no
	// `ghost` row in the file, and the session is still valid across the
	// restart — and the unfollow is still `ok`. Proof:
	// `t-follow-deviation`, `wf-follow-unregistered-inert` (section 14),
	// `t-unfollow`.
	let (status, json) = flow.follow(sid, "ghost").await;
	assert_eq!((status, json), denied(), "unknown followee after restart");
	let (status, json) = flow.unfollow(sid, "ghost").await;
	assert_eq!((status, json), ok(), "unfollow after restart");
	assert_eq!(flow.state(), stored);
	flow.shutdown().await;
}

#[rocket::async_test]
async fn the_mirrored_routes_are_the_production_routes() {
	// The mirror exists only because the wired server answers parsed
	// commands, not outcomes (`src/server.rs:28-30`). This test pins the
	// mirror against the production `server::rocket()`: the six endpoints
	// the flow uses are production routes answering the `Command`
	// `from-input` assigns, and a malformed body is rejected identically by
	// both — the same `parse_action` decision, the same `ApiError`. When the
	// execution task lands and the mirror's handlers are replaced by the
	// production ones, this test keeps passing.
	let flow = Flow::new("unknown-users-parity").await;
	let prod = Client::tracked(server::rocket())
		.await
		.expect("the local client cannot launch the production server");

	let mut model = UnknownUsersModel::new();
	let actions = [
		Action::Signup("ada".to_string(), "pwA".to_string()),
		Action::Signup("bea".to_string(), "pwA".to_string()),
		Action::Login("ada".to_string(), "pwA".to_string()),
		Action::PostTweet(LoginToken(1), "hello".to_string()),
		Action::Follow(LoginToken(1), "bea".to_string()),
		Action::Unfollow(LoginToken(1), "bea".to_string()),
		Action::Follow(LoginToken(1), "ghost".to_string()),
		Action::Logout(LoginToken(1)),
	];
	for action in actions {
		let (route, lines) = body_lines(&action);
		let body = unlines_crlf(&lines);
		let mut prod_request = prod.post(format!("/api/{route}"));
		prod_request.add_header(Header::new("Content-Length", body.len().to_string()));
		let prod_response = prod_request.body(body.clone()).dispatch().await;
		assert_eq!(
			prod_response.status(),
			Status::Ok,
			"{action:?}: production does not route it"
		);
		assert_eq!(
			prod_response.into_json::<Value>().await,
			Some(
				serde_json::to_value(Command::from(action.clone()))
					.expect("the command serializes")
			),
			"{action:?}: production answers another command"
		);
		let expected = match &action {
			Action::Signup(u, p) => model.signup(u, p),
			Action::Login(u, p) => model.login(u, p),
			Action::Logout(LoginToken(sid)) => model.logout(*sid),
			Action::PostTweet(LoginToken(sid), txt) => model.publish(*sid, txt),
			Action::Follow(LoginToken(sid), u) => model.follow(*sid, u),
			Action::Unfollow(LoginToken(sid), u) => model.unfollow(*sid, u),
			_ => panic!("the parity test uses none of these: {action:?}"),
		};
		let (status, json) = flow.call(route, &body).await;
		let (want_status, want_body) = wire_of(&expected);
		assert_eq!(
			(status, json),
			(want_status, want_body),
			"{action:?}: the mirror answers another wire"
		);
	}

	// A malformed body: both apps answer the same parse rejection. The
	// signup and login bodies cannot fail this way — the password is the
	// remainder — so the rejection is checked on the token endpoints.
	// Proof: section 9's `parseNum1`, `parseTokText` and the field-count
	// lemmas (`rt-tok-text`, the endpoint parsers of 9.3).
	for (route, body) in [
		("follow-user", ""),
		("unfollow-user", "x\r\n"),
		("logout", "1\r\n2\r\n"),
		("post-tweet", "x\r\n"),
	] {
		let mut prod_request = prod.post(format!("/api/{route}"));
		prod_request.add_header(Header::new("Content-Length", body.len().to_string()));
		let prod_response = prod_request.body(body).dispatch().await;
		let (status, json) = flow.call(route, body).await;
		assert_eq!(
			prod_response.status(),
			status,
			"{route} {body:?}: the statuses disagree"
		);
		assert_eq!(
			prod_response.into_json::<Value>().await,
			json,
			"{route} {body:?}: the error bodies disagree"
		);
	}
	flow.shutdown().await;
}
