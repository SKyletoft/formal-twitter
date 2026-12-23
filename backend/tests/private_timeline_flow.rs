//! Network integration tests for the private-timeline endpoint over the wire,
//! against a persistent database file.
//!
//! Every request goes out on the local Rocket client as the spec's
//! `to-request` (`Interface.agda:52`) body — the endpoint's two lines `show tk`
//! and `show len` joined by `unlines-crlf` (`Interface.agda:162-171`) — and
//! comes back as the JSON of the [`Outcome`] the `Step` constructor
//! `spec/Twitter.agda` prescribes. The flow runs over a database *file* that is
//! opened, migrated and served by one server instance, closed, and reopened by
//! another: the timeline entries, the tombstones and the `AUTOINCREMENT` ids a
//! flow leaves behind must live in the file, not in the connection.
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
//! The spec's `to-response (timeline xs)` adds a `Cache-Control: no-store`
//! header (`Interface.agda:262`); the flow compares the status and the body
//! only, the convention every flow file in this crate keeps — the mirror's
//! [`Wire`] responder does not set the header either.
//!
//! # Proofs
//!
//! The wire half of the pipeline is `backend/ImplProofs.agda` section 10:
//! `wd-private-timeline` decodes the two-line (token + length) body of the
//! endpoint to `read-personal-timeline tk n` (`fi-private-timeline` and
//! `w-from-input (wa-private-timeline …)` name the same equation one level
//! down), over the section 9 numeric decoder `parseNum2` (`rt-num2`).
//! The step half is section 8.6: `t-timelines` (`get-personal-timeline`) and
//! `t-timelines-expired` (the `tc-personal` clause of `failed-access`, also
//! carried by `t-access-inert`); the setup endpoints are sections 8.6, 11, 12,
//! 13 and 14 (`t-register-fresh`, `t-login-success`, `t-logout`,
//! `t-publish-post`, `t-publish-reply`, `t-delete`, `t-follow`,
//! `t-unfollow`). Section 16 states what the *flow* adds on top of those
//! single-step equations — the sequence statement `wfp-seq` over
//! `WFPersonal`, the inertness of the read and of the expired read
//! (`wf-personal-inert`, `wf-personal-expired-inert`), and the answer
//! equation of a read step over the sequence (`wf-personal-answer`,
//! `wf-personal-expired-answer`) — which is what the per-step "the stored
//! world equals the modelled one" check below verifies.
//!
//! The timeline's order is the stored `timelines` table's `seq` order
//! (`World.newest-first`, `seq = pid` since `publish`), the filter runs first
//! and `take n` last (`get-personal-timeline` composes
//! `take n ∘ filterᵇ (follows-post-author user) ∘ filter (can-read-post sid)
//! ∘ World.newest-first`), and the read leaves every table alone. The restart
//! checks are transport contracts of the reentrancy the loop requires
//! (`boot-dbⁿ-idem`, `boot-preserves-data` in section 1), not spec `∀`s.
//!
//! # The pre-state fixture
//!
//! `register` always stores `everyone` (`create-account`), so a
//! followers-only account cannot be produced by the flow itself: `carol` is
//! seeded with a followers-only default before the server serves — the same
//! convention as `make_followers_only` in `src/step.rs:588`, a fixture of
//! the pre-state, not a Step. The fixture is what makes the read's two
//! filters differ observably: `can-read-post` alone would let a reader see
//! every live `everyone` post, and `follows-post-author` is what restricts
//! the list to the authors the reader follows.
//!
//! Unlike the global timeline, the personal timeline has **no** anonymous
//! form and **no** author exemption: a post is on the reader's list exactly
//! when it is readable for the session and the reader follows its author —
//! the reader's own posts only once the reader follows itself.
//!
//! Post and session ids start at one: `AUTOINCREMENT` counts from one, so
//! the model's `next_pid`/`next_sid` mirror the stored ids one for one.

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
use formal_twitter::request::{Action, LoginToken, ParseError, TweetId, parse_action};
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
/// posts the auth and setup endpoints and the endpoint under test — the
/// private timeline's two lines `show tk` and `show len`
/// (`Interface.agda:162-171`).
fn body_lines(a: &Action) -> (&'static str, Vec<String>) {
	let n = |x: i32| x.to_string();
	match a {
		Action::Signup(u, p) => ("signup", vec![u.clone(), p.clone()]),
		Action::Login(u, p) => ("login", vec![u.clone(), p.clone()]),
		Action::Logout(LoginToken(tk)) => ("logout", vec![n(*tk)]),
		Action::PostTweet(LoginToken(tk), txt) => ("post-tweet", vec![n(*tk), txt.clone()]),
		Action::PostReply(LoginToken(tk), txt, TweetId(twt)) => {
			("post-reply", vec![n(*tk), txt.clone(), n(*twt)])
		}
		Action::DeleteTweet(LoginToken(tk), TweetId(twt)) => {
			("delete-tweet", vec![n(*tk), n(*twt)])
		}
		Action::Follow(LoginToken(tk), u) => ("follow-user", vec![n(*tk), u.clone()]),
		Action::Unfollow(LoginToken(tk), u) => ("unfollow-user", vec![n(*tk), u.clone()]),
		Action::PrivateTimeline(LoginToken(tk), len) => {
			("private-timeline", vec![n(*tk), n(*len as i32)])
		}
		Action::GlobalTimeline(..)
		| Action::GetTweet(..)
		| Action::Like(..)
		| Action::Unlike(..) => panic!("the private-timeline flow posts none of these: {a:?}"),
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
// The server under test: the private-timeline flow's routes, executing on a
// file database
// ---------------------------------------------------------------------------

/// The status and JSON body `to-output ∘ to-response` of `Interface.agda`
/// prescribes for an [`Outcome`]: `success` is `ok` (200 and no body at
/// all), the failures answer the error bodies of `to-response` under their
/// own status, and the issued session, the created post and the returned
/// post answer the JSON objects `to-response` spells out. The session and
/// post ids are quoted strings, exactly as `"{\"session_token\": \"" ++ show
/// tk ++ "\"}"` writes them; the timeline's ids are *unquoted* JSON numbers,
/// exactly as `show-tweets` (`Interface.agda:219`) joins them with `show`.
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
api_route!(post_tweet, "/api/post-tweet");
api_route!(post_reply, "/api/post-reply");
api_route!(delete_tweet, "/api/delete-tweet");
api_route!(follow_user, "/api/follow-user");
api_route!(unfollow_user, "/api/unfollow-user");
api_route!(private_timeline, "/api/private-timeline");

/// The endpoints the flow needs: the three auth endpoints to establish
/// accounts and sessions (and to revoke one), the post endpoints to build a
/// world to read (a top-level post, a reply, a delete), the follow endpoints
/// to drive both read filters of the personal timeline — `can-read-post` and
/// `follows-post-author` — and the endpoint under test.
fn pt_app() -> Rocket<Build> {
	rocket::build().mount(
		"/",
		routes![
			signup,
			login,
			logout,
			post_tweet,
			post_reply,
			delete_tweet,
			follow_user,
			unfollow_user,
			private_timeline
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
	/// `posts`: id → the stored post (tombstones included).
	posts: BTreeMap<i32, PtPost>,
	/// `follows`: the stored (follower, followee) edges.
	follows: BTreeSet<(String, String)>,
	/// `likes`: post id → the stored likers (the flow never likes, so this
	/// stays empty — the comparison pins that too).
	likes: BTreeMap<i32, BTreeSet<String>>,
	/// `timelines`: post id → its `seq` (one entry per stored post, kept
	/// across a delete — a tombstone is a status flip, not a removal).
	timelines: BTreeMap<i32, i32>,
}

/// A stored post: `posts.author`, `posts.text`, `posts.visibility` (0
/// `everyone`, 1 `followers-only`), `posts.status` (0 `live`, 1 `deleted`)
/// and `posts.parent`.
#[derive(Clone, Debug, PartialEq, Eq)]
struct PtPost {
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
					PtPost {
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

/// The model of the spec's `Step` constructors the private-timeline flow
/// drives: an account is a username, its password and its default
/// visibility, a session an id, its user and its revoked flag, a post the
/// stored fields, an edge the (follower, followee) pair, and ids are handed
/// out by counters. Written from the `Step` constructors — `new-post`,
/// `new-reply`, `delete-post`, `follow-user`, `unfollow-user`,
/// `get-personal-timeline`, `failed-access` — not from the code.
#[derive(Clone, Debug)]
struct PtModel {
	accounts: BTreeMap<String, (String, i32)>,
	sessions: BTreeMap<i32, (String, bool)>,
	posts: BTreeMap<i32, PtPost>,
	follows: BTreeSet<(String, String)>,
	likes: BTreeMap<i32, BTreeSet<String>>,
	timelines: BTreeMap<i32, i32>,
	next_pid: i32,
	next_sid: i32,
}

impl PtModel {
	/// The pre-state: `carol` exists with a followers-only default, written
	/// before serving — the same convention as `make_followers_only` in
	/// `src/step.rs:588`, a fixture of the pre-state, not a Step. The
	/// `accounts` table has no `AUTOINCREMENT` id, so the counters still
	/// start at one.
	fn new() -> Self {
		Self {
			accounts: BTreeMap::from([("carol".to_string(), ("pw0".to_string(), 1))]),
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

	/// `can-read-post`: a valid session, a stored post that is live, and
	/// either `everyone` visibility or `followers-only` with the session's
	/// user following the post's author. The spec has no author exemption.
	fn can_read(&self, sid: i32, pid: i32) -> bool {
		let Some(user) = self.valid(sid) else {
			return false;
		};
		let Some(post) = self.posts.get(&pid) else {
			return false;
		};
		post.status == 0
			&& (post.visibility == 0 || self.follows.contains(&(user, post.author.clone())))
	}

	/// `follows-post-author`: the post exists and the user follows its
	/// author — the second filter of the personal timeline, on top of
	/// `can-read-post`.
	fn follows_author(&self, user: &str, pid: i32) -> bool {
		self.posts.get(&pid).is_some_and(|post| {
			self.follows
				.contains(&(user.to_string(), post.author.clone()))
		})
	}

	/// `create-account` / `failed-create-account`.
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

	/// `successful-post` / `successful-reply` / `failed-reply` /
	/// `failed-access`: a top-level post takes the account's default
	/// visibility (`new-post`), a reply the parent's (`new-reply`: an
	/// `everyone` parent passes the default through, a `followers-only`
	/// parent forces `followers-only`), and the post is stored live under a
	/// fresh id with its timeline entry (`seq = pid`, the order
	/// `World.newest-first` reads).
	fn publish(&mut self, sid: i32, text: &str, parent: Option<i32>) -> Outcome {
		let Some(user) = self.valid(sid) else {
			return Outcome::Expired;
		};
		let default = self
			.accounts
			.get(&user)
			.expect("a valid session has an account")
			.1;
		let visibility = match parent {
			None => default,
			Some(ppid) => {
				if !self.can_read(sid, ppid) {
					return Outcome::Denied;
				}
				let ppost = self
					.posts
					.get(&ppid)
					.expect("can-read-post implies the post exists");
				if ppost.visibility == 1 { 1 } else { default }
			}
		};
		let pid = self.next_pid;
		self.next_pid += 1;
		self.posts.insert(
			pid,
			PtPost {
				author: user,
				text: text.to_string(),
				visibility,
				status: 0,
				parent,
			},
		);
		self.timelines.insert(pid, pid);
		Outcome::CreatedPost(pid)
	}

	/// `delete-post` / `failed-delete-not-author` /
	/// `failed-delete-non-existant-post` / `failed-access`: the author flips
	/// `posts.status` to the tombstone. The row and its timeline entry stay
	/// — `delete-post` changes the status and nothing else — so a deleted
	/// post drops out of the read predicates only.
	fn delete(&mut self, sid: i32, pid: i32) -> Outcome {
		let Some(user) = self.valid(sid) else {
			return Outcome::Expired;
		};
		match self.posts.get(&pid) {
			None => return Outcome::Denied,
			Some(post) => {
				if post.author != user {
					return Outcome::Denied;
				}
			}
		}
		if let Some(post) = self.posts.get_mut(&pid) {
			post.status = 1;
		}
		Outcome::Success
	}

	/// `follow-user` / `failed-access`, and the schema's foreign keys: an
	/// unregistered followee is `Denied` (documented deviation). The edge
	/// set is set-like (`add-follower` is idempotent).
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
	/// was.
	fn unfollow(&mut self, sid: i32, followee: &str) -> Outcome {
		let Some(user) = self.valid(sid) else {
			return Outcome::Expired;
		};
		self.follows.remove(&(user, followee.to_string()));
		Outcome::Success
	}

	/// `get-personal-timeline` / `failed-access`: the spec composes `take n`
	/// after both filters of the `newest-first` list — `take n ∘ filterᵇ
	/// (follows-post-author user) ∘ filter (can-read-post sid) ∘
	/// World.newest-first` (`Twitter.agda:559-566`) — so the filters run
	/// first and the truncation last. `newest-first` is the timeline's `seq`
	/// order; `publish` stores `seq = pid` and ids are monotonic, so it is
	/// the id order, descending. The session must be valid, else `expired`.
	fn personal_timeline(&self, sid: i32, n: usize) -> Outcome {
		if self.valid(sid).is_none() {
			return Outcome::Expired;
		}
		let user = self.valid(sid).expect("the session is valid");
		let newest_first: Vec<i32> = self.timelines.keys().copied().rev().collect();
		Outcome::ReturnedTimeline(
			newest_first
				.into_iter()
				.filter(|pid| self.can_read(sid, *pid) && self.follows_author(&user, *pid))
				.take(n)
				.collect(),
		)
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
		let mut conn =
			connect(&db.path).unwrap_or_else(|e| panic!("cannot open {}: {e}", db.path.display()));
		// The pre-state fixture: `carol` exists with a followers-only
		// default, written before serving — the same convention as
		// `make_followers_only` in `src/step.rs:588`, a fixture of the
		// pre-state, not a Step. `OR IGNORE`: a restart re-runs this seed
		// over the same file, and the flow never modifies the account row
		// (no endpoint changes a password or a default), so the re-seed is
		// a no-op on the reopened database.
		sql_query(
			"INSERT OR IGNORE INTO accounts (username, password, default_visibility) VALUES (?, ?, ?)",
		)
		.bind::<Text, _>("carol")
		.bind::<Text, _>("pw0")
		.bind::<Integer, _>(1)
		.execute(&mut conn)
		.expect("the carol fixture stores");
		let reader =
			connect(&db.path).unwrap_or_else(|e| panic!("cannot open {}: {e}", db.path.display()));
		let client = Client::tracked(pt_app().manage(Arc::new(Mutex::new(conn))))
			.await
			.expect("the local client cannot launch the private-timeline server");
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

	async fn post_tweet(&self, sid: i32, text: &str) -> (Status, Option<Value>) {
		let lines = vec![sid.to_string(), text.to_string()];
		self.call("post-tweet", &unlines_crlf(&lines)).await
	}

	async fn post_reply(&self, sid: i32, text: &str, pid: i32) -> (Status, Option<Value>) {
		let lines = vec![sid.to_string(), text.to_string(), pid.to_string()];
		self.call("post-reply", &unlines_crlf(&lines)).await
	}

	async fn delete_tweet(&self, sid: i32, pid: i32) -> (Status, Option<Value>) {
		let lines = vec![sid.to_string(), pid.to_string()];
		self.call("delete-tweet", &unlines_crlf(&lines)).await
	}

	async fn follow(&self, sid: i32, followee: &str) -> (Status, Option<Value>) {
		let lines = vec![sid.to_string(), followee.to_string()];
		self.call("follow-user", &unlines_crlf(&lines)).await
	}

	async fn unfollow(&self, sid: i32, followee: &str) -> (Status, Option<Value>) {
		let lines = vec![sid.to_string(), followee.to_string()];
		self.call("unfollow-user", &unlines_crlf(&lines)).await
	}

	/// The endpoint under test: the two lines `show tk` and `show len`
	/// (`Interface.agda:162-171`).
	async fn private_timeline(&self, sid: i32, n: usize) -> (Status, Option<Value>) {
		let lines = vec![sid.to_string(), n.to_string()];
		self.call("private-timeline", &unlines_crlf(&lines)).await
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

/// The users the flow signs up and logs in with: a small pool, so
/// duplicates, wrong passwords and repeated logins all show up. `carol` is
/// the seeded followers-only fixture (password `pw0`).
const USERS: [&str; 3] = ["alice", "bob", "carol"];
const PASSWORDS: [&str; 3] = ["pw0", "pw1", ""];

/// The texts the flow posts: one of them carries a CRLF itself, so the
/// remainder logic of the post-tweet and post-reply bodies is exercised.
const TEXTS: [&str; 4] = ["hello", "world", "a\r\nb", ""];

/// A session id the flow has issued, or one it has not (an out-of-range
/// index resolves to an unused id, the `failed-access` on `unused`).
fn sid_of(index: i32, sids: &[i32]) -> i32 {
	if index < 0 || index as usize >= sids.len() {
		9999
	} else {
		sids[index as usize]
	}
}

/// A post id the flow has issued, or one it has not (an out-of-range index
/// resolves to an unused id: a delete of it is `failed-delete-non-existant-post`,
/// a reply to it a `failed-reply`).
fn pid_of(index: i32, pids: &[i32]) -> i32 {
	if index < 0 || index as usize >= pids.len() {
		9999
	} else {
		pids[index as usize]
	}
}

/// An index: either in `0..6` — naming an id the flow may have issued — or
/// negative, which resolves to the unused id `9999`.
fn gen_idx(g: &mut Gen) -> i32 {
	if bool::arbitrary(g) {
		(i64::arbitrary(g).rem_euclid(6)) as i32 - 1
	} else {
		(usize::arbitrary(g) % 6) as i32
	}
}

/// One step of the flow, with its session and post ids as indices into the
/// ids issued so far; a negative index means "not issued" and resolves to the
/// unused id `9999`. The read under test always carries a token — the
/// personal timeline has no anonymous form.
#[derive(Clone, Debug)]
enum PtCmd {
	Signup(usize, usize),
	Login(usize, usize),
	Logout(i32),
	Publish(i32, usize, i32),
	Delete(i32, i32),
	Follow(i32, usize),
	Unfollow(i32, usize),
	Private(i32, usize),
}

impl PtCmd {
	fn to_action(&self, sids: &[i32], pids: &[i32]) -> Action {
		match self {
			PtCmd::Signup(u, p) => Action::Signup(USERS[*u].to_string(), PASSWORDS[*p].to_string()),
			PtCmd::Login(u, p) => Action::Login(USERS[*u].to_string(), PASSWORDS[*p].to_string()),
			PtCmd::Logout(sid) => Action::Logout(LoginToken(sid_of(*sid, sids))),
			PtCmd::Publish(sid, txt, parent) => {
				let tk = LoginToken(sid_of(*sid, sids));
				let txt = TEXTS[*txt].to_string();
				match *parent {
					p if p < 0 => Action::PostTweet(tk, txt),
					p => Action::PostReply(tk, txt, TweetId(pid_of(p, pids))),
				}
			}
			PtCmd::Delete(sid, pid) => {
				Action::DeleteTweet(LoginToken(sid_of(*sid, sids)), TweetId(pid_of(*pid, pids)))
			}
			PtCmd::Follow(sid, u) => {
				Action::Follow(LoginToken(sid_of(*sid, sids)), USERS[*u].to_string())
			}
			PtCmd::Unfollow(sid, u) => {
				Action::Unfollow(LoginToken(sid_of(*sid, sids)), USERS[*u].to_string())
			}
			PtCmd::Private(sid, n) => Action::PrivateTimeline(LoginToken(sid_of(*sid, sids)), *n),
		}
	}

	/// The same step through the model of the spec.
	fn apply(&self, model: &mut PtModel, sids: &[i32], pids: &[i32]) -> Outcome {
		match self {
			PtCmd::Signup(u, p) => model.signup(USERS[*u], PASSWORDS[*p]),
			PtCmd::Login(u, p) => model.login(USERS[*u], PASSWORDS[*p]),
			PtCmd::Logout(sid) => model.logout(sid_of(*sid, sids)),
			PtCmd::Publish(sid, txt, parent) => {
				let parent = (*parent >= 0).then(|| pid_of(*parent, pids));
				model.publish(sid_of(*sid, sids), TEXTS[*txt], parent)
			}
			PtCmd::Delete(sid, pid) => model.delete(sid_of(*sid, sids), pid_of(*pid, pids)),
			PtCmd::Follow(sid, u) => model.follow(sid_of(*sid, sids), USERS[*u]),
			PtCmd::Unfollow(sid, u) => model.unfollow(sid_of(*sid, sids), USERS[*u]),
			PtCmd::Private(sid, n) => model.personal_timeline(sid_of(*sid, sids), *n),
		}
	}
}

impl Arbitrary for PtCmd {
	fn arbitrary(g: &mut Gen) -> Self {
		match usize::arbitrary(g) % 8 {
			0 => PtCmd::Signup(
				usize::arbitrary(g) % USERS.len(),
				usize::arbitrary(g) % PASSWORDS.len(),
			),
			1 => PtCmd::Login(
				usize::arbitrary(g) % USERS.len(),
				usize::arbitrary(g) % PASSWORDS.len(),
			),
			2 => PtCmd::Logout(gen_idx(g)),
			3 => PtCmd::Publish(gen_idx(g), usize::arbitrary(g) % TEXTS.len(), gen_idx(g)),
			4 => PtCmd::Delete(gen_idx(g), gen_idx(g)),
			5 => PtCmd::Follow(gen_idx(g), usize::arbitrary(g) % USERS.len()),
			6 => PtCmd::Unfollow(gen_idx(g), usize::arbitrary(g) % USERS.len()),
			_ => PtCmd::Private(
				gen_idx(g),
				// A small `n`: the wire `Nat` is decoded as an `i32` and
				// used as a `usize`, and the interesting edge is the
				// truncation of a list that is usually shorter.
				usize::arbitrary(g) % 9,
			),
		}
	}
}

/// A generated flow: the steps, and the point at which the database is
/// closed and reopened (`None` for a flow that never restarts).
#[derive(Clone, Debug)]
struct Scenario {
	actions: Vec<PtCmd>,
	cut: Option<usize>,
}

impl Arbitrary for Scenario {
	fn arbitrary(g: &mut Gen) -> Self {
		let actions: Vec<PtCmd> = (0..usize::arbitrary(g) % 14)
			.map(|_| PtCmd::arbitrary(g))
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
	let mut flow = Flow::new("private-timeline-flow").await;
	let mut model = PtModel::new();
	let mut sids: Vec<i32> = Vec::new();
	let mut pids: Vec<i32> = Vec::new();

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
		let action = cmd.to_action(&sids, &pids);
		let (route, lines) = body_lines(&action);
		let body = unlines_crlf(&lines);
		let before = flow.state();
		let expected = cmd.apply(&mut model, &sids, &pids);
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
		// `wf-login-issues-unused` under the `wf-fresh` invariant.
		if let Outcome::IssuedSession(sid) = expected
			&& before.sessions.contains_key(&sid)
		{
			return Err(format!(
				"{ctx}: the session id {sid} was used before the step"
			));
		}
		// `successful-post`'s premise `post-at before pid ≡ unused`: the id
		// it issues was not in the store before the step. Proof:
		// `wf-publish-issues-unused` under the `wf-fresh-pid` invariant.
		if let Outcome::CreatedPost(pid) = expected
			&& before.posts.contains_key(&pid)
		{
			return Err(format!("{ctx}: the post id {pid} was used before the step"));
		}
		if let Outcome::IssuedSession(sid) = expected {
			sids.push(sid);
		}
		if let Outcome::CreatedPost(pid) = expected {
			pids.push(pid);
		}
		// The stored world equals the modelled one after every step, which
		// is also what makes `failed-access`'s "world unchanged" clause hold
		// — an expired `private-timeline` read answers it and leaves the
		// world untouched (`wf-personal-expired-inert`, section 16.2) — and
		// what makes the read itself leave the world alone
		// (`wf-personal-inert`): the answer the step gives is the
		// `t-take n (t-filter? (t-follows-author? …) (t-filter? …))` list of
		// section 8.6 over the sequence store (`wf-personal-answer`, section
		// 16.3), which is exactly the wire comparison above.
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
// Properties (proofs in ImplProofs.agda sections 8, 9, 10, 11, 12, 13, 14 and 16)
// ---------------------------------------------------------------------------

quickcheck! {
	/// The private-timeline flow over the wire: a random sequence of signup,
	/// login, logout, post-tweet, post-reply, delete-tweet, follow-user,
	/// unfollow-user and private-timeline (a small `n`), dispatched over the
	/// local client to a server that executes on a database file. Every
	/// answer is the `Step` constructor the model prescribes, on the wire
	/// `to-output ∘ to-response` maps it to; every issued post and session id
	/// was unused before the step; the stored accounts, sessions, posts,
	/// follows, likes and timelines equal the modelled ones after every step
	/// — so an expired `private-timeline` read answers `failed-access` and
	/// leaves the world unchanged, the read leaves the world alone, and the
	/// timeline answer is the `take n` of the `follows-post-author` filter of
	/// the `can-read-post` filter of the `newest-first` list the spec composes.
	/// Proofs: `wd-private-timeline`, `fi-private-timeline`,
	/// `w-from-input (wa-private-timeline …)` (sections 9, 10) for the wire
	/// half, `t-timelines`, `t-timelines-expired` and the `tc-personal`
	/// clause of `t-access-inert` (section 8.6) for the read steps, the
	/// setup endpoints' `t-register-fresh`, `t-login-success`, `t-logout`,
	/// `t-publish-post`, `t-publish-reply`, `t-delete`, `t-follow`,
	/// `t-unfollow` (sections 8, 11, 12, 13, 14), and section 16:
	/// `wf-personal-inert`, `wf-personal-expired-inert`,
	/// `wf-personal-answer`, `wf-personal-expired-answer`, the sequence
	/// statement `wfp-seq` over `WFPersonal`.
	fn prop_private_timeline_flow(sc: Scenario) -> bool {
		run_sync(run(&sc, false)).unwrap_or_else(|e| panic!("{e}"));
		true
	}

	/// The same flow with the database closed and reopened halfway: the new
	/// server instance reads the accounts, sessions, posts, follow edges and
	/// timeline entries the flow already left behind — including the revoked
	/// sessions a `logout` flipped and the post ids the `AUTOINCREMENT`
	/// counter has spent — and the rest of the sequence behaves exactly as if
	/// the restart had not happened. The reentrancy is the loop's contract
	/// (`boot-dbⁿ-idem`, `boot-preserves-data`, section 1); the steps after
	/// the restart are proved by the same lemmas as above.
	fn prop_private_timeline_flow_restarts(sc: Scenario) -> bool {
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

/// The `expired` wire: 401 with the error body `to-response` prescribes.
fn expired() -> (Status, Option<Value>) {
	(
		Status::Unauthorized,
		Some(serde_json::json!({ "error": "session_expired" })),
	)
}

/// The `returned-timeline` wire: `200` with the timeline body `to-response`
/// prescribes — the ids as unquoted JSON numbers, exactly as `show-tweets`
/// (`Interface.agda:219`) joins them with `show`.
fn timeline(xs: Vec<i32>) -> (Status, Option<Value>) {
	(Status::Ok, Some(serde_json::json!({ "timeline": xs })))
}

/// Sign up `username`/`password` and log in, returning the session id.
async fn login_with(flow: &Flow, username: &str, password: &str) -> i32 {
	flow.signup(username, password).await;
	let (_status, json) = flow.login(username, password).await;
	issued_sid(&json)
}

#[rocket::async_test]
async fn only_followed_authors_posts_are_listed_newest_first() {
	let flow = Flow::new("pt-follows").await;
	let alice = login_with(&flow, "alice", "pw").await;
	let bob = login_with(&flow, "bob", "pw").await;
	let carol = login_with(&flow, "carol", "pw0").await;

	// Three posts: `own` (alice, public), `bobs` (bob, public) and `secret`
	// (carol, the followers-only fixture). Proof: `t-publish-post`.
	let (_status, json) = flow.post_tweet(alice, "own").await;
	let own = issued_pid(&json);
	let (_status, json) = flow.post_tweet(bob, "bobs").await;
	let bobs = issued_pid(&json);
	let (_status, json) = flow.post_tweet(carol, "secret").await;
	let secret = issued_pid(&json);
	assert_eq!(flow.state().posts[&secret].visibility, 1);

	// `get-personal-timeline`: alice follows nobody, so her timeline is
	// empty — her *own* post is not on it either, the spec's
	// `follows-post-author` having no author exemption. Proof:
	// `t-timelines`, `wf-personal-answer`.
	let (status, json) = flow.private_timeline(alice, 10).await;
	assert_eq!((status, json), timeline(vec![]), "alice follows nobody");

	// Following herself is enough for her own post: `filterᵇ
	// (follows-post-author user)` keeps it. Proof: `t-follow`,
	// `wf-follow-success`, then `t-timelines`.
	let (status, json) = flow.follow(alice, "alice").await;
	assert_eq!((status, json), ok(), "follow self");
	let (status, json) = flow.private_timeline(alice, 10).await;
	assert_eq!((status, json), timeline(vec![own]), "self-followed");

	// bob's public post joins once alice follows bob — newest first, so it
	// precedes her older one. Proof: `t-follow`, then `t-timelines`.
	let (status, json) = flow.follow(alice, "bob").await;
	assert_eq!((status, json), ok(), "follow bob");
	let (status, json) = flow.private_timeline(alice, 10).await;
	assert_eq!(
		(status, json),
		timeline(vec![bobs, own]),
		"after following bob"
	);

	// carol's followers-only post needs both filters: `can-read-post`
	// (alice follows the author) *and* `follows-post-author`. Proof:
	// `t-follow`, `t-timelines`, `post-is-private`.
	let (status, json) = flow.follow(alice, "carol").await;
	assert_eq!((status, json), ok(), "follow carol");
	let (status, json) = flow.private_timeline(alice, 10).await;
	assert_eq!(
		(status, json),
		timeline(vec![secret, bobs, own]),
		"after following carol"
	);

	// Unfollowing bob drops his post again, and the two rest stay. Proof:
	// `t-unfollow`, `wf-unfollow-success`, then `t-timelines`.
	let (status, json) = flow.unfollow(alice, "bob").await;
	assert_eq!((status, json), ok(), "unfollow bob");
	let (status, json) = flow.private_timeline(alice, 10).await;
	assert_eq!(
		(status, json),
		timeline(vec![secret, own]),
		"after unfollowing bob"
	);

	// The reads left the world untouched: no table moved. Proof:
	// `wf-personal-inert`.
	let before_reads = flow.state();
	flow.private_timeline(alice, 10).await;
	assert_eq!(flow.state(), before_reads);
	flow.shutdown().await;
}

#[rocket::async_test]
async fn private_timeline_take_n_edges() {
	let flow = Flow::new("pt-take").await;
	let alice = login_with(&flow, "alice", "pw").await;
	// alice follows herself, so her own three posts are all on her list.
	let (status, json) = flow.follow(alice, "alice").await;
	assert_eq!((status, json), ok(), "follow self");
	let mut pids = Vec::new();
	for i in 0..3 {
		let (_status, json) = flow.post_tweet(alice, &format!("p{i}")).await;
		pids.push(issued_pid(&json));
	}
	let (p1, p2, p3) = (pids[0], pids[1], pids[2]);

	// `take n` of the filtered list: `n = 0` is the empty list, `n = 1` the
	// newest only, and `n` beyond the count all of them, newest first. The
	// filters run first and the truncation last — the spec composes `take n`
	// after both filters (`Twitter.agda:559-566`). Proof: `t-timelines`,
	// `wf-personal-answer`.
	let (status, json) = flow.private_timeline(alice, 0).await;
	assert_eq!((status, json), timeline(vec![]), "n = 0");
	let (status, json) = flow.private_timeline(alice, 1).await;
	assert_eq!((status, json), timeline(vec![p3]), "n = 1");
	let (status, json) = flow.private_timeline(alice, 2).await;
	assert_eq!((status, json), timeline(vec![p3, p2]), "n = 2");
	let (status, json) = flow.private_timeline(alice, 10).await;
	assert_eq!(
		(status, json),
		timeline(vec![p3, p2, p1]),
		"n beyond the count"
	);

	// The truncation counts kept entries, not stored ones: a reader who
	// follows nobody keeps none however large `n` is. Proof: `t-timelines`,
	// `t-follows-author?` on an empty follow set.
	let bob = login_with(&flow, "bob", "pw").await;
	let (status, json) = flow.private_timeline(bob, 10).await;
	assert_eq!((status, json), timeline(vec![]), "bob follows nobody");
	flow.shutdown().await;
}

#[rocket::async_test]
async fn deleted_posts_drop_out_of_the_personal_timeline() {
	let flow = Flow::new("pt-delete").await;
	let alice = login_with(&flow, "alice", "pw").await;
	let (status, json) = flow.follow(alice, "alice").await;
	assert_eq!((status, json), ok(), "follow self");
	let (_status, json) = flow.post_tweet(alice, "doomed").await;
	let doomed = issued_pid(&json);
	let (_status, json) = flow.post_tweet(alice, "kept").await;
	let kept = issued_pid(&json);

	// `delete-post`: the author's post becomes a tombstone. Proof: `t-delete`.
	let (status, json) = flow.delete_tweet(alice, doomed).await;
	assert_eq!((status, json), ok(), "delete");
	// The tombstone stays on the timeline: a status flip, not a removal —
	// `delete-post` changes the status and nothing else. Proof: `t-delete`,
	// `wf-delete-tombstone` (the `ts-tls` unchanged clause).
	assert_eq!(flow.state().timelines.get(&doomed), Some(&doomed));

	// The read drops it: `can-read-post` requires a live post. Proof:
	// `t-timelines` (the deleted post fails the filter).
	let (status, json) = flow.private_timeline(alice, 10).await;
	assert_eq!((status, json), timeline(vec![kept]), "after the delete");

	// The read left the world alone: the tombstone is still stored. Proof:
	// `wf-personal-inert`.
	let state = flow.state();
	assert_eq!(state.posts[&doomed].status, 1);
	assert!(state.timelines.contains_key(&doomed));
	flow.shutdown().await;
}

#[rocket::async_test]
async fn reply_to_a_followers_only_parent_is_followers_only() {
	let flow = Flow::new("pt-reply").await;
	let alice = login_with(&flow, "alice", "pw").await;
	let carol = login_with(&flow, "carol", "pw0").await;

	// carol's followers-only post (the fixture's default visibility).
	// Proof: `t-publish-post`.
	let (_status, json) = flow.post_tweet(carol, "secret").await;
	let secret = issued_pid(&json);

	// alice follows carol so she can read the parent — a reply to an
	// unreadable post is `failed-reply` otherwise. Proof: `t-follow`,
	// `t-read-post` under `post-is-private`.
	let (status, json) = flow.follow(alice, "carol").await;
	assert_eq!((status, json), ok(), "follow carol");

	// `new-reply`: a reply to a followers-only parent is followers-only —
	// even though alice's account default is `everyone`. Proof:
	// `t-publish-reply`, `wf-reply-followers-only-parent-vis`.
	let (_status, json) = flow.post_reply(alice, "answer", secret).await;
	let answer = issued_pid(&json);
	assert_eq!(flow.state().posts[&answer].visibility, 1);

	// alice follows carol but not herself, so her timeline carries the
	// parent — a post of a followed author, readable — and not her own
	// reply: `follows-post-author` has no author exemption. Proof:
	// `t-timelines`.
	let (status, json) = flow.private_timeline(alice, 10).await;
	assert_eq!(
		(status, json),
		timeline(vec![secret]),
		"alice follows carol only"
	);
	let (status, json) = flow.private_timeline(carol, 10).await;
	assert_eq!(
		(status, json),
		timeline(vec![]),
		"carol's timeline: she follows nobody, and her own post is hers alone"
	);

	// Following herself puts her own followers-only reply on her list too,
	// newest first. Proof: `t-follow`, then `t-timelines`.
	let (status, json) = flow.follow(alice, "alice").await;
	assert_eq!((status, json), ok(), "follow self");
	let (status, json) = flow.private_timeline(alice, 10).await;
	assert_eq!(
		(status, json),
		timeline(vec![answer, secret]),
		"alice's timeline: she follows both authors"
	);

	// bob follows neither author, so neither post is on his list even
	// though the parent is followers-only and his own post is not one.
	let bob = login_with(&flow, "bob", "pw").await;
	let (_status, json) = flow.post_tweet(bob, "bobs own").await;
	let _bobs = issued_pid(&json);
	let (status, json) = flow.private_timeline(bob, 10).await;
	assert_eq!((status, json), timeline(vec![]), "bob's timeline");
	flow.shutdown().await;
}

#[rocket::async_test]
async fn invalid_session_answers_expired_and_leaves_the_world_unchanged() {
	let flow = Flow::new("pt-expired").await;
	let alice = login_with(&flow, "alice", "pw").await;
	let (status, json) = flow.follow(alice, "alice").await;
	assert_eq!((status, json), ok(), "follow self");
	let (_status, json) = flow.post_tweet(alice, "hello").await;
	let pid = issued_pid(&json);
	let before = flow.state();

	// `failed-access`: an unused session id answers `expired`, whatever `n`
	// is, and the world is untouched. The endpoint has no anonymous form, so
	// there is no token-less read to compare against. Proof:
	// `t-timelines-expired`, the `tc-personal` clause of `t-access-inert`,
	// `wf-personal-expired-inert`, `wf-personal-expired-answer`.
	let (status, json) = flow.private_timeline(9999, 5).await;
	assert_eq!((status, json), expired(), "unused session");
	assert_eq!(flow.state(), before);

	// A revoked session is invalid too: `logout` flips the row's flag, and
	// the id answers `expired` for the rest of the flow. Proof: `t-logout`,
	// `wf-logout-invalidates` (section 11), `wf-read-after-logout`
	// (section 11), `t-timelines-expired`.
	let (status, json) = flow.logout(alice).await;
	assert_eq!((status, json), ok(), "logout");
	let revoked = flow.state();
	let (status, json) = flow.private_timeline(alice, 5).await;
	assert_eq!((status, json), expired(), "revoked session");
	assert_eq!(flow.state(), revoked);

	// The revoked session's row is kept — `logout` flips the flag, the id
	// stays used (`only-used-sids`). Proof: `t-logout`, `wf-revoke-fresh`
	// (section 11).
	assert_eq!(
		revoked.sessions.get(&alice),
		Some(&("alice".to_string(), true))
	);

	// A fresh session for the same user reads again, with the same filter.
	// Proof: `t-login-success`, then `t-timelines`.
	let fresh = login_with(&flow, "alice", "pw").await;
	let (status, json) = flow.private_timeline(fresh, 5).await;
	assert_eq!((status, json), timeline(vec![pid]), "valid session");
	flow.shutdown().await;
}

#[rocket::async_test]
async fn empty_world_answers_empty_timeline() {
	let flow = Flow::new("pt-empty").await;
	// The pre-state — only the carol fixture, no posts — answers the empty
	// timeline for a valid session. Proof: `t-timelines` on the empty
	// `ts-tls`.
	let carol = login_with(&flow, "carol", "pw0").await;
	let (status, json) = flow.private_timeline(carol, 5).await;
	assert_eq!((status, json), timeline(vec![]), "on the empty world");
	let (status, json) = flow.private_timeline(carol, 0).await;
	assert_eq!((status, json), timeline(vec![]), "n = 0 on the empty world");
	flow.shutdown().await;
}

#[rocket::async_test]
async fn malformed_bodies_are_rejected() {
	let flow = Flow::new("pt-bad-body").await;
	// Transport contracts, not spec `∀`s: `to-request` only emits a
	// well-formed body — exactly two lines, `show tk` and `show len`, both
	// canonical decimals (`Interface.agda:162-171`) — and `Interface.agda`
	// defines no parsing of a malformed request. Proof: section 9's
	// `parseNum2` and its field-count lemmas (`rt-num2`); the full parser
	// contract stays in `tests/request_parsing.rs`.
	// An empty body has no line at all: the endpoint takes exactly two.
	let (status, json) = flow.call("private-timeline", "").await;
	assert_eq!(status, Status::BadRequest, "empty body");
	assert_eq!(
		json.expect("an error body")["error"],
		serde_json::json!("WrongFieldCount"),
		"empty body"
	);
	// One line: the token alone is not enough.
	let (status, json) = flow.call("private-timeline", "1\r\n").await;
	assert_eq!(status, Status::BadRequest, "one line");
	assert_eq!(
		json.expect("an error body")["error"],
		serde_json::json!("WrongFieldCount"),
		"one line"
	);
	// Three lines: the endpoint takes two.
	let (status, json) = flow.call("private-timeline", "1\r\n2\r\n3\r\n").await;
	assert_eq!(status, Status::BadRequest, "three lines");
	assert_eq!(
		json.expect("an error body")["error"],
		serde_json::json!("WrongFieldCount"),
		"three lines"
	);
	// A non-decimal token.
	let (status, json) = flow.call("private-timeline", "x\r\n1\r\n").await;
	assert_eq!(status, Status::BadRequest, "bad token");
	assert_eq!(
		json.expect("an error body")["error"],
		serde_json::json!("BadNumber"),
		"bad token"
	);
	// A two-line body with a bad length.
	let (status, json) = flow.call("private-timeline", "1\r\ny\r\n").await;
	assert_eq!(status, Status::BadRequest, "bad length");
	assert_eq!(
		json.expect("an error body")["error"],
		serde_json::json!("BadNumber"),
		"bad length"
	);
	// A token above the i32 bound.
	let (status, json) = flow.call("private-timeline", "4294967296\r\n1\r\n").await;
	assert_eq!(status, Status::BadRequest, "token out of range");
	assert_eq!(
		json.expect("an error body")["error"],
		serde_json::json!("BadNumber"),
		"token out of range"
	);
	// A negative length is not a canonical decimal either.
	let (status, json) = flow.call("private-timeline", "1\r\n-1\r\n").await;
	assert_eq!(status, Status::BadRequest, "negative length");
	assert_eq!(
		json.expect("an error body")["error"],
		serde_json::json!("BadNumber"),
		"negative length"
	);
	// None of the rejections stored anything.
	let state = flow.state();
	assert_eq!(state.accounts.len(), 1);
	assert!(state.accounts.contains_key("carol"));
	assert!(state.posts.is_empty());
	assert!(state.sessions.is_empty());
	assert!(state.follows.is_empty());
	assert!(state.likes.is_empty());
	assert!(state.timelines.is_empty());
	flow.shutdown().await;
}

#[rocket::async_test]
async fn private_timeline_survives_restart() {
	let flow = Flow::new("pt-restart").await;
	let alice = login_with(&flow, "alice", "pw").await;
	let (status, json) = flow.follow(alice, "alice").await;
	assert_eq!((status, json), ok(), "follow self");
	let (_status, json) = flow.post_tweet(alice, "hello").await;
	let p1 = issued_pid(&json);
	let (_status, json) = flow.post_tweet(alice, "world").await;
	let p2 = issued_pid(&json);
	let before = flow.state();

	// Shut down and serve the same file again: the reopened instance answers
	// the timeline from the persisted file, ids and all — nothing of it lived
	// in the connection that just closed. Reentrancy: `boot-dbⁿ-idem`,
	// `boot-preserves-data` (section 1).
	let flow = flow.restart().await;
	assert_eq!(flow.state(), before);
	let (status, json) = flow.private_timeline(alice, 10).await;
	assert_eq!((status, json), timeline(vec![p2, p1]), "after restart");

	// The follow edge survived too, so the read's second filter still keeps
	// the posts: `follows` is stored, and the reopened server reads it.
	// Proof: `t-follow`, `boot-preserves-data`, then `t-timelines`.
	assert!(
		flow.state()
			.follows
			.contains(&("alice".to_string(), "alice".to_string()))
	);

	// The `take n` edges survive as well. Proof: `boot-preserves-data`,
	// `t-timelines`.
	let (status, json) = flow.private_timeline(alice, 1).await;
	assert_eq!((status, json), timeline(vec![p2]), "n = 1 after restart");
	flow.shutdown().await;
}

#[rocket::async_test]
async fn the_mirrored_routes_are_the_production_routes() {
	// The mirror exists only because the wired server answers parsed
	// commands, not outcomes (`src/server.rs:28-30`). This test pins the
	// mirror against the production `server::rocket()`: the private-timeline
	// endpoint is a production route answering the `Command` `from-input`
	// assigns (`read-personal-timeline tk n`, `Interface.agda:353`) — both
	// wire forms' single equation — and a malformed body is rejected
	// identically by both: the same `parse_action` decision, the same
	// `ApiError`. When the execution task lands and the mirror's handlers
	// are replaced by the production ones, this test keeps passing.
	let flow = Flow::new("pt-parity").await;
	let prod = Client::tracked(server::rocket())
		.await
		.expect("the local client cannot launch the production server");

	let mut model = PtModel::new();
	let actions = [
		Action::Signup("alice".to_string(), "pw".to_string()),
		Action::Login("alice".to_string(), "pw".to_string()),
		Action::PostTweet(LoginToken(1), "hello".to_string()),
		Action::PostReply(LoginToken(1), "hi".to_string(), TweetId(1)),
		Action::Follow(LoginToken(1), "carol".to_string()),
		Action::Unfollow(LoginToken(1), "carol".to_string()),
		Action::DeleteTweet(LoginToken(1), TweetId(1)),
		Action::PrivateTimeline(LoginToken(1), 5),
		Action::PrivateTimeline(LoginToken(1), 0),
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
			Action::PostTweet(LoginToken(sid), txt) => model.publish(*sid, txt, None),
			Action::PostReply(LoginToken(sid), txt, TweetId(ppid)) => {
				model.publish(*sid, txt, Some(*ppid))
			}
			Action::DeleteTweet(LoginToken(sid), TweetId(pid)) => model.delete(*sid, *pid),
			Action::Follow(LoginToken(sid), u) => model.follow(*sid, u),
			Action::Unfollow(LoginToken(sid), u) => model.unfollow(*sid, u),
			Action::PrivateTimeline(LoginToken(sid), n) => model.personal_timeline(*sid, *n),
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

	// A malformed body: both apps answer the same parse rejection.
	for (route, body) in [
		("private-timeline", ""),
		("private-timeline", "1\r\n"),
		("private-timeline", "1\r\n2\r\n3\r\n"),
		("private-timeline", "x\r\n1\r\n"),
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
