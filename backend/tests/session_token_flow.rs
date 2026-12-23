//! Network integration tests for invalid and revoked session tokens over the
//! wire: every authenticated endpoint, against a persistent database file.
//!
//! The eleven endpoints whose `extract-sid` is `just sid`
//! (`Twitter.agda:193-205`) — `post-tweet`, `post-reply`, `delete-tweet`,
//! `like-tweet`, `unlike-tweet`, `follow-user`, `unfollow-user`, the
//! authenticated forms of `get-tweet` and `global-timeline`,
//! `private-timeline` and `logout` — are driven over the local Rocket client
//! with a session id that is **never issued** or **revoked** by a real
//! `logout`, and every request must answer the spec's `failed-access`
//! (`Twitter.agda:464`): `to-output expired = outdated-login-token`
//! (`Interface.agda:240,338`), the 401 body `{"error": "session_expired"}`,
//! with the stored world untouched. The revoked id must additionally keep its
//! row (`logout` flips the flag, the id stays used — `only-used-sids`), and a
//! malformed token field must answer the parser's `BadNumber` /
//! `WrongFieldCount` 400 — the transport contract of section 9, since
//! `to-request` only emits well-formed bodies. Every assertion compares the
//! full stored snapshot before and after, so a failed request is proved to
//! consume nothing — not even an id.
//!
//! # What is wired here, and why
//!
//! `server::rocket()` mounts the thirteen routes but answers the *parsed
//! command* only — executing it against the database is a separate task
//! (`src/server.rs:28-30`). This crate therefore mounts the same thirteen
//! routes over the same production pieces, with the execution stage the
//! wired server will get: [`server::rebuild`] rebuilds the raw request, the
//! production [`parse_action`] decodes it, `Command::from` applies
//! `from-input` (`Interface.agda:346`), and the production [`step::step`]
//! runs the command on a `Mutex<SqliteConnection>` opened from the file.
//! Nothing here reimplements parsing or stepping. The answer on the wire is
//! the spec's own: [`wire_of`] is the `to-output ∘ to-response` equation of
//! `Interface.agda`, and [`Wire`] answers with it. The route table and the
//! parse-error mapping are mirrored from `server.rs`; the parity test
//! `the_mirrored_routes_are_the_production_routes` pins them against the
//! production `server::rocket()`, so the mirror cannot drift from it.
//!
//! # Proofs
//!
//! The wire half of the pipeline is `backend/ImplProofs.agda` section 10:
//! the `wd-*` lemmas decode each endpoint's body to the command
//! `from-input` assigns, over the section 9 numeric decoder. The step half
//! is `t-access-inert` (section 8.6, the `failed-access` constructor): every
//! command whose `extract-sid` is `just sid` answers `expired` and leaves
//! the store untouched when the session is not valid — all eleven endpoints
//! at once, `logout` included. The revoked half is `wf-logout-invalidates`
//! (section 11.4) composed with `t-access-inert` — stated for this file's
//! cross-cutting claim as `wst-after-logout-inert` (section 17), which
//! generalises `wf-read-after-logout` and `wf-revoke-twice` from the read
//! and the second logout to every authenticated command. The malformed half
//! is the transport contract of section 9: `decode-rejects-non-digit` and
//! `decode≤-overflow` for the non-canonical decimals, and the field-count
//! lemmas (`parseNum1-wrong-count`, `parseNum2-wrong-count`,
//! `parseOptTok-wrong-count`, `parseTokTextNum-empty-nothing`, …) for the
//! wrong line counts — `Interface.agda` defines no parsing of a malformed
//! request, so these mirror the convention of the per-flow
//! `malformed_bodies_are_rejected` tests. Section 17 states the file's
//! property; the kept revoked row is `wf-revoke-sess-flag` /
//! `wf-revoke-sess-ids` (`only-used-sids`), the fresh id after the failed
//! probes is `wf-login-next-unused`, and the valid-session control is the
//! section 8.6 success equations (`t-publish-post`, `t-delete`, `t-like`,
//! `t-unlike`, `t-follow`, `t-unfollow`, `t-read-post`, `t-timelines`,
//! `t-logout`).
//!
//! # The pre-state fixture
//!
//! `register` always stores `everyone` (`create-account`), so a
//! followers-only account cannot be produced by the flow itself: `carol` is
//! seeded with a followers-only default before the server serves — the same
//! convention as `make_followers_only` in `src/step.rs:588`, a fixture of
//! the pre-state, not a Step. The fixture is built over the wire so the
//! "unchanged" oracle has a non-trivial world: two active sessions (alice,
//! bob), one revoked (carol, by the wire `logout`), a public post, a
//! followers-only post, a reply, a follow edge and a like row.
//!
//! Post and session ids start at one: `AUTOINCREMENT` counts from one, so
//! the fixture's ids are exactly 1, 2, 3 in issuance order.
//!
//! The decoder accepts a leading-zero decimal (`007` decodes to `7`) — the
//! junk-number convention of `tests/request_parsing.rs` (sign, whitespace,
//! letters, radix prefix, non-ASCII, overflow) is what "non-canonical" means
//! here; `to-request` never emits a leading zero, so the round trip
//! (`decodeNat-render`) is unaffected.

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
/// `Interface.agda:52` joins (the mirror in `tests/server.rs`): all thirteen
/// endpoints, so the parity test can drive every one of them.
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
		Action::Like(LoginToken(tk), TweetId(twt)) => ("like-tweet", vec![n(*tk), n(*twt)]),
		Action::Unlike(LoginToken(tk), TweetId(twt)) => ("unlike-tweet", vec![n(*tk), n(*twt)]),
		Action::GetTweet(Some(LoginToken(tk)), TweetId(twt)) => {
			("get-tweet", vec![n(*tk), n(*twt)])
		}
		Action::GetTweet(None, TweetId(twt)) => ("get-tweet", vec![n(*twt)]),
		Action::GlobalTimeline(Some(LoginToken(tk)), len) => {
			("global-timeline", vec![n(*tk), n(*len as i32)])
		}
		Action::GlobalTimeline(None, len) => ("global-timeline", vec![n(*len as i32)]),
		Action::PrivateTimeline(LoginToken(tk), len) => {
			("private-timeline", vec![n(*tk), n(*len as i32)])
		}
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
// The server under test: all thirteen routes, executing on a file database
// ---------------------------------------------------------------------------

/// The status and JSON body `to-output ∘ to-response` of `Interface.agda`
/// prescribes for an [`Outcome`]: `success` is `ok` (200 and no body at all),
/// the failures answer the error bodies of `to-response` under their own
/// status — `expired` is the 401 `{"error": "session_expired"}` this file is
/// about — and the issued session, the created post and the returned post
/// answer the JSON objects `to-response` spells out.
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
api_route!(like_tweet, "/api/like-tweet");
api_route!(unlike_tweet, "/api/unlike-tweet");
api_route!(get_tweet, "/api/get-tweet");
api_route!(global_timeline, "/api/global-timeline");
api_route!(private_timeline, "/api/private-timeline");

/// All thirteen routes, over the production pieces: the parity test pins
/// this table against `server::rocket()`.
fn st_app() -> Rocket<Build> {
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
			like_tweet,
			unlike_tweet,
			get_tweet,
			global_timeline,
			private_timeline
		],
	)
}

// ---------------------------------------------------------------------------
// The stored state: the DB-invariance oracle, read through a second connection
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq, Eq)]
struct Stored {
	/// `accounts`: username → (password, `default-visibility`).
	accounts: BTreeMap<String, (String, i32)>,
	/// `sessions`: id → (username, revoked). The revoked flag and the row's
	/// presence are part of the snapshot, so a failed request is proved to
	/// consume no id and to leave a revoked row revoked.
	sessions: BTreeMap<i32, (String, bool)>,
	/// `posts`: id → the stored post (tombstones included).
	posts: BTreeMap<i32, StoredPost>,
	/// `follows`: the stored (follower, followee) edges.
	follows: BTreeSet<(String, String)>,
	/// `likes`: post id → the stored likers.
	likes: BTreeMap<i32, BTreeSet<String>>,
	/// `timelines`: post id → its `seq` (one entry per stored post, kept
	/// across a delete — a tombstone is a status flip, not a removal).
	timelines: BTreeMap<i32, i32>,
}

/// A stored post: `posts.author`, `posts.text`, `posts.visibility` (0
/// `everyone`, 1 `followers-only`), `posts.status` (0 `live`, 1 `deleted`)
/// and `posts.parent`.
#[derive(Clone, Debug, PartialEq, Eq)]
struct StoredPost {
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
					StoredPost {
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
		// over the same file, and the flow never modifies the account row,
		// so the re-seed is a no-op on the reopened database.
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
		let client = Client::tracked(st_app().manage(Arc::new(Mutex::new(conn))))
			.await
			.expect("the local client cannot launch the session-token server");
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

	async fn like(&self, sid: i32, pid: i32) -> (Status, Option<Value>) {
		let lines = vec![sid.to_string(), pid.to_string()];
		self.call("like-tweet", &unlines_crlf(&lines)).await
	}

	async fn unlike(&self, sid: i32, pid: i32) -> (Status, Option<Value>) {
		let lines = vec![sid.to_string(), pid.to_string()];
		self.call("unlike-tweet", &unlines_crlf(&lines)).await
	}

	async fn get_tweet(&self, sid: Option<i32>, pid: i32) -> (Status, Option<Value>) {
		let mut lines = Vec::new();
		if let Some(sid) = sid {
			lines.push(sid.to_string());
		}
		lines.push(pid.to_string());
		self.call("get-tweet", &unlines_crlf(&lines)).await
	}

	async fn global_timeline(&self, sid: Option<i32>, n: usize) -> (Status, Option<Value>) {
		let mut lines = Vec::new();
		if let Some(sid) = sid {
			lines.push(sid.to_string());
		}
		lines.push(n.to_string());
		self.call("global-timeline", &unlines_crlf(&lines)).await
	}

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
// The wire helpers and the fixture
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

/// The `expired` wire: 401 with the error body `to-response` prescribes —
/// `to-output expired = outdated-login-token` (`Interface.agda:240,338`).
fn expired() -> (Status, Option<Value>) {
	(
		Status::Unauthorized,
		Some(serde_json::json!({ "error": "session_expired" })),
	)
}

/// The `returned-timeline` wire: `200` with the timeline body `to-response`
/// prescribes.
fn timeline(xs: Vec<i32>) -> (Status, Option<Value>) {
	(Status::Ok, Some(serde_json::json!({ "timeline": xs })))
}

/// The pre-state fixture, built over the wire so the "unchanged" oracle has
/// a non-trivial world: accounts `alice` and `bob`, the seeded `carol`
/// (followers-only, `pw0`); sessions alice (active), bob (active) and carol
/// (**revoked**, by the wire `logout` — not seeded); a public post (alice),
/// a followers-only post (carol), a reply (bob, to the public post), a
/// follow edge (bob → alice) and a like row (bob on the public post).
struct Fixture {
	flow: Flow,
	sid_alice: i32,
	sid_bob: i32,
	sid_carol: i32,
	pid_public: i32,
	pid_secret: i32,
	pid_reply: i32,
}

impl Fixture {
	async fn new(tag: &str) -> Self {
		let flow = Flow::new(tag).await;
		flow.signup("alice", "pw").await;
		flow.signup("bob", "pw").await;
		let sid_alice = {
			let (_status, json) = flow.login("alice", "pw").await;
			issued_sid(&json)
		};
		let sid_bob = {
			let (_status, json) = flow.login("bob", "pw").await;
			issued_sid(&json)
		};
		let sid_carol = {
			let (_status, json) = flow.login("carol", "pw0").await;
			issued_sid(&json)
		};
		let pid_public = {
			let (_status, json) = flow.post_tweet(sid_alice, "alice public").await;
			issued_pid(&json)
		};
		let pid_secret = {
			let (_status, json) = flow.post_tweet(sid_carol, "carol secret").await;
			issued_pid(&json)
		};
		let pid_reply = {
			let (_status, json) = flow.post_reply(sid_bob, "bob answer", pid_public).await;
			issued_pid(&json)
		};
		let (status, json) = flow.follow(sid_bob, "alice").await;
		assert_eq!((status, json), ok(), "the fixture's follow edge");
		let (status, json) = flow.like(sid_bob, pid_public).await;
		assert_eq!((status, json), ok(), "the fixture's like row");
		// The revoked session is produced by the wire `logout`, not seeded:
		// the row is kept and its flag flips (`logout`). Proof: `t-logout`,
		// `wf-logout-post`.
		let (status, json) = flow.logout(sid_carol).await;
		assert_eq!((status, json), ok(), "the fixture's logout");
		Self {
			flow,
			sid_alice,
			sid_bob,
			sid_carol,
			pid_public,
			pid_secret,
			pid_reply,
		}
	}

	async fn shutdown(self) {
		self.flow.shutdown().await;
	}

	async fn restart(self) -> Self {
		Self {
			flow: self.flow.restart().await,
			sid_alice: self.sid_alice,
			sid_bob: self.sid_bob,
			sid_carol: self.sid_carol,
			pid_public: self.pid_public,
			pid_secret: self.pid_secret,
			pid_reply: self.pid_reply,
		}
	}
}

// ---------------------------------------------------------------------------
// The probes: the eleven authenticated endpoints
// ---------------------------------------------------------------------------

/// One of the eleven endpoints whose `extract-sid` is `just sid`
/// (`Twitter.agda:193-205`): the commands `failed-access` applies to. The
/// two no-session endpoints (`signup`, the anonymous forms of `get-tweet`
/// and `global-timeline`) carry no token, so there is nothing to invalidate.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Probe {
	PostTweet,
	PostReply,
	DeleteTweet,
	LikeTweet,
	UnlikeTweet,
	FollowUser,
	UnfollowUser,
	GetTweet,
	GlobalTimeline,
	PrivateTimeline,
	Logout,
}

impl Probe {
	const ALL: [Probe; 11] = [
		Probe::PostTweet,
		Probe::PostReply,
		Probe::DeleteTweet,
		Probe::LikeTweet,
		Probe::UnlikeTweet,
		Probe::FollowUser,
		Probe::UnfollowUser,
		Probe::GetTweet,
		Probe::GlobalTimeline,
		Probe::PrivateTimeline,
		Probe::Logout,
	];

	fn route(&self) -> &'static str {
		match self {
			Probe::PostTweet => "post-tweet",
			Probe::PostReply => "post-reply",
			Probe::DeleteTweet => "delete-tweet",
			Probe::LikeTweet => "like-tweet",
			Probe::UnlikeTweet => "unlike-tweet",
			Probe::FollowUser => "follow-user",
			Probe::UnfollowUser => "unfollow-user",
			Probe::GetTweet => "get-tweet",
			Probe::GlobalTimeline => "global-timeline",
			Probe::PrivateTimeline => "private-timeline",
			Probe::Logout => "logout",
		}
	}

	fn name(&self) -> &'static str {
		self.route()
	}

	/// The endpoint's body with `token` as the session-token line and valid
	/// companion fields (an existing post, a registered username, a small
	/// length): the only varying field is the token, so the answer isolates
	/// it. `get-tweet` and `global-timeline` carry the authenticated (two
	/// line) form — the anonymous form has no token to invalidate.
	async fn call_with_token(
		&self,
		flow: &Flow,
		token: &str,
		pid: i32,
		user: &str,
		n: i32,
	) -> (Status, Option<Value>) {
		let text = "probe text".to_string();
		let lines: Vec<String> = match self {
			Probe::PostTweet => vec![token.to_string(), text],
			Probe::PostReply => vec![token.to_string(), text, pid.to_string()],
			Probe::DeleteTweet | Probe::LikeTweet | Probe::UnlikeTweet => {
				vec![token.to_string(), pid.to_string()]
			}
			Probe::FollowUser | Probe::UnfollowUser => vec![token.to_string(), user.to_string()],
			Probe::GetTweet => vec![token.to_string(), pid.to_string()],
			Probe::GlobalTimeline | Probe::PrivateTimeline => {
				vec![token.to_string(), n.to_string()]
			}
			Probe::Logout => vec![token.to_string()],
		};
		flow.call(self.route(), &unlines_crlf(&lines)).await
	}
}

impl Arbitrary for Probe {
	fn arbitrary(g: &mut Gen) -> Self {
		Probe::ALL[usize::arbitrary(g) % Probe::ALL.len()]
	}
}

/// A body with the wrong line count for the endpoint: the field-count
/// rejection (`WrongFieldCount`), the transport half of the malformed-token
/// contract.
fn wrong_line_count_body(ep: Probe) -> String {
	let lines: Vec<String> = match ep {
		// No line at all: every endpoint with a token needs at least one.
		Probe::PostTweet | Probe::FollowUser | Probe::UnfollowUser => Vec::new(),
		// One line where two are needed (post-reply needs the text between
		// token and id; the numeric endpoints take exactly two).
		Probe::PostReply
		| Probe::DeleteTweet
		| Probe::LikeTweet
		| Probe::UnlikeTweet
		| Probe::PrivateTimeline => vec!["7".to_string()],
		// Three lines where one or two are needed.
		Probe::GetTweet | Probe::GlobalTimeline => {
			vec!["1".to_string(), "2".to_string(), "3".to_string()]
		}
		// Two lines where exactly one is needed.
		Probe::Logout => vec!["7".to_string(), "8".to_string()],
	};
	unlines_crlf(&lines)
}

// ---------------------------------------------------------------------------
// Unit tests: every authenticated endpoint, invalid token over the wire
// ---------------------------------------------------------------------------

#[rocket::async_test]
async fn unused_session_answers_expired_on_every_authenticated_endpoint() {
	let fx = Fixture::new("st-unused").await;
	// The fixture issued exactly three sessions (ids 1, 2, 3), so `9999` was
	// never issued: `session-at` is `unused` for it and `can-have-valid-session`
	// has no case (`Twitter.agda:263`).
	assert!(!fx.flow.state().sessions.contains_key(&9999));
	let before = fx.flow.state();

	// `failed-access`: every endpoint whose `extract-sid` is `just sid`
	// answers `expired` — `to-output expired = outdated-login-token`, the 401
	// `session_expired` body — whatever the companion fields are, and the
	// stored world is untouched. Proof: `t-access-inert` (all `tc-*` clauses,
	// the `failed-access` constructor) applied to the stored fixture state;
	// per-endpoint, the `wf-*-expired-inert` lemmas of sections 12–16.
	for probe in Probe::ALL {
		let (status, json) = probe
			.call_with_token(&fx.flow, "9999", fx.pid_public, "alice", 5)
			.await;
		assert_eq!(
			(status, json),
			expired(),
			"{}: unused session",
			probe.name()
		);
		assert_eq!(fx.flow.state(), before, "{}: the world moved", probe.name());
	}
	fx.shutdown().await;
}

#[rocket::async_test]
async fn revoked_session_answers_expired_on_every_authenticated_endpoint() {
	let fx = Fixture::new("st-revoked").await;
	// The fixture's `logout` revoked carol's session: the row is kept and its
	// flag flipped (`logout`), so the id is used but no longer valid. Proof:
	// `t-logout`, `wf-logout-post`, `wf-revoke-sess-flag`.
	let revoked = fx.flow.state();
	assert_eq!(
		revoked.sessions.get(&fx.sid_carol),
		Some(&("carol".to_string(), true)),
		"the revoked row is kept"
	);
	let before = revoked.clone();

	// `failed-access` on a revoked id: every authenticated endpoint — `logout`
	// itself included, the spec's `failed-access` applying to `revoke-token`
	// (`Twitter.agda:200`) — answers `expired` and leaves the world untouched.
	// Proof: `wf-logout-invalidates` composed with `t-access-inert` — stated
	// for this claim as `wst-after-logout-inert` (section 17); the read and
	// the second logout are `wf-read-after-logout` and `wf-revoke-twice`.
	for probe in Probe::ALL {
		let (status, json) = probe
			.call_with_token(
				&fx.flow,
				&fx.sid_carol.to_string(),
				fx.pid_public,
				"alice",
				5,
			)
			.await;
		assert_eq!(
			(status, json),
			expired(),
			"{}: revoked session",
			probe.name()
		);
		assert_eq!(fx.flow.state(), before, "{}: the world moved", probe.name());
	}

	// The probes consumed nothing: the revoked row is still there, still
	// revoked, and the id is still used (`only-used-sids`). Proof:
	// `wf-revoke-sess-ids`, `wf-logout-invalidates`.
	let after = fx.flow.state();
	assert_eq!(after, before);
	assert_eq!(
		after.sessions.get(&fx.sid_carol),
		Some(&("carol".to_string(), true))
	);

	// A fresh login still issues the expected next id: the fixture spent
	// ids 1, 2, 3 and the failed probes spent none, so the counter hands out
	// 4. Proof: `wf-login-next-unused` under the `wf-fresh` invariant.
	let (status, json) = fx.flow.login("alice", "pw").await;
	assert_eq!(status, Status::Ok, "fresh login");
	assert_eq!(
		json,
		Some(serde_json::json!({ "session_token": "4" })),
		"the next id is fresh"
	);

	// The revocation lives in the file, not the connection: reopening the
	// same file keeps the row revoked, and a probe with the revoked id still
	// answers `expired` and consumes nothing. Proof: the revocation is part
	// of the stored state (`wf-logout-post`), and `wst-after-logout-inert`
	// is a statement about the stored state, so it applies to the reopened
	// store unchanged.
	let fx = fx.restart().await;
	assert_eq!(
		fx.flow.state().sessions.get(&fx.sid_carol),
		Some(&("carol".to_string(), true)),
		"the revoked row survives the reopen"
	);
	let (status, json) = Probe::PostTweet
		.call_with_token(
			&fx.flow,
			&fx.sid_carol.to_string(),
			fx.pid_public,
			"alice",
			5,
		)
		.await;
	assert_eq!((status, json), expired(), "after reopen: revoked session");
	fx.shutdown().await;
}

#[rocket::async_test]
async fn malformed_token_is_bad_request_on_every_authenticated_endpoint() {
	let fx = Fixture::new("st-malformed").await;
	let before = fx.flow.state();

	// Transport contracts, not spec `∀`s: `to-request` only emits a canonical
	// decimal (`show`) for the token, so these guard requests no spec client
	// produces. Proof: section 9's `decode-rejects-non-digit` (sign,
	// whitespace, letters, radix prefix, non-ASCII) and `decode≤-overflow`
	// (≥ 2^31, the `i32` narrowing) for the bad decimals; the full parser
	// contract stays in `tests/request_parsing.rs`. A leading-zero decimal is
	// *not* here: the decoder accepts `007` as `7` (the module doc explains
	// why that is not a deviation).
	for bad in ["abc", "-1", "+5", " 5", "5x", "0x7", "٣", "2147483648"] {
		for probe in Probe::ALL {
			let (status, json) = probe
				.call_with_token(&fx.flow, bad, fx.pid_public, "alice", 5)
				.await;
			assert_eq!(status, Status::BadRequest, "{} {bad}", probe.name());
			assert_eq!(
				json.expect("an error body")["error"],
				serde_json::json!("BadNumber"),
				"{} {bad}",
				probe.name()
			);
			assert_eq!(
				fx.flow.state(),
				before,
				"{} {bad}: the world moved",
				probe.name()
			);
		}
	}

	// The wrong field count: the endpoint's line count rejects the body before
	// any field is decoded. Proof: the section 9 field-count lemmas
	// (`parseNum1-wrong-count`, `parseNum2-wrong-count`,
	// `parseOptTok-wrong-count`, `parseTokTextNum-empty-nothing`, …).
	for probe in Probe::ALL {
		let body = wrong_line_count_body(probe);
		let (status, json) = fx.flow.call(probe.route(), &body).await;
		assert_eq!(status, Status::BadRequest, "{}: field count", probe.name());
		assert_eq!(
			json.expect("an error body")["error"],
			serde_json::json!("WrongFieldCount"),
			"{}: field count",
			probe.name()
		);
		assert_eq!(fx.flow.state(), before, "{}: the world moved", probe.name());
	}
	fx.shutdown().await;
}

#[rocket::async_test]
async fn valid_session_control_succeeds() {
	// The same eleven endpoints with a *valid* session produce their success
	// outcomes: this proves the loop above is not passing vacuously and the
	// fixture is live. Proof: the section 8.6 success equations —
	// `t-publish-post`, `t-publish-reply`, `t-delete`, `t-like`, `t-unlike`,
	// `t-follow`, `t-unfollow`, `t-read-post`, `t-timelines`, `t-logout` —
	// and the sequence post-states `wf-publish-issues-unused`,
	// `wf-delete-tombstone`, `wf-like-update`, `wf-unlike-update`,
	// `wf-follow-success`, `wf-unfollow-success`.
	let fx = Fixture::new("st-control").await;

	// Fixture ids: public = 1 (alice), secret = 2 (carol), reply = 3 (bob).
	let pid_public = fx.pid_public;
	let pid_reply = fx.pid_reply;

	// post-tweet (alice): a created post. Proof: `t-publish-post`.
	let (status, json) = fx.flow.post_tweet(fx.sid_alice, "control post").await;
	assert_eq!(status, Status::Ok, "post-tweet");
	let pid_control = issued_pid(&json);

	// post-reply (alice, to the public post): a created post. Proof:
	// `t-publish-reply`.
	let (status, json) = fx
		.flow
		.post_reply(fx.sid_alice, "control answer", pid_public)
		.await;
	assert_eq!(status, Status::Ok, "post-reply");
	let pid_answer = issued_pid(&json);

	// like-tweet and unlike-tweet (alice, on the public post): both `success`.
	// Proof: `t-like`, `t-unlike` (the like is idempotent, so alice's like
	// lands and her unlike removes it again).
	let (status, json) = fx.flow.like(fx.sid_alice, pid_public).await;
	assert_eq!((status, json), ok(), "like");
	let (status, json) = fx.flow.unlike(fx.sid_alice, pid_public).await;
	assert_eq!((status, json), ok(), "unlike");

	// delete-tweet (alice, her own control post): `success`, a tombstone.
	// Proof: `t-delete`.
	let (status, json) = fx.flow.delete_tweet(fx.sid_alice, pid_control).await;
	assert_eq!((status, json), ok(), "delete");

	// follow-user (alice → bob): `success`. Proof: `t-follow`.
	let (status, json) = fx.flow.follow(fx.sid_alice, "bob").await;
	assert_eq!((status, json), ok(), "follow");

	// get-tweet, authenticated (alice reads the public post): the returned
	// post. bob liked it (the fixture), alice's like was removed again, and
	// the two replies — the fixture's and alice's — are listed newest first.
	// Proof: `t-read-post` (`read-post-logged-in`).
	let (status, json) = fx.flow.get_tweet(Some(fx.sid_alice), pid_public).await;
	assert_eq!(status, Status::Ok, "get-tweet");
	assert_eq!(
		json,
		Some(serde_json::json!({
			"username": "alice",
			"text": "alice public",
			"likes": 1,
			"replies": [pid_answer, pid_reply],
		})),
		"the returned post"
	);

	// global-timeline, authenticated (alice): the readable posts newest
	// first — her answer, the fixture's reply and the public post; the
	// deleted control post and carol's followers-only post drop out. Proof:
	// `t-timelines` (`get-private-global-timeline`).
	let (status, json) = fx.flow.global_timeline(Some(fx.sid_alice), 10).await;
	assert_eq!(status, Status::Ok, "global-timeline");
	assert_eq!(
		(status, json),
		timeline(vec![pid_answer, pid_reply, pid_public]),
		"the logged-in global timeline"
	);

	// private-timeline (alice, who now follows bob): bob's reply is the only
	// post she follows an author of. Proof: `t-timelines`
	// (`get-personal-timeline`).
	let (status, json) = fx.flow.private_timeline(fx.sid_alice, 10).await;
	assert_eq!(status, Status::Ok, "private-timeline");
	assert_eq!(
		(status, json),
		timeline(vec![pid_reply]),
		"the personal timeline"
	);

	// unfollow-user (alice ← bob): `success`. Proof: `t-unfollow`.
	let (status, json) = fx.flow.unfollow(fx.sid_alice, "bob").await;
	assert_eq!((status, json), ok(), "unfollow");

	// logout (alice): `success`, the session revoked. Proof: `t-logout`.
	let (status, json) = fx.flow.logout(fx.sid_alice).await;
	assert_eq!((status, json), ok(), "logout");
	fx.shutdown().await;
}

#[rocket::async_test]
async fn the_mirrored_routes_are_the_production_routes() {
	// The mirror exists only because the wired server answers parsed
	// commands, not outcomes (`src/server.rs:28-30`). This test pins the
	// mirror against the production `server::rocket()`: all thirteen routes
	// are production routes answering the `Command` `from-input` assigns, and
	// a malformed body is rejected identically by both — the same
	// `parse_action` decision, the same `ApiError`. When the execution task
	// lands and the mirror's handlers are replaced by the production ones,
	// this test keeps passing.
	let flow = Flow::new("st-parity").await;
	let prod = Client::tracked(server::rocket())
		.await
		.expect("the local client cannot launch the production server");

	let actions = [
		Action::Signup("alice".to_string(), "pw".to_string()),
		Action::Login("alice".to_string(), "pw".to_string()),
		Action::Logout(LoginToken(1)),
		Action::PostTweet(LoginToken(1), "hello".to_string()),
		Action::PostReply(LoginToken(1), "hi".to_string(), TweetId(1)),
		Action::DeleteTweet(LoginToken(1), TweetId(1)),
		Action::Follow(LoginToken(1), "bob".to_string()),
		Action::Unfollow(LoginToken(1), "bob".to_string()),
		Action::Like(LoginToken(1), TweetId(1)),
		Action::Unlike(LoginToken(1), TweetId(1)),
		Action::GetTweet(Some(LoginToken(1)), TweetId(1)),
		Action::GlobalTimeline(Some(LoginToken(1)), 2),
		Action::PrivateTimeline(LoginToken(1), 2),
	];
	for action in actions {
		let (route, lines) = body_lines(&action);
		let body = unlines_crlf(&lines);
		// Production: the route exists and answers the parsed command.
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
		// The mirror routes the same action (it executes it, so the outcome
		// depends on the database; the point here is that the route exists).
		let (status, _) = flow.call(route, &body).await;
		assert_ne!(
			status,
			Status::NotFound,
			"{action:?}: the mirror does not route it"
		);
	}

	// A malformed body on every route: both apps answer the same parse
	// rejection.
	let malformed = [
		("post-tweet", "x\r\nhi\r\n"),
		("post-reply", "x\r\nhi\r\n1\r\n"),
		("delete-tweet", "x\r\n1\r\n"),
		("like-tweet", "1\r\nx\r\n"),
		("unlike-tweet", "1\r\n2\r\n3\r\n"),
		("follow-user", "x\r\nbob\r\n"),
		("unfollow-user", ""),
		("get-tweet", "1\r\n2\r\n3\r\n"),
		("global-timeline", "1\r\n2\r\n3\r\n"),
		("private-timeline", "x\r\n1\r\n"),
		("login", ""),
		("logout", "7\r\n8\r\n"),
		("signup", ""),
	];
	for (route, body) in malformed {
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

// ---------------------------------------------------------------------------
// Property (proofs in ImplProofs.agda sections 9, 10 and 17)
// ---------------------------------------------------------------------------

/// The token class the property generates.
#[derive(Clone, Debug)]
enum TokenCase {
	/// An id that was never issued: `failed-access` on `unused`.
	Unused,
	/// An id the fixture's `logout` revoked: `failed-access` on `revoked`.
	Revoked,
	/// A non-canonical decimal: the parser rejects it as `BadNumber`.
	BadDigits(&'static str),
	/// A body with the wrong line count: `WrongFieldCount`.
	WrongLines,
}

/// The junk-number pool, following `tests/request_parsing.rs`: sign,
/// whitespace, letters, radix prefix, non-ASCII and overflow — every one a
/// `BadNumber`. (A leading-zero decimal is not junk here: the decoder reads
/// it as its value.)
const BAD_DIGITS: [&str; 8] = ["abc", "-1", "+5", " 5", "5x", "0x7", "٣", "2147483648"];

impl Arbitrary for TokenCase {
	fn arbitrary(g: &mut Gen) -> Self {
		match usize::arbitrary(g) % 5 {
			0 => TokenCase::Unused,
			1 => TokenCase::Revoked,
			2 | 3 => TokenCase::BadDigits(BAD_DIGITS[usize::arbitrary(g) % BAD_DIGITS.len()]),
			_ => TokenCase::WrongLines,
		}
	}
}

quickcheck! {
	/// Invalid and revoked session tokens over the wire: for a generated
	/// authenticated endpoint and a generated token class, the wire answers
	/// the response class the spec and the parser prescribe — 401
	/// `session_expired` for an unused or revoked id (`failed-access`), 400
	/// `BadNumber`/`WrongFieldCount` for a malformed field — and the stored
	/// world is untouched, so a failed request consumes nothing. Proofs:
	/// `t-access-inert` (unused),
	/// `wst-after-logout-inert` over `wf-logout-invalidates` (revoked), the
	/// section 9 rejection lemmas `decode-rejects-non-digit`, `decode≤-overflow`
	/// and the field-count lemmas (malformed); the wire decoding is the
	/// section 10 `wd-*` family.
	fn prop_invalid_token_inert_over_the_wire(ep: Probe, tc: TokenCase) -> bool {
		run_sync(async {
			let fx = Fixture::new("st-prop").await;
			let before = fx.flow.state();
			let (status, json) = match &tc {
				TokenCase::Unused => {
					ep.call_with_token(&fx.flow, "9999", fx.pid_public, "alice", 5).await
				}
				TokenCase::Revoked => {
					ep.call_with_token(&fx.flow, &fx.sid_carol.to_string(), fx.pid_public, "alice", 5)
						.await
				}
				TokenCase::BadDigits(bad) => {
					ep.call_with_token(&fx.flow, bad, fx.pid_public, "alice", 5).await
				}
				TokenCase::WrongLines => {
					let body = wrong_line_count_body(ep);
					fx.flow.call(ep.route(), &body).await
				}
			};
			let error = json.as_ref().map(|v| v["error"].clone());
			let want = match &tc {
				TokenCase::Unused | TokenCase::Revoked => (Status::Unauthorized, "session_expired"),
				TokenCase::BadDigits(_) => (Status::BadRequest, "BadNumber"),
				TokenCase::WrongLines => (Status::BadRequest, "WrongFieldCount"),
			};
			let class_ok = status == want.0 && error == Some(serde_json::json!(want.1));
			let inert = fx.flow.state() == before;
			fx.shutdown().await;
			if class_ok && inert {
				Ok(())
			} else {
				Err(format!(
					"/api/{} {:?}: expected {} {}, got {} {:?}",
					ep.name(),
					tc,
					want.0,
					want.1,
					status,
					json
				))
			}
		})
		.unwrap_or_else(|e| panic!("{e}"));
		true
	}
}
