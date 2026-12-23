//! Network integration tests for the tweet-creation flow: post-tweet,
//! post-reply and get-tweet — including the visibility defaults — over the
//! wire, against a persistent database file.
//!
//! Every request goes out on the local Rocket client as the spec's
//! `to-request` (`Interface.agda:52`) body — the endpoint's lines joined by
//! `unlines-crlf` — and comes back as the JSON of the [`Outcome`] the
//! `Step` constructor `spec/Twitter.agda` prescribes. The flow runs over a
//! database *file* that is opened, migrated and served by one server
//! instance, closed, and reopened by another: the state the flow leaves
//! behind must live in the file, not in the connection (`db::connect` is
//! reentrant and never touches stored data, which is what makes a restart
//! observable).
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
//! `Interface.agda` — the status and JSON body `to-response` prescribes for
//! each `Outcome` — and [`Wire`] answers with it. The route table and the
//! parse-error mapping are mirrored from `server.rs`; the parity test
//! `the_mirrored_routes_are_the_production_routes` pins them against the
//! production `server::rocket()`, so the mirror cannot drift from it.
//!
//! # Proofs
//!
//! The wire half of the pipeline is `backend/ImplProofs.agda` section 9 (the
//! body parse, `rt-post-tweet`, `rt-post-reply`, `rt-opttok-anon`) and
//! section 10 (`wd-post-tweet`, `wd-post-reply`, `wd-get-tweet-auth`,
//! `wd-get-tweet-anon`: the post-tweet and post-reply bodies decode to
//! `publish`, the get-tweet body to `read-post`, with or without a token);
//! the step half is section 8 (`t-publish-post`, `t-publish-reply`,
//! `t-publish-reply-denied`, `t-publish-expired`, `t-follow`, `t-read-post`,
//! `t-read-post-failed`, `t-read-post-failed-missing`,
//! `t-read-post-anonymous`, `t-read-post-anonymous-denied`), and the
//! flow-level invariants the properties below check — a failed reply or
//! follow and every get-tweet answer leave the world untouched, every stored
//! post id is below the counter, the id a publish issues was unused before
//! the step, a top-level post takes the account's default visibility, a
//! reply takes the parent's, the parent's reply list gains the new id, a
//! published post reads back — are section 12 (`wf-*`, with `WFTweet`/
//! `wft-seq` the sequence statement). The restart checks are transport
//! contracts of the reentrancy the loop requires (`boot-dbⁿ-idem`,
//! `boot-preserves-data` in section 1), not spec `∀`s.
//!
//! A post id the store does not carry is missing for *every* id at once before
//! the first `post-tweet` (`wf-post-at-no-post`, section 12.6), and some ids
//! are unreachable for the backend: `0` is below the `AUTOINCREMENT` floor,
//! `2147483647` is the top of the `i32` narrowing of the spec's `Nat`
//! (`request.rs:27-29`), and anything above the counter is unreachable
//! (`CreateNew`). A read of one denies, logged in and anonymous, and stores
//! nothing (section 12.2's `wf-read-anon-inert`, `wf-read-auth-inert`, over
//! the missing-post premise `wf-post-at-no-post` of section 12.6).
//!
//! # The pre-state fixture
//!
//! `register` always stores `everyone` (`create-account`), so a
//! followers-only account cannot be produced by the flow itself: `carol` is
//! seeded with a followers-only default before the server serves — the same
//! convention as `make_followers_only` in `src/step.rs:585`, a fixture of
//! the pre-state, not a Step. The like rows and the deleted tombstone in
//! the unit tests are fixtures for the same reason (the flow drives no
//! `like`/`delete-tweet` endpoint).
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
/// posts the two auth endpoints, `follow-user` (to make a followers-only
/// post readable), and the three tweet endpoints under test.
fn body_lines(a: &Action) -> (&'static str, Vec<String>) {
	let n = |x: i32| x.to_string();
	match a {
		Action::PostTweet(LoginToken(tk), txt) => ("post-tweet", vec![n(*tk), txt.clone()]),
		Action::PostReply(LoginToken(tk), txt, TweetId(twt)) => {
			("post-reply", vec![n(*tk), txt.clone(), n(*twt)])
		}
		Action::Follow(LoginToken(tk), u) => ("follow-user", vec![n(*tk), u.clone()]),
		Action::GetTweet(Some(LoginToken(tk)), TweetId(twt)) => {
			("get-tweet", vec![n(*tk), n(*twt)])
		}
		Action::GetTweet(None, TweetId(twt)) => ("get-tweet", vec![n(*twt)]),
		Action::Signup(u, p) => ("signup", vec![u.clone(), p.clone()]),
		Action::Login(u, p) => ("login", vec![u.clone(), p.clone()]),
		Action::DeleteTweet(..)
		| Action::Like(..)
		| Action::Unlike(..)
		| Action::Unfollow(..)
		| Action::GlobalTimeline(..)
		| Action::PrivateTimeline(..)
		| Action::Logout(..) => panic!("the tweet flow posts none of these: {a:?}"),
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
// The server under test: the tweet flow's routes, executing on a file database
// ---------------------------------------------------------------------------

/// The status and JSON body `to-output ∘ to-response` of `Interface.agda`
/// prescribes for an [`Outcome`]: `success` is `ok` (200 and no body at
/// all), the failures answer the error bodies of `to-response` under their
/// own status, and the issued session, the created post and the returned
/// post answer the JSON objects `to-response` spells out — the ids as
/// quoted strings, exactly as `"{\"tweet_id\": \"" ++ show pid ++ "\"}"`
/// writes them.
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
/// JSON body [`wire_of`] prescribes, or no body at all for `ok`. The local
/// client reads the body back with `into_json`, which is `None` exactly for
/// the bodyless `ok` — the `Content-Length: 0` the spec writes is what the
/// server sends for it.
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
api_route!(follow_user, "/api/follow-user");
api_route!(post_tweet, "/api/post-tweet");
api_route!(post_reply, "/api/post-reply");
api_route!(get_tweet, "/api/get-tweet");

/// The six endpoints the flow needs: the two auth endpoints to establish
/// accounts and sessions, `follow-user` to make a followers-only post
/// readable, and the three tweet endpoints under test.
fn tweet_app() -> Rocket<Build> {
	rocket::build().mount(
		"/",
		routes![
			signup,
			login,
			follow_user,
			post_tweet,
			post_reply,
			get_tweet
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
	posts: BTreeMap<i32, MPost>,
	/// `follows`: the stored (follower, followee) edges.
	follows: BTreeSet<(String, String)>,
	/// `likes`: post id → the stored likers.
	likes: BTreeMap<i32, BTreeSet<String>>,
}

/// A stored post: `posts.author`, `posts.text`, `posts.visibility` (0
/// `everyone`, 1 `followers-only`), `posts.status` (0 `live`, 1 `deleted`)
/// and `posts.parent`.
#[derive(Clone, Debug, PartialEq, Eq)]
struct MPost {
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
					MPost {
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
	}
}

/// The model of the tweet part of `spec/Twitter.agda`'s `Step`: an account
/// is a username, its password and its default visibility, a session an id,
/// its user and its revoked flag, a post the stored fields, and ids are
/// handed out by counters. Written from the `Step` constructors —
/// `new-post`, `new-reply`, `t-reply-vis`, `can-read-post`, `add-follower` —
/// not from the code.
#[derive(Clone, Debug)]
struct TweetModel {
	accounts: BTreeMap<String, (String, i32)>,
	sessions: BTreeMap<i32, (String, bool)>,
	posts: BTreeMap<i32, MPost>,
	follows: BTreeSet<(String, String)>,
	likes: BTreeMap<i32, BTreeSet<String>>,
	next_pid: i32,
	next_sid: i32,
}

impl TweetModel {
	/// The pre-state: `carol` exists with a followers-only default, written
	/// before serving — the same convention as `make_followers_only` in
	/// `src/step.rs:585`, a fixture of the pre-state, not a Step. The
	/// `accounts` table has no `AUTOINCREMENT` id, so the counters still
	/// start at one.
	fn new() -> Self {
		Self {
			accounts: BTreeMap::from([("carol".to_string(), ("pw0".to_string(), 1))]),
			sessions: BTreeMap::new(),
			posts: BTreeMap::new(),
			follows: BTreeSet::new(),
			likes: BTreeMap::new(),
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

	/// `follow-user` / `failed-access`, and the schema's foreign keys: an
	/// unregistered followee is `Denied` (documented deviation).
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

	/// `successful-post` / `successful-reply` / `failed-reply` /
	/// `failed-access`: a top-level post takes the account's default
	/// (`new-post`), a reply the parent's (`t-reply-vis`), and the post is
	/// stored live under a fresh id.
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
			MPost {
				author: user,
				text: text.to_string(),
				visibility,
				status: 0,
				parent,
			},
		);
		Outcome::CreatedPost(pid)
	}

	/// `read-post-logged-in` / `read-post-anonymously` /
	/// `cant-read-post-*`: the logged-in read answers whenever
	/// `can-read-post` holds, the anonymous one for public live posts only
	/// (the spec defines no constructor for an anonymous read of anything
	/// else; `Denied` is the only sane `to-output` mapping — documented
	/// deviation).
	fn read(&self, sid: Option<i32>, pid: i32) -> Outcome {
		match sid {
			Some(sid) => match self.valid(sid) {
				None => Outcome::Expired,
				Some(user) => match self.posts.get(&pid) {
					None => Outcome::Denied,
					Some(post) => {
						if post.status != 0
							|| (post.visibility == 1
								&& !self.follows.contains(&(user, post.author.clone())))
						{
							Outcome::Denied
						} else {
							self.returned(pid, post)
						}
					}
				},
			},
			None => match self.posts.get(&pid) {
				Some(post) if post.visibility == 0 && post.status == 0 => self.returned(pid, post),
				Some(_) | None => Outcome::Denied,
			},
		}
	}

	/// `return-post`: the like *count* and the reply list, newest first
	/// (`replies-of` orders by id descending).
	fn returned(&self, pid: i32, post: &MPost) -> Outcome {
		let likes = self.likes.get(&pid).map_or(0, BTreeSet::len);
		let replies: Vec<i32> = self
			.posts
			.iter()
			.filter(|(_, p)| p.parent == Some(pid))
			.map(|(id, _)| *id)
			.rev()
			.collect();
		Outcome::ReturnedPost {
			author: post.author.clone(),
			text: post.text.clone(),
			likes,
			replies,
		}
	}

	fn stored(&self) -> Stored {
		Stored {
			accounts: self.accounts.clone(),
			sessions: self.sessions.clone(),
			posts: self.posts.clone(),
			follows: self.follows.clone(),
			likes: self.likes.clone(),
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
		// `make_followers_only` in `src/step.rs:585`, a fixture of the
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
		let client = Client::tracked(tweet_app().manage(Arc::new(Mutex::new(conn))))
			.await
			.expect("the local client cannot launch the tweet server");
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

	async fn follow(&self, sid: i32, followee: &str) -> (Status, Option<Value>) {
		let lines = vec![sid.to_string(), followee.to_string()];
		self.call("follow-user", &unlines_crlf(&lines)).await
	}

	async fn post_tweet(&self, sid: i32, text: &str) -> (Status, Option<Value>) {
		let lines = vec![sid.to_string(), text.to_string()];
		self.call("post-tweet", &unlines_crlf(&lines)).await
	}

	async fn post_reply(&self, sid: i32, text: &str, pid: i32) -> (Status, Option<Value>) {
		let lines = vec![sid.to_string(), text.to_string(), pid.to_string()];
		self.call("post-reply", &unlines_crlf(&lines)).await
	}

	async fn get_tweet(&self, sid: Option<i32>, pid: i32) -> (Status, Option<Value>) {
		let lines = match sid {
			Some(sid) => vec![sid.to_string(), pid.to_string()],
			None => vec![pid.to_string()],
		};
		self.call("get-tweet", &unlines_crlf(&lines)).await
	}

	/// A fixture of the pre-state, written through the reader connection:
	/// the flow drives no `like` endpoint, so a like row is what a previous
	/// task would have stored (the same convention as the carol seed).
	async fn like(&self, pid: i32, username: &str) {
		let mut reader = self.reader.lock().unwrap_or_else(|e| e.into_inner());
		sql_query("INSERT OR IGNORE INTO likes (post_id, username) VALUES (?, ?)")
			.bind::<Integer, _>(pid)
			.bind::<Text, _>(username)
			.execute(&mut *reader)
			.expect("the like fixture stores");
	}

	/// A fixture of the pre-state: the flow drives no `delete-tweet`
	/// endpoint, so the tombstone is what `delete-post` would have left.
	async fn delete_post(&self, pid: i32) {
		let mut reader = self.reader.lock().unwrap_or_else(|e| e.into_inner());
		sql_query("UPDATE posts SET status = 1 WHERE id = ?")
			.bind::<Integer, _>(pid)
			.execute(&mut *reader)
			.expect("the delete fixture stores");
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

/// The cast and the passwords the flow signs up and logs in with: a small
/// pool, so duplicates, wrong passwords and repeated logins all show up.
/// `carol` is the seeded followers-only fixture (password `pw0`).
const USERS: [&str; 3] = ["alice", "bob", "carol"];
const PASSWORDS: [&str; 3] = ["pw0", "pw1", ""];

/// The texts the flow posts: one of them carries a CRLF itself, so the
/// remainder logic of the post-tweet and post-reply bodies is exercised.
const TEXTS: [&str; 4] = ["hello", "world", "a\r\nb", ""];

/// The post ids the store can never hold: `0` is below the `AUTOINCREMENT`
/// floor (ids count from one), `2147483647` is the top of the backend's `i32`
/// narrowing of the spec's `Nat` (`request.rs:27-29`), and the rest are above
/// any counter the flow reaches. Proof: `wf-post-at-no-post` (ImplProofs.agda
/// section 12.6) — no post row exists under any of them, so `post-at` answers
/// `nothing` and every read of one is `cant-read-post-*`.
const NEVER_ISSUED_PIDS: [i32; 4] = [0, 1, 999, i32::MAX];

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
/// resolves to an unused id, the `failed-reply`/`cant-read-post` on
/// `unused`).
fn pid_of(index: i32, pids: &[i32]) -> i32 {
	if index < 0 || index as usize >= pids.len() {
		9999
	} else {
		pids[index as usize]
	}
}

/// One step of the flow, with its session and post ids as indices into the
/// ids issued so far. A negative index means "not issued": for `Post` the
/// parent is absent (a top-level post), for `Get` the read is anonymous;
/// any other out-of-range index resolves to the unused id `9999`.
#[derive(Clone, Debug)]
enum Cmd {
	Signup(usize, usize),
	Login(usize, usize),
	Follow(i32, usize),
	Post(i32, usize, i32),
	Get(i32, i32),
}

impl Cmd {
	fn to_action(&self, sids: &[i32], pids: &[i32]) -> Action {
		match self {
			Cmd::Signup(u, p) => Action::Signup(USERS[*u].to_string(), PASSWORDS[*p].to_string()),
			Cmd::Login(u, p) => Action::Login(USERS[*u].to_string(), PASSWORDS[*p].to_string()),
			Cmd::Follow(sid, u) => {
				Action::Follow(LoginToken(sid_of(*sid, sids)), USERS[*u].to_string())
			}
			Cmd::Post(sid, txt, parent) => {
				let tk = LoginToken(sid_of(*sid, sids));
				let txt = TEXTS[*txt].to_string();
				match *parent {
					p if p < 0 => Action::PostTweet(tk, txt),
					p => Action::PostReply(tk, txt, TweetId(pid_of(p, pids))),
				}
			}
			Cmd::Get(sid, pid) => {
				let tk = (*sid >= 0).then(|| LoginToken(sid_of(*sid, sids)));
				Action::GetTweet(tk, TweetId(pid_of(*pid, pids)))
			}
		}
	}

	/// The same step through the model of the spec.
	fn apply(&self, model: &mut TweetModel, sids: &[i32], pids: &[i32]) -> Outcome {
		match self {
			Cmd::Signup(u, p) => model.signup(USERS[*u], PASSWORDS[*p]),
			Cmd::Login(u, p) => model.login(USERS[*u], PASSWORDS[*p]),
			Cmd::Follow(sid, u) => model.follow(sid_of(*sid, sids), USERS[*u]),
			Cmd::Post(sid, txt, parent) => {
				let parent = (*parent >= 0).then(|| pid_of(*parent, pids));
				model.publish(sid_of(*sid, sids), TEXTS[*txt], parent)
			}
			Cmd::Get(sid, pid) => {
				let sid = (*sid >= 0).then(|| sid_of(*sid, sids));
				model.read(sid, pid_of(*pid, pids))
			}
		}
	}
}

impl Arbitrary for Cmd {
	fn arbitrary(g: &mut Gen) -> Self {
		// An index is either in `0..6` — naming an id the flow may have
		// issued — or negative, which resolves to the unused id `9999` (and
		//, for `Post`/`Get`, to "no parent"/"anonymous").
		let idx = |g: &mut Gen| {
			if bool::arbitrary(g) {
				(i64::arbitrary(g).rem_euclid(6)) as i32 - 1
			} else {
				(usize::arbitrary(g) % 6) as i32
			}
		};
		match usize::arbitrary(g) % 5 {
			0 => Cmd::Signup(
				usize::arbitrary(g) % USERS.len(),
				usize::arbitrary(g) % PASSWORDS.len(),
			),
			1 => Cmd::Login(
				usize::arbitrary(g) % USERS.len(),
				usize::arbitrary(g) % PASSWORDS.len(),
			),
			2 => Cmd::Follow(idx(g), usize::arbitrary(g) % USERS.len()),
			3 => Cmd::Post(idx(g), usize::arbitrary(g) % TEXTS.len(), idx(g)),
			_ => Cmd::Get(idx(g), idx(g)),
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
		let actions: Vec<Cmd> = (0..usize::arbitrary(g) % 12)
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
	let mut flow = Flow::new("tweet-flow").await;
	let mut model = TweetModel::new();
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
		// `publish`'s premise `post-at before pid ≡ unused`: the id it
		// issues was not in the store before the step. Proof:
		// `wf-publish-issues-unused` under the `wf-fresh-pid` invariant.
		if let Outcome::IssuedSession(sid) = expected
			&& before.sessions.contains_key(&sid)
		{
			return Err(format!(
				"{ctx}: the session id {sid} was used before the step"
			));
		}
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
		// The stored world equals the modelled one after every step, which is
		// also what makes every `failed-*` constructor's "world unchanged"
		// clause hold: the model never changes it.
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
// Properties (proofs in ImplProofs.agda sections 8, 10 and 12)
// ---------------------------------------------------------------------------

quickcheck! {
	/// The tweet-creation flow over the wire: a random sequence of signup,
	/// login, follow, post-tweet, post-reply and get-tweet (anonymous and
	/// authenticated), dispatched over the local client to a server that
	/// executes on a database file. Every answer is the `Step` constructor
	/// the model prescribes, on the wire `to-output ∘ to-response` maps it
	/// to; every issued post id was unused before the step (`publish`); the
	/// stored accounts, sessions, posts, follows and likes equal the
	/// modelled ones after every step — so a `failed-reply`, a
	/// `failed-access` and every `read-post` leave the world unchanged, a
	/// top-level post takes the account's default visibility, a reply takes
	/// the parent's, and the parent's reply list gains the new id.
	/// Proofs: `wd-post-tweet`, `wd-post-reply`, `wd-get-tweet-auth`,
	/// `wd-get-tweet-anon` (section 10) for the wire half, `t-publish-post`,
	/// `t-publish-reply`, `t-publish-reply-denied`, `t-publish-expired`,
	/// `t-follow`, `t-read-post`, `t-read-post-anonymous` (section 8) and
	/// section 12: `wf-publish-denied-inert`, `wf-publish-expired-inert`,
	/// `wf-follow-denied-inert`, `wf-read-anon-inert`, `wf-read-auth-inert`,
	/// the `wf-fresh-pid` invariant with its six preservation lemmas,
	/// `wf-publish-issues-unused`, `wf-publish-next-unused`,
	/// `wf-reply-next-unused`, `wf-post-default-vis`,
	/// `wf-reply-everyone-parent-vis`, `wf-reply-followers-only-parent-vis`,
	/// `wf-reply-updates-parent`, `wf-read-after-publish`; the sequence
	/// statement is `wft-seq` over `WFTweet`.
	fn prop_tweet_flow(sc: Scenario) -> bool {
		run_sync(run(&sc, false)).unwrap_or_else(|e| panic!("{e}"));
		true
	}

	/// The same flow with the database closed and reopened halfway: the new
	/// server instance reads the accounts, sessions, posts, follows and
	/// likes the flow already left behind — including the post ids the
	/// `AUTOINCREMENT` counter has spent — and the rest of the sequence
	/// behaves exactly as if the restart had not happened. The reentrancy is
	/// the loop's contract (`boot-dbⁿ-idem`, `boot-preserves-data`, section
	/// 1); the steps after the restart are proved by the same lemmas as
	/// above.
	fn prop_tweet_flow_restarts(sc: Scenario) -> bool {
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

#[rocket::async_test]
async fn post_tweet_defaults_to_the_account_visibility_and_reads_back() {
	let flow = Flow::new("post-tweet").await;
	flow.signup("alice", "pw").await;
	let (_status, json) = flow.login("alice", "pw").await;
	let sid = issued_sid(&json);

	// `successful-post` / `new-post`: a top-level post takes the account's
	// default visibility — `everyone` for a registered account — is live,
	// and `to-output (created-post pid) = tweet-id pid`, the id as a quoted
	// string. Proof: `t-publish-post`, `wf-post-default-vis`,
	// `wf-publish-issues-unused`, `wd-post-tweet`.
	let (status, json) = flow.post_tweet(sid, "hello").await;
	assert_eq!(
		(status, json),
		(Status::Ok, Some(serde_json::json!({ "tweet_id": "1" }))),
		"post-tweet"
	);
	assert_eq!(
		flow.state().posts,
		BTreeMap::from([(
			1,
			MPost {
				author: "alice".to_string(),
				text: "hello".to_string(),
				visibility: 0,
				status: 0,
				parent: None,
			}
		)])
	);

	// `read-post-anonymously`: the public live post reads back to an
	// anonymous reader with its fields, like count and (empty) reply list.
	// Proof: `t-read-post-anonymous`, `wf-read-after-publish`,
	// `wd-get-tweet-anon`.
	let (status, json) = flow.get_tweet(None, 1).await;
	assert_eq!(
		(status, json),
		(
			Status::Ok,
			Some(serde_json::json!({
				"username": "alice",
				"text": "hello",
				"likes": 0,
				"replies": [],
			})),
		),
		"anonymous read"
	);

	// A second post for the same account gets the next id: the counter moved
	// and the issued id was unused before. Proof: `wf-publish-next-unused`,
	// `wf-fresh-pid`, `wf-fresh-publish`.
	let (status, json) = flow.post_tweet(sid, "world").await;
	assert_eq!(
		(status, json),
		(Status::Ok, Some(serde_json::json!({ "tweet_id": "2" }))),
		"second post"
	);

	// The posts survive closing and reopening the database: the state lives
	// in the file, not in the connection (reentrancy: `boot-dbⁿ-idem`,
	// `boot-preserves-data`, section 1), and the `AUTOINCREMENT` counter
	// comes back with it.
	let stored = flow.state();
	let flow = flow.restart().await;
	assert_eq!(flow.state(), stored);
	let (status, json) = flow.get_tweet(None, 1).await;
	assert_eq!(status, Status::Ok, "read after restart");
	assert_eq!(
		json.expect("the returned post")["replies"],
		serde_json::json!([]),
		"the read-back reply list"
	);
	flow.shutdown().await;
}

#[rocket::async_test]
async fn followers_only_posts_stay_private() {
	let flow = Flow::new("private").await;
	// `carol` is the seeded followers-only fixture.
	let (_status, json) = flow.login("carol", "pw0").await;
	let carol = issued_sid(&json);
	flow.signup("bob", "pw").await;
	let (_status, json) = flow.login("bob", "pw").await;
	let bob = issued_sid(&json);

	// `successful-post` with the followers-only default. Proof:
	// `wf-post-default-vis`, `t-publish-post`.
	let (status, json) = flow.post_tweet(carol, "secret").await;
	assert_eq!(
		(status, json),
		(Status::Ok, Some(serde_json::json!({ "tweet_id": "1" }))),
		"post-tweet"
	);
	assert_eq!(flow.state().posts[&1].visibility, 1);

	// An anonymous read of a followers-only post is `denied`: the spec
	// defines no `Step` constructor for it (documented deviation). Proof:
	// `t-read-post-anonymous-denied`, `wf-read-anon-inert`.
	let (status, json) = flow.get_tweet(None, 1).await;
	assert_eq!((status, json), denied(), "anonymous read");

	// The author herself cannot read her own followers-only post:
	// `can-read-post` has no author exemption. Proof: `t-read-post-failed`,
	// `wf-read-auth-inert`.
	let (status, json) = flow.get_tweet(Some(carol), 1).await;
	assert_eq!((status, json), denied(), "author read");

	// A non-follower is denied too. Proof: `t-read-post-failed`,
	// `wf-read-auth-inert`.
	let (status, json) = flow.get_tweet(Some(bob), 1).await;
	assert_eq!((status, json), denied(), "non-follower read");

	// After bob follows carol the post is readable, with its fields.
	// Proof: `t-follow`, `t-read-post`, `wf-fresh-follow`,
	// `wf-follow-denied-inert` does not apply (the follow succeeds).
	let (status, json) = flow.follow(bob, "carol").await;
	assert_eq!((status, json), (Status::Ok, None), "follow");
	let (status, json) = flow.get_tweet(Some(bob), 1).await;
	assert_eq!(
		(status, json),
		(
			Status::Ok,
			Some(serde_json::json!({
				"username": "carol",
				"text": "secret",
				"likes": 0,
				"replies": [],
			})),
		),
		"follower read"
	);
	flow.shutdown().await;
}

#[rocket::async_test]
async fn reply_visibility_follows_the_parent() {
	let flow = Flow::new("reply-vis").await;
	flow.signup("alice", "pw").await;
	flow.signup("bob", "pw").await;
	let (_status, json) = flow.login("alice", "pw").await;
	let alice = issued_sid(&json);
	let (_status, json) = flow.login("bob", "pw").await;
	let bob = issued_sid(&json);
	let (_status, json) = flow.login("carol", "pw0").await;
	let carol = issued_sid(&json);

	let (_status, json) = flow.post_tweet(bob, "public").await;
	let public = issued_pid(&json);
	let (_status, json) = flow.post_tweet(carol, "private").await;
	let private = issued_pid(&json);

	// alice follows carol so she can read the private post.
	let (status, json) = flow.follow(alice, "carol").await;
	assert_eq!((status, json), (Status::Ok, None), "follow");

	// `successful-reply` with an `everyone` parent gives the account's
	// default visibility. Proof: `wf-reply-everyone-parent-vis`,
	// `t-publish-reply`, `wd-post-reply`.
	let (_status, json) = flow.post_reply(alice, "answer", public).await;
	let r1 = issued_pid(&json);
	assert_eq!(flow.state().posts[&r1].visibility, 0);

	// An `everyone` parent with a followers-only default gives
	// followers-only. Proof: `wf-reply-followers-only-parent-vis`,
	// `t-publish-reply`.
	let (_status, json) = flow.post_reply(carol, "answer", public).await;
	let r2 = issued_pid(&json);
	assert_eq!(flow.state().posts[&r2].visibility, 1);

	// A followers-only parent gives followers-only, whatever the default.
	// bob must follow carol to read the private post first. Proof:
	// `t-follow`, `wf-reply-followers-only-parent-vis`, `t-publish-reply`.
	let (status, json) = flow.follow(bob, "carol").await;
	assert_eq!((status, json), (Status::Ok, None), "follow");
	let (_status, json) = flow.post_reply(bob, "secret answer", private).await;
	let r3 = issued_pid(&json);
	assert_eq!(flow.state().posts[&r3].visibility, 1);

	// The parents' reply lists gain the new ids, newest first, and the
	// returned post carries them. Proof: `wf-reply-updates-parent`,
	// `wf-update-replies-ids`, `wf-reply-fresh`, `t-read-post`.
	let (status, json) = flow.get_tweet(Some(bob), public).await;
	assert_eq!(
		(status, json),
		(
			Status::Ok,
			Some(serde_json::json!({
				"username": "bob",
				"text": "public",
				"likes": 0,
				"replies": [r2, r1],
			})),
		),
		"public replies"
	);
	let (status, json) = flow.get_tweet(Some(alice), private).await;
	assert_eq!(
		(status, json),
		(
			Status::Ok,
			Some(serde_json::json!({
				"username": "carol",
				"text": "private",
				"likes": 0,
				"replies": [r3],
			})),
		),
		"private replies"
	);

	// The replies' `parent` points at the parent. Proof:
	// `wf-reply-updates-parent`.
	assert_eq!(flow.state().posts[&r1].parent, Some(public));
	assert_eq!(flow.state().posts[&r2].parent, Some(public));
	assert_eq!(flow.state().posts[&r3].parent, Some(private));
	flow.shutdown().await;
}

#[rocket::async_test]
async fn replying_to_an_unreadable_or_missing_post_is_denied() {
	let flow = Flow::new("reply-denied").await;
	flow.signup("alice", "pw").await;
	let (_status, json) = flow.login("alice", "pw").await;
	let alice = issued_sid(&json);
	let (_status, json) = flow.login("carol", "pw0").await;
	let carol = issued_sid(&json);
	let (_status, json) = flow.post_tweet(carol, "private").await;
	let private = issued_pid(&json);
	let before = flow.state();

	// `failed-reply`: carol's followers-only post is unreadable for alice
	// (she does not follow her), so the reply is `denied` — and stores
	// nothing. Proof: `t-publish-reply-denied`, `wf-publish-denied-inert`.
	let (status, json) = flow.post_reply(alice, "ghost", private).await;
	assert_eq!((status, json), denied(), "reply to unreadable");

	// A missing parent is unreadable too: `can-read-post` is false for a
	// post that does not exist. Proof: `t-publish-reply-denied`,
	// `wf-publish-denied-inert`.
	let (status, json) = flow.post_reply(alice, "ghost", 999).await;
	assert_eq!((status, json), denied(), "reply to missing");

	// `failed-access`: an invalid session answers `expired` on a reply and
	// on a top-level post alike, and stores nothing. Proof:
	// `t-publish-expired`, `wf-publish-expired-inert`.
	let (status, json) = flow.post_reply(alice + 500, "x", private).await;
	assert_eq!((status, json), expired(), "reply expired");
	let (status, json) = flow.post_tweet(alice + 500, "x").await;
	assert_eq!((status, json), expired(), "post expired");

	// The world is unchanged: the failed constructors leave it untouched.
	// Proof: `wf-publish-denied-inert`, `wf-publish-expired-inert`.
	assert_eq!(flow.state(), before);
	flow.shutdown().await;
}

#[rocket::async_test]
async fn get_tweet_returns_the_fields_and_the_failures() {
	let flow = Flow::new("get-tweet").await;
	flow.signup("alice", "pw").await;
	let (_status, json) = flow.login("alice", "pw").await;
	let alice = issued_sid(&json);
	flow.signup("bob", "pw").await;
	let (_status, json) = flow.login("bob", "pw").await;
	let bob = issued_sid(&json);
	let (status, json) = flow.post_tweet(alice, "hello").await;
	assert_eq!(
		(status, json),
		(Status::Ok, Some(serde_json::json!({ "tweet_id": "1" }))),
		"post"
	);

	// The like row is a fixture: the flow drives no `like` endpoint.
	flow.like(1, "bob").await;

	// `read-post-logged-in`: the returned post carries the like *count* and
	// the reply list. Proof: `t-read-post`, `wf-read-auth-inert`,
	// `wd-get-tweet-auth`.
	let (status, json) = flow.get_tweet(Some(alice), 1).await;
	assert_eq!(
		(status, json),
		(
			Status::Ok,
			Some(serde_json::json!({
				"username": "alice",
				"text": "hello",
				"likes": 1,
				"replies": [],
			})),
		),
		"authenticated read"
	);

	// A reply shows up in the reply list. Proof: `t-publish-reply`,
	// `wf-reply-updates-parent`, `t-read-post`.
	let (status, json) = flow.post_reply(bob, "answer", 1).await;
	assert_eq!(
		(status, json),
		(Status::Ok, Some(serde_json::json!({ "tweet_id": "2" }))),
		"reply"
	);
	let (status, json) = flow.get_tweet(Some(alice), 1).await;
	assert_eq!(
		(status, json),
		(
			Status::Ok,
			Some(serde_json::json!({
				"username": "alice",
				"text": "hello",
				"likes": 1,
				"replies": [2],
			})),
		),
		"read with reply"
	);

	// Deleted: the tombstone is a fixture (the flow drives no delete
	// endpoint); a deleted post is denied to everyone, logged in and
	// anonymous. Proof: `t-read-post-failed` (the live premise),
	// `t-read-post-anonymous-denied`, `wf-read-auth-inert`,
	// `wf-read-anon-inert`.
	flow.delete_post(1).await;
	// Every answer below is a failure, and a read never writes: the store
	// taken after the fixture is the one the flow must still hold. Proof:
	// `wf-read-auth-inert`, `wf-read-anon-inert` (section 12).
	let before = flow.state();
	let (status, json) = flow.get_tweet(Some(alice), 1).await;
	assert_eq!((status, json), denied(), "deleted read");
	let (status, json) = flow.get_tweet(None, 1).await;
	assert_eq!((status, json), denied(), "deleted anonymous read");

	// Missing: denied, logged in and anonymous. Proof:
	// `t-read-post-failed-missing`, `wf-read-auth-inert`,
	// `wf-read-anon-inert`.
	let (status, json) = flow.get_tweet(Some(alice), 999).await;
	assert_eq!((status, json), denied(), "missing read");
	let (status, json) = flow.get_tweet(None, 999).await;
	assert_eq!((status, json), denied(), "missing anonymous read");

	// Invalid session: expired (the session check comes first). Proof:
	// `t-read-post-failed` (the valid-session premise),
	// `wf-read-auth-inert`.
	let (status, json) = flow.get_tweet(Some(alice + 500), 1).await;
	assert_eq!((status, json), expired(), "expired read");

	// None of the failed reads stored anything: no tombstone, like row,
	// session or account moved. Proof: `wf-read-auth-inert`,
	// `wf-read-anon-inert`.
	assert_eq!(flow.state(), before);
	flow.shutdown().await;
}

#[rocket::async_test]
async fn a_post_id_the_store_never_issued_is_denied() {
	let flow = Flow::new("get-tweet-never-issued").await;
	flow.signup("alice", "pw").await;
	let (_status, json) = flow.login("alice", "pw").await;
	let alice = issued_sid(&json);

	// The store holds accounts and sessions and no post: `AUTOINCREMENT`
	// counts from one, so id `0` is below the floor, id `1` is the first id
	// the counter will hand out, and `999` and `2147483647` (the top of the
	// backend's `i32` narrowing of the spec's `Nat`) are above it. None of
	// them names a stored post, so `post-at` answers `nothing` for every one
	// of them and both `get-tweet` bodies deny. Proof:
	// `wf-post-at-no-post` (section 12.6), `t-read-post-failed-missing`; the
	// inertness is section 12.2's `wf-read-anon-inert`, `wf-read-auth-inert`.
	let before = flow.state();
	assert!(before.posts.is_empty());
	for pid in NEVER_ISSUED_PIDS {
		let (status, json) = flow.get_tweet(Some(alice), pid).await;
		assert_eq!((status, json), denied(), "read of never-issued {pid}");
		let (status, json) = flow.get_tweet(None, pid).await;
		assert_eq!(
			(status, json),
			denied(),
			"anonymous read of never-issued {pid}"
		);
	}

	// An invalid session denies before the id is looked at, and an id the
	// store never issued does not change that. Proof: `t-access-inert`,
	// `wf-read-auth-inert`.
	let (status, json) = flow.get_tweet(Some(alice + 500), 0).await;
	assert_eq!((status, json), expired(), "expired read of never-issued 0");

	// The reads stored nothing: the world is exactly the one taken before
	// them. Proof: `wf-read-anon-inert`, `wf-read-auth-inert` (section 12.2).
	assert_eq!(flow.state(), before);

	// The first publish takes id `1` — the id that was denied above — and
	// only that id becomes readable; the others stay denied. Proof:
	// `t-publish-post`, `wf-publish-issues-unused`, `wf-read-after-publish`,
	// and §12.6 again for the ids the publish does not issue.
	let (status, json) = flow.post_tweet(alice, "hello").await;
	assert_eq!(
		(status, json),
		(Status::Ok, Some(serde_json::json!({ "tweet_id": "1" }))),
		"post"
	);
	let (status, json) = flow.get_tweet(None, 1).await;
	assert_eq!(
		(status, json),
		(
			Status::Ok,
			Some(serde_json::json!({
				"username": "alice",
				"text": "hello",
				"likes": 0,
				"replies": [],
			})),
		),
		"read of the first post"
	);
	for pid in NEVER_ISSUED_PIDS.iter().filter(|pid| **pid != 1) {
		let (status, json) = flow.get_tweet(None, *pid).await;
		assert_eq!(
			(status, json),
			denied(),
			"anonymous read of never-issued {pid}"
		);
		let (status, json) = flow.get_tweet(Some(alice), *pid).await;
		assert_eq!((status, json), denied(), "read of never-issued {pid}");
	}
	flow.shutdown().await;
}

#[rocket::async_test]
async fn crlf_text_survives_the_round_trip() {
	let flow = Flow::new("crlf").await;
	flow.signup("alice", "pw").await;
	let (_status, json) = flow.login("alice", "pw").await;
	let alice = issued_sid(&json);

	// The text line may itself contain CRLF: `unlines-crlf` puts a CRLF
	// after every line and the parser recovers the text as the remainder —
	// everything between the token and, for post-reply, the last line.
	// Proof: `rt-post-tweet`, `rt-post-reply` (section 9), decoded by
	// `wd-post-tweet`/`wd-post-reply` (section 10).
	let (status, json) = flow.post_tweet(alice, "a\r\nb").await;
	assert_eq!(
		(status, json),
		(Status::Ok, Some(serde_json::json!({ "tweet_id": "1" }))),
		"post-tweet"
	);
	assert_eq!(flow.state().posts[&1].text, "a\r\nb");
	let (status, json) = flow.get_tweet(None, 1).await;
	assert_eq!(
		(status, json),
		(
			Status::Ok,
			Some(serde_json::json!({
				"username": "alice",
				"text": "a\r\nb",
				"likes": 0,
				"replies": [],
			})),
		),
		"read back"
	);
	let (status, json) = flow.post_reply(alice, "x\r\ny", 1).await;
	assert_eq!(
		(status, json),
		(Status::Ok, Some(serde_json::json!({ "tweet_id": "2" }))),
		"post-reply"
	);
	assert_eq!(flow.state().posts[&2].text, "x\r\ny");
	flow.shutdown().await;
}

#[rocket::async_test]
async fn malformed_bodies_are_rejected() {
	let flow = Flow::new("bad-body").await;
	// Transport contracts, not spec `∀`s: `to-request` only emits a
	// well-formed body — a canonical decimal token and the endpoint's field
	// count — and `Interface.agda` defines no parsing of a malformed
	// request. Proof: section 9's `parseNum1` and the field-count lemmas
	// (`rt-num1`, `rt-num2`, `rt-tok-text`).
	let (status, json) = flow.call("post-tweet", "abc\r\n").await;
	assert_eq!(status, Status::BadRequest);
	assert_eq!(
		json.expect("an error body")["error"],
		serde_json::json!("BadNumber")
	);
	let (status, json) = flow.call("post-reply", "1\r\n").await;
	assert_eq!(status, Status::BadRequest);
	assert_eq!(
		json.expect("an error body")["error"],
		serde_json::json!("WrongFieldCount")
	);
	let (status, json) = flow.call("post-reply", "x\r\ny\r\n").await;
	assert_eq!(status, Status::BadRequest);
	assert_eq!(
		json.expect("an error body")["error"],
		serde_json::json!("BadNumber")
	);
	let (status, json) = flow.call("get-tweet", "1\r\n2\r\n3\r\n").await;
	assert_eq!(status, Status::BadRequest);
	assert_eq!(
		json.expect("an error body")["error"],
		serde_json::json!("WrongFieldCount")
	);
	// None of the rejections stored anything.
	let state = flow.state();
	assert_eq!(state.accounts.len(), 1);
	assert!(state.accounts.contains_key("carol"));
	assert!(state.posts.is_empty());
	assert!(state.sessions.is_empty());
	flow.shutdown().await;
}

#[rocket::async_test]
async fn the_mirrored_routes_are_the_production_routes() {
	// The mirror exists only because the wired server answers parsed
	// commands, not outcomes (`src/server.rs:28-30`). This test pins the
	// mirror against the production `server::rocket()`: the six endpoints
	// the flow uses are production routes answering the `Command`
	// `from-input` assigns, and a malformed body is rejected identically by
	// both — the same `parse_action` decision, the same `ApiError`. When
	// the execution task lands and the mirror's handlers are replaced by
	// the production ones, this test keeps passing.
	let flow = Flow::new("parity").await;
	let prod = Client::tracked(server::rocket())
		.await
		.expect("the local client cannot launch the production server");

	// The six endpoints, in the order the flow would use them: production
	// answers the parsed command, the mirror the outcome wire of the same
	// request over its own database.
	let mut model = TweetModel::new();
	let actions = [
		Action::Signup("alice".to_string(), "pw".to_string()),
		Action::Login("alice".to_string(), "pw".to_string()),
		Action::PostTweet(LoginToken(1), "hello".to_string()),
		Action::PostReply(LoginToken(1), "answer".to_string(), TweetId(1)),
		Action::Follow(LoginToken(1), "carol".to_string()),
		Action::GetTweet(Some(LoginToken(1)), TweetId(1)),
		Action::GetTweet(None, TweetId(1)),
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
			Action::PostTweet(LoginToken(sid), txt) => model.publish(*sid, txt, None),
			Action::PostReply(LoginToken(sid), txt, TweetId(pid)) => {
				model.publish(*sid, txt, Some(*pid))
			}
			Action::Follow(LoginToken(sid), u) => model.follow(*sid, u),
			Action::GetTweet(tk, TweetId(pid)) => {
				model.read(tk.as_ref().map(|LoginToken(s)| *s), *pid)
			}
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
		("post-tweet", "abc\r\n"),
		("post-reply", "1\r\n"),
		("get-tweet", "1\r\n2\r\n3\r\n"),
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
