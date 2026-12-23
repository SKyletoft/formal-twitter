//! Network integration tests for the follow endpoints: `follow-user` and
//! `unfollow-user` over the wire, against a persistent database file.
//!
//! Every request goes out on the local Rocket client as the spec's
//! `to-request` (`Interface.agda:52`) body — the endpoint's lines joined by
//! `unlines-crlf` — and comes back as the JSON of the [`Outcome`] the
//! `Step` constructor `spec/Twitter.agda` prescribes. The flow runs over a
//! database *file* that is opened, migrated and served by one server
//! instance, closed, and reopened by another: the follow edges, the sessions
//! a `logout` revokes and the `AUTOINCREMENT` ids a flow leaves behind must
//! live in the file, not in the connection.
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
//! # Proofs
//!
//! The wire half of the pipeline is `backend/ImplProofs.agda` section 10:
//! `wd-follow` and `wd-unfollow` decode the two-line bodies of these two
//! endpoints to `follow` and `unfollow`, over the section 9 token+text
//! decoder (`rt-tok-text`, the username CR/LF-free). The step half is
//! section 8.6: `t-follow` (`follow-user`), `t-follow-deviation` (the
//! unregistered-followee deviation — the schema's foreign keys, while the
//! spec's `follow-user` has no existence premise), `t-unfollow`
//! (`unfollow-user`) and `t-access-inert` (`failed-access`); the setup
//! endpoints are sections 8.6, 11 and 12 (`t-register-fresh`,
//! `t-login-success`, `t-logout`, `t-publish-post`, `t-read-post`). Section
//! 14 states what the *flow* adds on top of those single-step equations —
//! the sequence statement `wff-seq` over `WFFollow`, the inertness of every
//! denied or expired follow and unfollow (`wf-follow-unregistered-inert`,
//! `wf-follow-expired-inert`, `wf-unfollow-expired-inert`), and the
//! post-state of the two successful mutations over the sequence
//! (`wf-follow-success`, `wf-unfollow-success`) — which is what the
//! per-step "the stored world equals the modelled one" check below verifies.
//! A follow edge is stored under the schema's primary key `(follower,
//! followee)`, so re-following is idempotent and unfollowing an absent edge
//! stores nothing: that deduplication is section 5
//! (`prop_duplicate_inserts_are_deduplicated`, `uniq-dedup-on`). The
//! restart checks are transport contracts of the reentrancy the loop
//! requires (`boot-dbⁿ-idem`, `boot-preserves-data` in section 1), not spec
//! `∀`s.
//!
//! # The pre-state fixture
//!
//! `register` always stores `everyone` (`create-account`), so a
//! followers-only account cannot be produced by the flow itself: `carol` is
//! seeded with a followers-only default before the server serves — the same
//! convention as `make_followers_only` in `src/step.rs:585`, a fixture of
//! the pre-state, not a Step. The fixture is what makes the follow→read
//! interaction below observable: a followers-only post is unreadable until
//! the reader follows its author, and unreadable again after an unfollow.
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
/// posts the auth and setup endpoints and the two follow endpoints under
/// test — each of the latter the two lines `show tk` and the CR/LF-free
/// username.
fn body_lines(a: &Action) -> (&'static str, Vec<String>) {
	let n = |x: i32| x.to_string();
	match a {
		Action::Follow(LoginToken(tk), u) => ("follow-user", vec![n(*tk), u.clone()]),
		Action::Unfollow(LoginToken(tk), u) => ("unfollow-user", vec![n(*tk), u.clone()]),
		Action::PostTweet(LoginToken(tk), txt) => ("post-tweet", vec![n(*tk), txt.clone()]),
		Action::GetTweet(Some(LoginToken(tk)), TweetId(twt)) => {
			("get-tweet", vec![n(*tk), n(*twt)])
		}
		Action::GetTweet(None, TweetId(twt)) => ("get-tweet", vec![n(*twt)]),
		Action::Signup(u, p) => ("signup", vec![u.clone(), p.clone()]),
		Action::Login(u, p) => ("login", vec![u.clone(), p.clone()]),
		Action::Logout(LoginToken(tk)) => ("logout", vec![n(*tk)]),
		Action::PostReply(..)
		| Action::DeleteTweet(..)
		| Action::Like(..)
		| Action::Unlike(..)
		| Action::GlobalTimeline(..)
		| Action::PrivateTimeline(..) => panic!("the follow flow posts none of these: {a:?}"),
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
// The server under test: the follow flow's routes, executing on a file database
// ---------------------------------------------------------------------------

/// The status and JSON body `to-output ∘ to-response` of `Interface.agda`
/// prescribes for an [`Outcome`]: `success` is `ok` (200 and no body at
/// all), the failures answer the error bodies of `to-response` under their
/// own status, and the issued session and the created post answer the JSON
/// objects `to-response` spells out — the ids as quoted strings, exactly as
/// `"{\"tweet_id\": \"" ++ show pid ++ "\"}"` writes them.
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
api_route!(get_tweet, "/api/get-tweet");

/// The endpoints the flow needs: the three auth endpoints to establish
/// accounts and sessions (and to revoke one), the two follow endpoints under
/// test, `post-tweet` to build a world to follow into and `get-tweet` to
/// read it back — the follow→read interaction the fixture exercises.
fn follow_app() -> Rocket<Build> {
	rocket::build().mount(
		"/",
		routes![
			signup,
			login,
			logout,
			follow_user,
			unfollow_user,
			post_tweet,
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
	posts: BTreeMap<i32, FPost>,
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
struct FPost {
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
					FPost {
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

/// The model of the spec's `Step` constructors the follow flow drives: an
/// account is a username, its password and its default visibility, a session
/// an id, its user and its revoked flag, a post the stored fields, an edge
/// the (follower, followee) pair, and ids are handed out by counters.
/// Written from the `Step` constructors — `follow-user`, `unfollow-user`,
/// `add-follower`/`remove-follower`, `failed-access` — not from the code.
#[derive(Clone, Debug)]
struct FollowModel {
	accounts: BTreeMap<String, (String, i32)>,
	sessions: BTreeMap<i32, (String, bool)>,
	posts: BTreeMap<i32, FPost>,
	follows: BTreeSet<(String, String)>,
	likes: BTreeMap<i32, BTreeSet<String>>,
	timelines: BTreeMap<i32, i32>,
	next_pid: i32,
	next_sid: i32,
}

impl FollowModel {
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

	/// `successful-post`: a top-level post takes the account's default
	/// visibility (`new-post`) and is stored live under a fresh id, with its
	/// timeline entry (`seq = pid`).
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
			FPost {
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

	/// `follow-user` / `failed-access`, and the schema's foreign keys: an
	/// unregistered followee is `Denied` (documented deviation). The edge
	/// set is set-like (`add-follower` is idempotent, and the `follows`
	/// primary key `(follower, followee)` collapses a repeat), so following
	/// a name the user already follows stores nothing new.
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
	/// violate, so an unregistered followee is `Success` too.
	fn unfollow(&mut self, sid: i32, followee: &str) -> Outcome {
		let Some(user) = self.valid(sid) else {
			return Outcome::Expired;
		};
		self.follows.remove(&(user, followee.to_string()));
		Outcome::Success
	}

	/// `read-post-logged-in` / `read-post-anonymously` /
	/// `cant-read-post-*`: a logged-in read needs a valid session (else
	/// `expired`) and a post the session can read (else `denied`); an
	/// anonymous read only a `everyone` live post.
	fn read(&self, sid: Option<i32>, pid: i32) -> Outcome {
		match sid {
			Some(sid) => match self.valid(sid) {
				None => Outcome::Expired,
				Some(_) => match self.posts.get(&pid) {
					None => Outcome::Denied,
					Some(post) => {
						if self.can_read(sid, pid) {
							self.returned(pid, post)
						} else {
							Outcome::Denied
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
	/// (`replies-of` orders by id descending). The flow never likes and
	/// never replies, so both stay at their base — the count is zero and
	/// the reply list empty.
	fn returned(&self, pid: i32, post: &FPost) -> Outcome {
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
		let client = Client::tracked(follow_app().manage(Arc::new(Mutex::new(conn))))
			.await
			.expect("the local client cannot launch the follow server");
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

	async fn get_tweet(&self, sid: Option<i32>, pid: i32) -> (Status, Option<Value>) {
		let lines = match sid {
			Some(sid) => vec![sid.to_string(), pid.to_string()],
			None => vec![pid.to_string()],
		};
		self.call("get-tweet", &unlines_crlf(&lines)).await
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

/// The names the flow follows and unfollows: the user pool plus one name the
/// flow never registers (`nobody`), so the unregistered-followee deviation
/// (`t-follow-deviation`) shows up — a follow of it is `Denied`, an unfollow
/// of it is `Success` and stores nothing.
const FOLLOWEES: [&str; 4] = ["alice", "bob", "carol", "nobody"];

/// The texts the flow posts: one of them carries a CRLF itself, so the
/// remainder logic of the post-tweet body is exercised.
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
/// resolves to an unused id: a read of it is `denied`, a post of it a
/// top-level post under a fresh id).
fn pid_of(index: i32, pids: &[i32]) -> i32 {
	if index < 0 || index as usize >= pids.len() {
		9999
	} else {
		pids[index as usize]
	}
}

/// One step of the flow, with its session and post ids as indices into the
/// ids issued so far. A negative index means "not issued": for `Get` the
/// session is absent (an anonymous read); any other out-of-range index
/// resolves to the unused id `9999`.
#[derive(Clone, Debug)]
enum Cmd {
	Signup(usize, usize),
	Login(usize, usize),
	Logout(i32),
	Follow(i32, usize),
	Unfollow(i32, usize),
	Post(i32, usize),
	Get(i32, i32),
}

impl Cmd {
	fn to_action(&self, sids: &[i32], pids: &[i32]) -> Action {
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
			Cmd::Get(sid, pid) => {
				let tk = (*sid >= 0).then(|| LoginToken(sid_of(*sid, sids)));
				Action::GetTweet(tk, TweetId(pid_of(*pid, pids)))
			}
		}
	}

	/// The same step through the model of the spec.
	fn apply(&self, model: &mut FollowModel, sids: &[i32], pids: &[i32]) -> Outcome {
		match self {
			Cmd::Signup(u, p) => model.signup(USERS[*u], PASSWORDS[*p]),
			Cmd::Login(u, p) => model.login(USERS[*u], PASSWORDS[*p]),
			Cmd::Logout(sid) => model.logout(sid_of(*sid, sids)),
			Cmd::Follow(sid, f) => model.follow(sid_of(*sid, sids), FOLLOWEES[*f]),
			Cmd::Unfollow(sid, f) => model.unfollow(sid_of(*sid, sids), FOLLOWEES[*f]),
			Cmd::Post(sid, txt) => model.publish(sid_of(*sid, sids), TEXTS[*txt]),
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
		// issued — or negative, which resolves to the unused id `9999`.
		let idx = |g: &mut Gen| {
			if bool::arbitrary(g) {
				(i64::arbitrary(g).rem_euclid(6)) as i32 - 1
			} else {
				(usize::arbitrary(g) % 6) as i32
			}
		};
		match usize::arbitrary(g) % 7 {
			0 => Cmd::Signup(
				usize::arbitrary(g) % USERS.len(),
				usize::arbitrary(g) % PASSWORDS.len(),
			),
			1 => Cmd::Login(
				usize::arbitrary(g) % USERS.len(),
				usize::arbitrary(g) % PASSWORDS.len(),
			),
			2 => Cmd::Logout(idx(g)),
			3 => Cmd::Follow(idx(g), usize::arbitrary(g) % FOLLOWEES.len()),
			4 => Cmd::Unfollow(idx(g), usize::arbitrary(g) % FOLLOWEES.len()),
			5 => Cmd::Post(idx(g), usize::arbitrary(g) % TEXTS.len()),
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
	let mut flow = Flow::new("follow-flow").await;
	let mut model = FollowModel::new();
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
		// The stored world equals the modelled one after every step, which is
		// also what makes every `failed-*` constructor's "world unchanged"
		// clause hold — a denied follow of an unregistered name or an expired
		// follow or unfollow leaves the edges, the sessions, the posts and
		// the counters exactly as they were (`wf-follow-unregistered-inert`,
		// `wf-follow-expired-inert`, `wf-unfollow-expired-inert`, section
		// 14.2) — and what makes a successful follow add the edge to the
		// follow set and nothing else (`wf-follow-success`), a successful
		// unfollow remove it and nothing else (`wf-unfollow-success`), and
		// every `get-tweet` read leave the world alone.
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
// Properties (proofs in ImplProofs.agda sections 8, 10, 11, 12 and 14)
// ---------------------------------------------------------------------------

quickcheck! {
	/// The follow flow over the wire: a random sequence of signup, login,
	/// logout, follow-user, unfollow-user, post-tweet and get-tweet
	/// (anonymous and authenticated), dispatched over the local client to a
	/// server that executes on a database file. Every answer is the `Step`
	/// constructor the model prescribes, on the wire `to-output ∘ to-response`
	/// maps it to; every issued post and session id was unused before the
	/// step; the stored accounts, sessions, posts, follows, likes and
	/// timelines equal the modelled ones after every step — so a denied
	/// `follow-user` of an unregistered name or an expired `follow-user` /
	/// `unfollow-user` leaves the world unchanged, a successful follow adds
	/// the edge to the follow set and nothing else, a successful unfollow
	/// takes it out and nothing else, and every `get-tweet` reads.
	/// Proofs: `wd-follow`, `wd-unfollow` (section 10) for the wire half,
	/// `t-follow`, `t-follow-deviation`, `t-unfollow` and `t-access-inert`
	/// (section 8) for the follow steps, the setup endpoints' `t-register-*`,
	/// `t-login-*`, `t-logout`, `t-publish-post` and `t-read-post` (sections
	/// 8, 11, 12), and section 14: `wf-follow-success`, `wf-unfollow-success`,
	/// `wf-follow-unregistered-inert`, `wf-follow-expired-inert`,
	/// `wf-unfollow-expired-inert`, the sequence statement `wff-seq` over
	/// `WFFollow`; the follow set's deduplication is section 5
	/// (`prop_duplicate_inserts_are_deduplicated`, `uniq-dedup-on`).
	fn prop_follow_flow(sc: Scenario) -> bool {
		run_sync(run(&sc, false)).unwrap_or_else(|e| panic!("{e}"));
		true
	}

	/// The same flow with the database closed and reopened halfway: the new
	/// server instance reads the accounts, sessions, follow edges, posts and
	/// timeline entries the flow already left behind — including the revoked
	/// sessions a `logout` flipped and the post ids the `AUTOINCREMENT`
	/// counter has spent — and the rest of the sequence behaves exactly as if
	/// the restart had not happened. The reentrancy is the loop's contract
	/// (`boot-dbⁿ-idem`, `boot-preserves-data`, section 1); the steps after
	/// the restart are proved by the same lemmas as above.
	fn prop_follow_flow_restarts(sc: Scenario) -> bool {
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

/// Sign up `username`/`password` and log in, returning the session id.
async fn login_with(flow: &Flow, username: &str, password: &str) -> i32 {
	flow.signup(username, password).await;
	let (_status, json) = flow.login(username, password).await;
	issued_sid(&json)
}

#[rocket::async_test]
async fn follow_user_adds_the_edge_once() {
	let flow = Flow::new("follow").await;
	let alice = login_with(&flow, "alice", "pw").await;
	let bob = login_with(&flow, "bob", "pw").await;
	let before = flow.state();

	// `follow-user`: the edge joins the follow set, and the answer is the
	// bodyless `ok` of `to-output success`. Proof: `t-follow`,
	// `wf-follow-success`, `wd-follow`.
	let (status, json) = flow.follow(alice, "bob").await;
	assert_eq!((status, json), ok(), "follow");
	assert_eq!(
		flow.state().follows,
		BTreeSet::from([("alice".to_string(), "bob".to_string())])
	);

	// Following twice is idempotent: `World.follows` is a set
	// (`add-follower` collapses a repeat) and the `follows` table's primary
	// key `(follower, followee)` collapses the second row, so the edge stays
	// one edge. Proof: section 5 (`prop_duplicate_inserts_are_deduplicated`,
	// `uniq-dedup-on`); the stored edge is deduplicated.
	let (status, json) = flow.follow(alice, "bob").await;
	assert_eq!((status, json), ok(), "follow twice");
	let after = flow.state();
	assert_eq!(
		after.follows,
		BTreeSet::from([("alice".to_string(), "bob".to_string())])
	);

	// A second edge is a different row: `carol` joins the set, and `alice`
	// keeps her edge (`follow-user`'s other-followee clause). Proof:
	// `t-follow`.
	let (status, json) = flow.follow(alice, "carol").await;
	assert_eq!((status, json), ok(), "second follow");
	assert_eq!(
		flow.state().follows,
		BTreeSet::from([
			("alice".to_string(), "bob".to_string()),
			("alice".to_string(), "carol".to_string()),
		])
	);

	// A follow by another session is another edge: `bob` follows `carol`.
	// Proof: `t-follow`.
	let (status, json) = flow.follow(bob, "carol").await;
	assert_eq!((status, json), ok(), "bob follows carol");
	assert_eq!(
		flow.state().follows,
		BTreeSet::from([
			("alice".to_string(), "bob".to_string()),
			("alice".to_string(), "carol".to_string()),
			("bob".to_string(), "carol".to_string()),
		])
	);

	// `follow-user` changes the follow set and nothing else: the accounts,
	// sessions, posts, likes and timelines are the ones they were. Proof:
	// `t-follow` (the four "everything else unchanged" clauses of
	// `follow-user`), `wf-follow-success`.
	assert_eq!(after.accounts, before.accounts);
	assert_eq!(after.sessions, before.sessions);
	assert_eq!(after.posts, before.posts);
	assert_eq!(after.likes, before.likes);
	assert_eq!(after.timelines, before.timelines);

	// Self-following is allowed: the spec has no premise that the follower
	// and the followee differ. Proof: `t-follow` (no such premise).
	let (status, json) = flow.follow(alice, "alice").await;
	assert_eq!((status, json), ok(), "self-follow");
	assert!(
		flow.state()
			.follows
			.contains(&("alice".to_string(), "alice".to_string()))
	);
	flow.shutdown().await;
}

#[rocket::async_test]
async fn follow_user_denies_unregistered_followee() {
	let flow = Flow::new("follow-denied").await;
	let alice = login_with(&flow, "alice", "pw").await;
	// `bob` is registered (but never logs in), so the follow below has a
	// registered followee; `nobody` is the name the flow never registers.
	flow.signup("bob", "pw").await;
	let before = flow.state();

	// `t-follow-deviation`: the schema's foreign keys require the followee
	// registered, while the spec's `follow-user` has no existence premise —
	// a documented deviation, mirroring `src/step.rs` — so following an
	// unregistered name answers `denied` with the error body `to-response`
	// prescribes, and no row is stored. Proof: `t-follow-deviation`,
	// `wf-follow-unregistered-inert` (section 14; §12's
	// `wf-follow-denied-inert` states the same fact over the tweet flow's
	// sequence).
	let (status, json) = flow.follow(alice, "nobody").await;
	assert_eq!((status, json), denied(), "unregistered followee");
	assert_eq!(flow.state(), before);

	// The denied follow stores nothing even after a successful one: the
	// successful edge stays and the denied attempt adds nothing. Proof:
	// `t-follow`, `t-follow-deviation`.
	let (status, json) = flow.follow(alice, "bob").await;
	assert_eq!((status, json), ok(), "follow");
	let (status, json) = flow.follow(alice, "nobody").await;
	assert_eq!((status, json), denied(), "unregistered followee");
	let state = flow.state();
	assert_eq!(
		state.follows,
		BTreeSet::from([("alice".to_string(), "bob".to_string())])
	);
	assert_eq!(state.accounts, before.accounts);
	assert_eq!(state.sessions, before.sessions);
	flow.shutdown().await;
}

#[rocket::async_test]
async fn following_an_unregistered_name_is_denied_until_it_registers() {
	let flow = Flow::new("follow-then-register").await;
	let alice = login_with(&flow, "alice", "pw").await;
	let before = flow.state();

	// `t-follow-deviation`: following a name the account table does not hold
	// is `Denied` — the schema's foreign keys, while the spec's `follow-user`
	// has no existence premise — and no row is stored. Proof:
	// `t-follow-deviation`, `wf-follow-unregistered-inert` (section 14).
	let (status, json) = flow.follow(alice, "nobody").await;
	assert_eq!((status, json), denied(), "unregistered followee");
	assert_eq!(flow.state(), before);

	// The denial is decided by the account table *now*, not by a snapshot
	// taken when the session was issued: once `nobody` registers, the same
	// follow succeeds and stores the edge. Proof: `t-register-fresh` for the
	// registration, `t-follow` for the follow (its only premise is a valid
	// session), `wf-follow-success` for the post-state.
	flow.signup("nobody", "pw").await;
	let (status, json) = flow.follow(alice, "nobody").await;
	assert_eq!((status, json), ok(), "follow after registration");
	let state = flow.state();
	assert_eq!(
		state.follows,
		BTreeSet::from([("alice".to_string(), "nobody".to_string())])
	);
	// The registration stored `nobody` with the `everyone` default
	// (`create-account`), and nothing else changed. Proof: `t-register-fresh`.
	assert_eq!(state.accounts.get("nobody").map(|(_, vis)| *vis), Some(0));
	assert_eq!(state.accounts.len(), before.accounts.len() + 1);
	flow.shutdown().await;
}

#[rocket::async_test]
async fn unfollow_user_removes_the_edge() {
	let flow = Flow::new("unfollow").await;
	let alice = login_with(&flow, "alice", "pw").await;
	let bob = login_with(&flow, "bob", "pw").await;
	let carol = login_with(&flow, "carol", "pw0").await;

	// Three edges, so the unfollow has other rows to leave alone. Proof:
	// `t-follow`.
	let (status, json) = flow.follow(alice, "bob").await;
	assert_eq!((status, json), ok(), "follow 1");
	let (status, json) = flow.follow(alice, "carol").await;
	assert_eq!((status, json), ok(), "follow 2");
	let (status, json) = flow.follow(bob, "alice").await;
	assert_eq!((status, json), ok(), "follow 3");
	let (status, json) = flow.follow(carol, "alice").await;
	assert_eq!((status, json), ok(), "follow 4");
	let before = flow.state();

	// `unfollow-user`: the edge leaves the follow set, the other edges stay,
	// and the answer is the bodyless `ok`. Proof: `t-unfollow`,
	// `wf-unfollow-success`, `wd-unfollow`.
	let (status, json) = flow.unfollow(alice, "bob").await;
	assert_eq!((status, json), ok(), "unfollow");
	let after = flow.state();
	assert!(
		!after
			.follows
			.contains(&("alice".to_string(), "bob".to_string()))
	);
	assert_eq!(
		after.follows,
		BTreeSet::from([
			("alice".to_string(), "carol".to_string()),
			("bob".to_string(), "alice".to_string()),
			("carol".to_string(), "alice".to_string()),
		])
	);

	// `unfollow-user` changes the follow set and nothing else. Proof:
	// `t-unfollow` (the four "everything else unchanged" clauses of
	// `unfollow-user`), `wf-unfollow-success`.
	assert_eq!(after.accounts, before.accounts);
	assert_eq!(after.sessions, before.sessions);
	assert_eq!(after.posts, before.posts);
	assert_eq!(after.likes, before.likes);
	assert_eq!(after.timelines, before.timelines);

	// Unfollowing again stores nothing: `remove-follower` has no premise
	// that the edge is there, and the `follows` primary key makes the
	// removal a no-op. Proof: section 5
	// (`prop_duplicate_inserts_are_deduplicated`, `uniq-dedup-on`).
	let (status, json) = flow.unfollow(alice, "bob").await;
	assert_eq!((status, json), ok(), "unfollow twice");
	assert_eq!(flow.state().follows, after.follows);

	// Another user's session unfollows its own edge: `bob` unfollows
	// `alice`, and `alice`'s edges are untouched. Proof: `t-unfollow`.
	let (status, json) = flow.unfollow(bob, "alice").await;
	assert_eq!((status, json), ok(), "bob unfollows");
	assert_eq!(
		flow.state().follows,
		BTreeSet::from([
			("alice".to_string(), "carol".to_string()),
			("carol".to_string(), "alice".to_string()),
		])
	);
	flow.shutdown().await;
}

#[rocket::async_test]
async fn unfollow_user_of_absent_edge_is_inert() {
	let flow = Flow::new("unfollow-inert").await;
	let alice = login_with(&flow, "alice", "pw").await;
	// `bob` is registered but alice does not follow him: the unfollow below
	// is of an absent edge of a *registered* followee.
	flow.signup("bob", "pw").await;
	let before = flow.state();

	// `unfollow-user` of an edge the user does not have is `Success` and
	// stores nothing: `remove-follower` has no premise that the edge is
	// there, and the `DELETE` matches no row. Proof: `t-unfollow`
	// (`t-remove-fol` on an absent edge), section 5
	// (`prop_duplicate_inserts_are_deduplicated`).
	let (status, json) = flow.unfollow(alice, "bob").await;
	assert_eq!((status, json), ok(), "unfollow an absent edge");
	assert_eq!(flow.state(), before);

	// An unregistered followee is `Success` too: the `DELETE` has no
	// foreign key to violate (only `INSERT` does), so the unregistered case
	// is not the follow's deviation here. Proof: `t-unfollow` (no
	// registration premise in `unfollow-user`).
	let (status, json) = flow.unfollow(alice, "nobody").await;
	assert_eq!((status, json), ok(), "unfollow an unregistered name");
	assert_eq!(flow.state(), before);

	// The same after a real edge exists: the unfollow removes that edge and
	// leaves the rest. Proof: `t-unfollow`, `wf-unfollow-success`.
	let (status, json) = flow.follow(alice, "bob").await;
	assert_eq!((status, json), ok(), "follow");
	let (status, json) = flow.unfollow(alice, "bob").await;
	assert_eq!((status, json), ok(), "unfollow");
	let state = flow.state();
	assert!(state.follows.is_empty());
	assert_eq!(state.accounts, before.accounts);
	assert_eq!(state.sessions, before.sessions);
	flow.shutdown().await;
}

#[rocket::async_test]
async fn follow_unfollow_expired_session_inert() {
	let flow = Flow::new("follow-expired").await;
	let alice = login_with(&flow, "alice", "pw").await;
	let bob = login_with(&flow, "bob", "pw").await;
	let before = flow.state();

	// `failed-access`: an unused session id answers `expired` for both
	// endpoints, whatever the followee is, and the world is untouched.
	// Proof: `t-access-inert`, `wf-follow-expired-inert`,
	// `wf-unfollow-expired-inert`.
	let (status, json) = flow.follow(9999, "bob").await;
	assert_eq!((status, json), expired(), "unused follow");
	let (status, json) = flow.unfollow(9999, "bob").await;
	assert_eq!((status, json), expired(), "unused unfollow");
	assert_eq!(flow.state(), before);

	// A revoked session is invalid too: `logout` flips the row's flag, and
	// the id answers `expired` for the rest of the flow. Proof: `t-logout`,
	// `wf-logout-invalidates` (section 11), `t-access-inert`.
	let (status, json) = flow.logout(alice).await;
	assert_eq!((status, json), ok(), "logout");
	let revoked = flow.state();
	let (status, json) = flow.follow(alice, "bob").await;
	assert_eq!((status, json), expired(), "revoked follow");
	let (status, json) = flow.unfollow(alice, "bob").await;
	assert_eq!((status, json), expired(), "revoked unfollow");
	let (status, json) = flow.logout(alice).await;
	assert_eq!((status, json), expired(), "logout twice");
	assert_eq!(flow.state(), revoked);

	// The revoked session's row is kept — `logout` flips the flag, the id
	// stays used (`only-used-sids`). Proof: `t-logout`, `wf-revoke-fresh`
	// (section 11).
	assert_eq!(
		revoked.sessions.get(&alice),
		Some(&("alice".to_string(), true))
	);
	assert!(revoked.follows.is_empty());

	// A valid session still works after all that: `bob` follows `carol`.
	// Proof: `t-follow`.
	let _carol = login_with(&flow, "carol", "pw0").await;
	let (status, json) = flow.follow(bob, "carol").await;
	assert_eq!((status, json), ok(), "valid follow");
	let (status, json) = flow.unfollow(bob, "carol").await;
	assert_eq!((status, json), ok(), "valid unfollow");
	flow.shutdown().await;
}

#[rocket::async_test]
async fn follow_unlocks_and_unfollow_relocks_a_followers_only_post() {
	let flow = Flow::new("follow-read").await;
	let alice = login_with(&flow, "alice", "pw").await;
	let bob = login_with(&flow, "bob", "pw").await;
	let carol = login_with(&flow, "carol", "pw0").await;

	// `carol` is the seeded followers-only fixture, so her post is private:
	// `successful-post` gives it the account's default visibility. Proof:
	// `t-publish-post` (the default-visibility clause).
	let (_status, json) = flow.post_tweet(carol, "secret").await;
	let private = issued_pid(&json);
	assert_eq!(flow.state().posts[&private].visibility, 1);

	// `cant-read-post-private`: the followers-only post is unreadable for
	// everyone who does not follow the author — anonymously, for `bob`, and
	// for `carol` herself (the spec has no author exemption). Proof:
	// `t-read-post-failed` (the `followers-only` premise),
	// `t-read-post-anonymous-denied`.
	let (status, json) = flow.get_tweet(None, private).await;
	assert_eq!((status, json), denied(), "anonymous read");
	let (status, json) = flow.get_tweet(Some(bob), private).await;
	assert_eq!((status, json), denied(), "bob reads");
	let (status, json) = flow.get_tweet(Some(carol), private).await;
	assert_eq!((status, json), denied(), "author reads");

	// `follow-user`: the edge unlocks the post — `can-read-post` holds once
	// the reader follows the author (`post-is-private`,
	// `Twitter.agda:177-180`). Proof: `t-follow`, then `t-read-post` under
	// `post-is-private`.
	let (status, json) = flow.follow(alice, "carol").await;
	assert_eq!((status, json), ok(), "follow");
	let (status, json) = flow.get_tweet(Some(alice), private).await;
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
		"read after follow"
	);

	// `unfollow-user`: the edge relocks it — `can-read-post` fails again
	// once the reader unfollows the author (`remove-follower`). Proof:
	// `t-unfollow`, then `t-read-post-failed` under the `followers-only`
	// premise.
	let (status, json) = flow.unfollow(alice, "carol").await;
	assert_eq!((status, json), ok(), "unfollow");
	let (status, json) = flow.get_tweet(Some(alice), private).await;
	assert_eq!((status, json), denied(), "read after unfollow");

	// The read is inert whatever it answers: the posts, sessions and edges
	// are the ones they were. Proof: `t-read-post` (the store is unchanged
	// in every branch), `wf-read-auth-inert` (section 12).
	let state = flow.state();
	assert!(state.follows.is_empty());
	assert_eq!(state.posts[&private].status, 0);
	flow.shutdown().await;
}

#[rocket::async_test]
async fn malformed_bodies_are_rejected() {
	let flow = Flow::new("follow-bad-body").await;
	// Transport contracts, not spec `∀`s: `to-request` only emits a
	// well-formed body — a canonical decimal token and a CR/LF-free
	// username for the two follow endpoints — and `Interface.agda` defines
	// no parsing of a malformed request. Proof: section 9's `parseNum1`,
	// `parseTokText` and the field-count lemmas (`rt-tok-text`, the
	// endpoint parsers of 9.3).
	for route in ["follow-user", "unfollow-user"] {
		// An empty body has no token line at all.
		let (status, json) = flow.call(route, "").await;
		assert_eq!(status, Status::BadRequest, "{route}: empty body");
		assert_eq!(
			json.expect("an error body")["error"],
			serde_json::json!("WrongFieldCount"),
			"{route}: empty body"
		);
		// A non-decimal token.
		let (status, json) = flow.call(route, "x\r\n").await;
		assert_eq!(status, Status::BadRequest, "{route}: bad token");
		assert_eq!(
			json.expect("an error body")["error"],
			serde_json::json!("BadNumber"),
			"{route}: bad token"
		);
		// A token above the i32 bound.
		let (status, json) = flow.call(route, "4294967296\r\ncarol\r\n").await;
		assert_eq!(status, Status::BadRequest, "{route}: token out of range");
		assert_eq!(
			json.expect("an error body")["error"],
			serde_json::json!("BadNumber"),
			"{route}: token out of range"
		);
	}
	// `logout` carries exactly one numeric line.
	let (status, json) = flow.call("logout", "").await;
	assert_eq!(status, Status::BadRequest, "logout: empty body");
	assert_eq!(
		json.expect("an error body")["error"],
		serde_json::json!("WrongFieldCount"),
		"logout: empty body"
	);
	let (status, json) = flow.call("logout", "1\r\n2\r\n").await;
	assert_eq!(status, Status::BadRequest, "logout: two lines");
	assert_eq!(
		json.expect("an error body")["error"],
		serde_json::json!("WrongFieldCount"),
		"logout: two lines"
	);
	let (status, json) = flow.call("logout", "x\r\n").await;
	assert_eq!(status, Status::BadRequest, "logout: bad token");
	assert_eq!(
		json.expect("an error body")["error"],
		serde_json::json!("BadNumber"),
		"logout: bad token"
	);
	// `post-tweet` carries a token line and the text as the remainder.
	let (status, json) = flow.call("post-tweet", "").await;
	assert_eq!(status, Status::BadRequest, "post-tweet: empty body");
	assert_eq!(
		json.expect("an error body")["error"],
		serde_json::json!("WrongFieldCount"),
		"post-tweet: empty body"
	);
	let (status, json) = flow.call("post-tweet", "x\r\n").await;
	assert_eq!(status, Status::BadRequest, "post-tweet: bad token");
	assert_eq!(
		json.expect("an error body")["error"],
		serde_json::json!("BadNumber"),
		"post-tweet: bad token"
	);
	// `get-tweet` carries one or two numeric lines.
	let (status, json) = flow.call("get-tweet", "").await;
	assert_eq!(status, Status::BadRequest, "get-tweet: empty body");
	assert_eq!(
		json.expect("an error body")["error"],
		serde_json::json!("WrongFieldCount"),
		"get-tweet: empty body"
	);
	let (status, json) = flow.call("get-tweet", "1\r\n2\r\n3\r\n").await;
	assert_eq!(status, Status::BadRequest, "get-tweet: three lines");
	assert_eq!(
		json.expect("an error body")["error"],
		serde_json::json!("WrongFieldCount"),
		"get-tweet: three lines"
	);
	let (status, json) = flow.call("get-tweet", "x\r\n").await;
	assert_eq!(status, Status::BadRequest, "get-tweet: bad token");
	assert_eq!(
		json.expect("an error body")["error"],
		serde_json::json!("BadNumber"),
		"get-tweet: bad token"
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
async fn the_mirrored_routes_are_the_production_routes() {
	// The mirror exists only because the wired server answers parsed
	// commands, not outcomes (`src/server.rs:28-30`). This test pins the
	// mirror against the production `server::rocket()`: the two follow
	// endpoints are production routes answering the `Command` `from-input`
	// assigns, and a malformed body is rejected identically by both — the
	// same `parse_action` decision, the same `ApiError`. When the execution
	// task lands and the mirror's handlers are replaced by the production
	// ones, this test keeps passing.
	let flow = Flow::new("follow-parity").await;
	let prod = Client::tracked(server::rocket())
		.await
		.expect("the local client cannot launch the production server");

	let mut model = FollowModel::new();
	let actions = [
		Action::Signup("alice".to_string(), "pw".to_string()),
		Action::Login("alice".to_string(), "pw".to_string()),
		Action::PostTweet(LoginToken(1), "hello".to_string()),
		Action::Follow(LoginToken(1), "carol".to_string()),
		Action::Unfollow(LoginToken(1), "carol".to_string()),
		Action::Logout(LoginToken(1)),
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
			Action::Logout(LoginToken(sid)) => model.logout(*sid),
			Action::PostTweet(LoginToken(sid), txt) => model.publish(*sid, txt),
			Action::Follow(LoginToken(sid), u) => model.follow(*sid, u),
			Action::Unfollow(LoginToken(sid), u) => model.unfollow(*sid, u),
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
		("follow-user", ""),
		("unfollow-user", "x\r\n"),
		("logout", "1\r\n2\r\n"),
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
