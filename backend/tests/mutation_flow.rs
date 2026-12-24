//! Network integration tests for the mutation endpoints: `delete-tweet`,
//! `like-tweet` and `unlike-tweet` over the wire, against a persistent
//! database file.
//!
//! Every request goes out on the local Rocket client as the spec's
//! `to-request` (`Interface.agda:52`) body — the endpoint's lines joined by
//! `unlines-crlf` — and comes back as the JSON of the [`Outcome`] the
//! `Step` constructor `spec/Twitter.agda` prescribes. The flow runs over a
//! database *file* that is opened, migrated and served by one server
//! instance, closed, and reopened by another: the tombstones, the like rows
//! and the `AUTOINCREMENT` ids a mutation leaves behind must live in the
//! file, not in the connection.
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
//! `wd-delete-tweet`, `wd-like` and `wd-unlike` decode the two-line bodies
//! of these three endpoints to `delete`, `like` and `unlike`, over the
//! section 9 numeric decoder (`rt-num2`). The step half is section 8.6:
//! `t-delete` (`delete-post`), `t-delete-failed` (`failed-delete-not-author`),
//! `t-delete-failed-missing` (`failed-delete-non-existant-post`), `t-like`
//! (`like-post`), `t-unlike` (`unlike-post`), `t-like-failed` and
//! `t-unlike-failed` (`failed-like-post`, `failed-unlike-post`) and
//! `t-access-inert` (`failed-access`). Section 13 states what the *flow*
//! adds on top of those single-step equations — the sequence statement
//! `wfm-seq` over `WFMut`, the inertness of every denied or expired delete,
//! like and unlike (`wf-delete-expired-inert`, `wf-delete-missing-inert`,
//! `wf-delete-non-author-inert`, `wf-like-expired-inert`,
//! `wf-like-denied-inert`, `wf-unlike-expired-inert`,
//! `wf-unlike-denied-inert`), and the post-state of the three successful
//! mutations over the sequence (`wf-delete-tombstone`, `wf-like-update`,
//! `wf-unlike-update`) — which is what the per-step "the stored world equals
//! the modelled one" check below verifies. A like row is stored under the
//! schema's primary key `(post_id, username)`, so re-liking is idempotent
//! and unliking an absent liker stores nothing: that deduplication is
//! section 5 (`prop_duplicate_inserts_are_deduplicated`,
//! `likes_primary_key_is_unique`). The restart checks are transport
//! contracts of the reentrancy the loop requires (`boot-dbⁿ-idem`,
//! `boot-preserves-data` in section 1), not spec `∀`s.
//!
//! # Missing and never-issued post ids
//!
//! A post id the store does not carry is missing for *every* id at once
//! before the first `post-tweet` (`wf-post-at-no-post`, section 12.6), and the
//! backend can never issue some of them at all: `0` is below the
//! `AUTOINCREMENT` floor, `2147483647` is the top of the `i32` narrowing of the
//! spec's `Nat` (`request.rs:27-29`), and anything above the counter is
//! unreachable (`CreateNew`). All four endpoints deny such an id and write
//! nothing (`wf-delete-no-post-inert`, `wf-like-no-post-inert`,
//! `wf-unlike-no-post-inert` in section 13.4, and section 12.2's
//! `wf-read-anon-inert`/`wf-read-auth-inert` for the reads), so the `likes`
//! table cannot hold a row under an id no post carries. One id above the
//! bound, `2147483648`, never reaches a step: the parse layer rejects it
//! (`decode≤-overflow`, section 9.1).
//!
//! Two pre-conditions of those answers are pinned below rather than assumed:
//! a **revoked** session — `logout` keeps the row and flips its flag —
//! answers `expired` on a missing id, since `failed-access` is the first
//! check (`t-access-inert`), and the `likes` table really does reject an
//! orphan row, because `likes.post_id` is a foreign key the production
//! `connect` enforces (`References-resolve`, section 2).
//!
//! # The pre-state fixture
//!
//! `register` always stores `everyone` (`create-account`), so a
//! followers-only account cannot be produced by the flow itself: `carol` is
//! seeded with a followers-only default before the server serves — the same
//! convention as `make_followers_only` in `src/step.rs:585`, a fixture of
//! the pre-state, not a Step.
//!
//! Post and session ids start at one: `AUTOINCREMENT` counts from one, so
//! the model's `next_pid`/`next_sid` mirror the stored ids one for one.

mod common;

use common::{Fixture, TempDb};
use std::collections::{BTreeMap, BTreeSet};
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
/// posts the auth and setup endpoints, and the three mutation endpoints
/// under test — each of the latter the two numeric lines `show tk` and
/// `show twt`.
fn body_lines(a: &Action) -> (&'static str, Vec<String>) {
	let n = |x: i32| x.to_string();
	match a {
		Action::PostTweet(LoginToken(tk), txt) => ("post-tweet", vec![n(*tk), txt.clone()]),
		Action::PostReply(LoginToken(tk), txt, TweetId(twt)) => {
			("post-reply", vec![n(*tk), txt.clone(), n(*twt)])
		}
		Action::DeleteTweet(LoginToken(tk), TweetId(twt)) => {
			("delete-tweet", vec![n(*tk), n(*twt)])
		}
		Action::Like(LoginToken(tk), TweetId(twt)) => ("like-tweet", vec![n(*tk), n(*twt)]),
		Action::Unlike(LoginToken(tk), TweetId(twt)) => ("unlike-tweet", vec![n(*tk), n(*twt)]),
		Action::Follow(LoginToken(tk), u) => ("follow-user", vec![n(*tk), u.clone()]),
		Action::GetTweet(Some(LoginToken(tk)), TweetId(twt)) => {
			("get-tweet", vec![n(*tk), n(*twt)])
		}
		Action::GetTweet(None, TweetId(twt)) => ("get-tweet", vec![n(*twt)]),
		Action::Signup(u, p) => ("signup", vec![u.clone(), p.clone()]),
		Action::Login(u, p) => ("login", vec![u.clone(), p.clone()]),
		Action::Unfollow(..)
		| Action::GlobalTimeline(..)
		| Action::PrivateTimeline(..)
		| Action::Logout(..) => panic!("the mutation flow posts none of these: {a:?}"),
	}
}

// ---------------------------------------------------------------------------
// The server under test: the mutation flow's routes, executing on a file database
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
api_route!(follow_user, "/api/follow-user");
api_route!(post_tweet, "/api/post-tweet");
api_route!(post_reply, "/api/post-reply");
api_route!(delete_tweet, "/api/delete-tweet");
api_route!(like_tweet, "/api/like-tweet");
api_route!(unlike_tweet, "/api/unlike-tweet");
api_route!(get_tweet, "/api/get-tweet");
api_route!(logout, "/api/logout");

/// The endpoints the flow needs: the two auth endpoints to establish
/// accounts and sessions, `logout` to revoke one, `follow-user` to make a
/// followers-only post readable, the two post endpoints to build a world to
/// mutate, `get-tweet` to read the mutations back, and the three mutation
/// endpoints under test.
fn mutation_app() -> Rocket<Build> {
	rocket::build().mount(
		"/",
		routes![
			signup,
			login,
			logout,
			follow_user,
			post_tweet,
			post_reply,
			delete_tweet,
			like_tweet,
			unlike_tweet,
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
	/// `likes`: post id → the stored likers (only posts with at least one).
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

#[derive(QueryableByName)]
struct SeqRow {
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

/// The model of the spec's `Step` constructors the mutation flow drives: an
/// account is a username, its password and its default visibility, a session
/// an id, its user and its revoked flag, a post the stored fields, and ids
/// are handed out by counters. Written from the `Step` constructors —
/// `new-post`, `can-read-post`, `delete-post`, `like-post`, `unlike-post`,
/// `add-follower` — not from the code.
#[derive(Clone, Debug)]
struct MutModel {
	accounts: BTreeMap<String, (String, i32)>,
	sessions: BTreeMap<i32, (String, bool)>,
	posts: BTreeMap<i32, MPost>,
	follows: BTreeSet<(String, String)>,
	likes: BTreeMap<i32, BTreeSet<String>>,
	next_pid: i32,
	next_sid: i32,
}

impl MutModel {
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

	/// `delete-post` / `failed-delete-not-author` /
	/// `failed-delete-non-existant-post` / `failed-access`: the author flips
	/// `posts.status` to the tombstone. The row, its likes, its replies and
	/// its timeline entry stay — `delete-post` changes the status and nothing
	/// else — so a post the author deleted twice stays deleted, and a failed
	/// delete (a missing post, a post the session's user did not author, an
	/// expired session) changes nothing at all.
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

	/// `like-post` / `failed-like-post` / `failed-access`: a readable post's
	/// like list gains the session's user. The list is a set (`Post.likes` is
	/// deduplicated, and the schema stores it under the primary key
	/// `(post_id, username)`), so liking a post the user already likes stores
	/// nothing new — the same set, idempotently.
	fn like(&mut self, sid: i32, pid: i32) -> Outcome {
		let Some(user) = self.valid(sid) else {
			return Outcome::Expired;
		};
		if !self.can_read(sid, pid) {
			return Outcome::Denied;
		}
		self.likes.entry(pid).or_default().insert(user);
		Outcome::Success
	}

	/// `unlike-post` / `failed-unlike-post` / `failed-access`: a readable
	/// post's like list loses the session's user. Removing a user who never
	/// liked stores nothing (`unlike-post` has no premise that the user is in
	/// `Post.likes`), and a post whose last liker leaves holds no like rows.
	fn unlike(&mut self, sid: i32, pid: i32) -> Outcome {
		let Some(user) = self.valid(sid) else {
			return Outcome::Expired;
		};
		if !self.can_read(sid, pid) {
			return Outcome::Denied;
		}
		if let Some(likers) = self.likes.get_mut(&pid) {
			likers.remove(&user);
			if likers.is_empty() {
				self.likes.remove(&pid);
			}
		}
		Outcome::Success
	}

	/// `read-post-logged-in` / `read-post-anonymously` /
	/// `cant-read-post-*`.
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
		// default, written before serving — the shared `Fixture` builder's
		// `private_user`, the pre-state fixture (the same convention as
		// `make_followers_only` in `src/step.rs`). Idempotent: a restart
		// re-runs it over the same file, and the flow never modifies the
		// account row, so the re-seed is a no-op on the reopened database.
		Fixture::new(&mut conn).private_user("carol", "pw0");
		let reader =
			connect(&db.path).unwrap_or_else(|e| panic!("cannot open {}: {e}", db.path.display()));
		let client = Client::tracked(mutation_app().manage(Arc::new(Mutex::new(conn))))
			.await
			.expect("the local client cannot launch the mutation server");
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

	async fn delete_tweet(&self, sid: i32, pid: i32) -> (Status, Option<Value>) {
		let lines = vec![sid.to_string(), pid.to_string()];
		self.call("delete-tweet", &unlines_crlf(&lines)).await
	}

	async fn like_tweet(&self, sid: i32, pid: i32) -> (Status, Option<Value>) {
		let lines = vec![sid.to_string(), pid.to_string()];
		self.call("like-tweet", &unlines_crlf(&lines)).await
	}

	async fn unlike_tweet(&self, sid: i32, pid: i32) -> (Status, Option<Value>) {
		let lines = vec![sid.to_string(), pid.to_string()];
		self.call("unlike-tweet", &unlines_crlf(&lines)).await
	}

	async fn logout(&self, sid: i32) -> (Status, Option<Value>) {
		let lines = vec![sid.to_string()];
		self.call("logout", &unlines_crlf(&lines)).await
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

	/// The `timelines` entry of a post: its `seq`, if it has one. `post-tweet`
	/// stores `(post_id, seq = post_id)` for every post it creates, and
	/// `delete-post` keeps the entry — a tombstone, not a removal. Proof:
	/// `wf-delete-tombstone` (the `ts-tls` unchanged clause).
	fn timeline_seq(&self, pid: i32) -> Option<i32> {
		let mut reader = self.reader.lock().unwrap_or_else(|e| e.into_inner());
		let conn = &mut *reader;
		sql_query("SELECT seq FROM timelines WHERE post_id = ?")
			.bind::<Integer, _>(pid)
			.load::<SeqRow>(conn)
			.expect("timelines are readable")
			.into_iter()
			.next()
			.map(|row| row.seq)
	}

	/// Try to store a like row directly, the way a pre-state fixture would:
	/// the production `connect` enforces foreign keys on every connection
	/// (`src/db.rs:30`), so a row under a post id the store does not carry is
	/// rejected. Proof: `References-resolve` (ImplProofs.agda section 2).
	fn seed_like(&self, pid: i32, username: &str) -> QueryResult<usize> {
		let mut reader = self.reader.lock().unwrap_or_else(|e| e.into_inner());
		sql_query("INSERT INTO likes (post_id, username) VALUES (?, ?)")
			.bind::<Integer, _>(pid)
			.bind::<Text, _>(username)
			.execute(&mut *reader)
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

/// A session id the flow has issued, or one it has not (an out-of-range
/// index resolves to an unused id, the `failed-access` on `unused`).
fn sid_of(index: i32, sids: &[i32]) -> i32 {
	if index < 0 || index as usize >= sids.len() {
		9999
	} else {
		sids[index as usize]
	}
}

/// The post ids the flow has not issued, and the three a negative index of
/// `Delete`, `Like`, `Unlike` and `Get` resolves to: `9999` is above any
/// counter the flow reaches, `0` is below the `AUTOINCREMENT` floor (ids
/// count from one), and `i32::MAX` is the top of the backend's `i32`
/// narrowing of the spec's `Nat` (`request.rs:27-29`) — wire-legal
/// (`decodeNat-render`) but never issued. Each is missing from the store, so
/// a delete of one is `failed-delete-non-existant-post`, a like or unlike of
/// one `failed-like-post`/`failed-unlike-post` and a read of one
/// `cant-read-post-*`. Proof: `wf-post-at-no-post` (ImplProofs.agda
/// section 12.6), and the flow-level inertness of §13.4.
const UNUSED_PIDS: [i32; 3] = [9999, 0, i32::MAX];

/// The post ids the unit tests below drive: the floor of the id space and the
/// id the counter hands out first, `9999` above any counter the flow reaches,
/// and `i32::MAX`, the top of the narrowing. Proof: `wf-post-at-no-post`.
const NEVER_ISSUED_PIDS: [i32; 4] = [0, 1, 999, i32::MAX];

/// A post id the flow has issued, or one it has not: a negative index picks
/// one of [`UNUSED_PIDS`] (`-1` → `9999`, `-2` → `0`, `-3` → `i32::MAX`), an
/// index past the ids issued so far picks the first of them.
fn pid_of(index: i32, pids: &[i32]) -> i32 {
	if index < 0 {
		UNUSED_PIDS[(-index - 1) as usize % UNUSED_PIDS.len()]
	} else if index as usize >= pids.len() {
		UNUSED_PIDS[0]
	} else {
		pids[index as usize]
	}
}

/// One step of the flow, with its session and post ids as indices into the
/// ids issued so far. A negative session index means "not issued"; for `Post`
/// a negative parent index means the parent is absent (a top-level post), and
/// for the four post commands a negative post index means a post id the flow
/// never issued — one of [`UNUSED_PIDS`].
#[derive(Clone, Debug)]
enum Cmd {
	Signup(usize, usize),
	Login(usize, usize),
	Follow(i32, usize),
	Post(i32, usize, i32),
	Delete(i32, i32),
	Like(i32, i32),
	Unlike(i32, i32),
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
			Cmd::Delete(sid, pid) => {
				Action::DeleteTweet(LoginToken(sid_of(*sid, sids)), TweetId(pid_of(*pid, pids)))
			}
			Cmd::Like(sid, pid) => {
				Action::Like(LoginToken(sid_of(*sid, sids)), TweetId(pid_of(*pid, pids)))
			}
			Cmd::Unlike(sid, pid) => {
				Action::Unlike(LoginToken(sid_of(*sid, sids)), TweetId(pid_of(*pid, pids)))
			}
			Cmd::Get(sid, pid) => {
				let tk = (*sid >= 0).then(|| LoginToken(sid_of(*sid, sids)));
				Action::GetTweet(tk, TweetId(pid_of(*pid, pids)))
			}
		}
	}

	/// The same step through the model of the spec.
	fn apply(&self, model: &mut MutModel, sids: &[i32], pids: &[i32]) -> Outcome {
		match self {
			Cmd::Signup(u, p) => model.signup(USERS[*u], PASSWORDS[*p]),
			Cmd::Login(u, p) => model.login(USERS[*u], PASSWORDS[*p]),
			Cmd::Follow(sid, u) => model.follow(sid_of(*sid, sids), USERS[*u]),
			Cmd::Post(sid, txt, parent) => {
				let parent = (*parent >= 0).then(|| pid_of(*parent, pids));
				model.publish(sid_of(*sid, sids), TEXTS[*txt], parent)
			}
			Cmd::Delete(sid, pid) => model.delete(sid_of(*sid, sids), pid_of(*pid, pids)),
			Cmd::Like(sid, pid) => model.like(sid_of(*sid, sids), pid_of(*pid, pids)),
			Cmd::Unlike(sid, pid) => model.unlike(sid_of(*sid, sids), pid_of(*pid, pids)),
			Cmd::Get(sid, pid) => {
				let sid = (*sid >= 0).then(|| sid_of(*sid, sids));
				model.read(sid, pid_of(*pid, pids))
			}
		}
	}
}

impl Arbitrary for Cmd {
	fn arbitrary(g: &mut Gen) -> Self {
		// A session or parent index is either in `0..6` — naming an id the
		// flow may have issued — or `-1`, which means "not issued" (an
		// invalid session, or no parent at all).
		let idx = |g: &mut Gen| {
			if bool::arbitrary(g) {
				(i64::arbitrary(g).rem_euclid(6)) as i32 - 1
			} else {
				(usize::arbitrary(g) % 6) as i32
			}
		};
		// A post index of a mutation or a read is either issued or negative,
		// and every negative one names a different post id the flow never
		// issued (`-1 .. -3` into `UNUSED_PIDS`), so the property drives the
		// `AUTOINCREMENT` floor and the `i32` bound as well as `9999`.
		let pid = |g: &mut Gen| {
			if bool::arbitrary(g) {
				(i64::arbitrary(g).rem_euclid(3)) as i32 - 3
			} else {
				(usize::arbitrary(g) % 6) as i32
			}
		};
		match usize::arbitrary(g) % 8 {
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
			4 => Cmd::Delete(idx(g), pid(g)),
			5 => Cmd::Like(idx(g), pid(g)),
			6 => Cmd::Unlike(idx(g), pid(g)),
			_ => Cmd::Get(idx(g), pid(g)),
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
	let mut flow = Flow::new("mutation-flow").await;
	let mut model = MutModel::new();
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
		// clause hold — a denied or expired delete, like or unlike leaves the
		// tombstones, the like rows and the counters exactly as they were
		// (`wf-delete-*-inert`, `wf-like-*-inert`, `wf-unlike-*-inert`,
		// section 13.2) — and what makes a successful delete a status flip
		// only (`wf-delete-tombstone`), a like add the session's user to the
		// post's like list and nothing else (`wf-like-update`), and an unlike
		// remove it (`wf-unlike-update`).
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
// Properties (proofs in ImplProofs.agda sections 8, 10 and 13)
// ---------------------------------------------------------------------------

quickcheck! {
	/// The mutation flow over the wire: a random sequence of signup, login,
	/// follow, post-tweet, post-reply, delete-tweet, like-tweet, unlike-tweet
	/// and get-tweet (anonymous and authenticated), dispatched over the local
	/// client to a server that executes on a database file. Every answer is the
	/// `Step` constructor the model prescribes, on the wire `to-output ∘
	/// to-response` maps it to; every issued post and session id was unused
	/// before the step; the stored accounts, sessions, posts, follows and likes
	/// equal the modelled ones after every step — so a denied or expired
	/// `delete-tweet`, `like-tweet` or `unlike-tweet` leaves the world
	/// unchanged, a successful delete flips the post's status and nothing else,
	/// a like adds the session's user to the post's like list, an unlike takes
	/// it out, and every `get-tweet` reads.
	/// Proofs: `wd-delete-tweet`, `wd-like`, `wd-unlike` (section 10) for the
	/// wire half, `t-delete`, `t-delete-failed`, `t-delete-failed-missing`,
	/// `t-like`, `t-unlike`, `t-like-failed`, `t-unlike-failed` and
	/// `t-access-inert` (section 8) and section 12 for the setup endpoints,
	/// and section 13: `wf-delete-expired-inert`, `wf-delete-missing-inert`,
	/// `wf-delete-non-author-inert`, `wf-like-expired-inert`,
	/// `wf-like-denied-inert`, `wf-unlike-expired-inert`,
	/// `wf-unlike-denied-inert`, `wf-delete-tombstone`, `wf-like-update`,
	/// `wf-unlike-update`, the sequence statement `wfm-seq` over `WFMut`;
	/// the like set's deduplication is section 5
	/// (`prop_duplicate_inserts_are_deduplicated`).
	fn prop_mutation_flow(sc: Scenario) -> bool {
		run_sync(run(&sc, false)).unwrap_or_else(|e| panic!("{e}"));
		true
	}

	/// The same flow with the database closed and reopened halfway: the new
	/// server instance reads the accounts, sessions, posts, follows, like rows
	/// and tombstones the flow already left behind — including the post ids the
	/// `AUTOINCREMENT` counter has spent — and the rest of the sequence behaves
	/// exactly as if the restart had not happened. The reentrancy is the loop's
	/// contract (`boot-dbⁿ-idem`, `boot-preserves-data`, section 1); the steps
	/// after the restart are proved by the same lemmas as above.
	fn prop_mutation_flow_restarts(sc: Scenario) -> bool {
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
async fn delete_tweet_tombstones_the_author_post() {
	let flow = Flow::new("delete").await;
	let alice = login_with(&flow, "alice", "pw").await;
	let bob = login_with(&flow, "bob", "pw").await;
	let (_status, json) = flow.post_tweet(alice, "hello").await;
	let pid = issued_pid(&json);
	// A like on the post and a follow of the author, so the tombstone has
	// something to keep in each table. Proof: `t-like`, `t-follow`.
	let (status, json) = flow.like_tweet(alice, pid).await;
	assert_eq!((status, json), ok(), "like");
	let (status, json) = flow.follow(bob, "alice").await;
	assert_eq!((status, json), ok(), "follow");

	// `delete-post`: the author flips the status to `deleted`, the row and its
	// like stay (a tombstone, not a removal), and the answer is the bodyless
	// `ok` of `to-output success`. Proof: `t-delete`, `wf-delete-tombstone`,
	// `wd-delete-tweet`.
	let (status, json) = flow.delete_tweet(alice, pid).await;
	assert_eq!((status, json), ok(), "delete");
	let state = flow.state();
	assert_eq!(state.posts[&pid].status, 1);
	assert_eq!(state.posts[&pid].text, "hello");
	assert_eq!(state.likes[&pid], BTreeSet::from(["alice".to_string()]));
	// The delete is a tombstone, not a removal: the post's timeline entry and
	// the follow edge stay — `delete-post` changes the status and nothing else.
	// Proof: `t-delete`, `wf-delete-tombstone` (the `ts-tls` and `ts-fols`
	// unchanged clauses).
	assert_eq!(flow.timeline_seq(pid), Some(pid));
	assert!(
		state
			.follows
			.contains(&("bob".to_string(), "alice".to_string()))
	);

	// The tombstone reads as `denied`, logged in and anonymous: `can-read-post`
	// requires a live post. Proof: `t-read-post-failed` (the live premise),
	// `t-read-post-anonymous-denied`.
	let (status, json) = flow.get_tweet(Some(alice), pid).await;
	assert_eq!((status, json), denied(), "deleted read");
	let (status, json) = flow.get_tweet(None, pid).await;
	assert_eq!((status, json), denied(), "deleted anonymous read");

	// Deleting twice is still `success` — `delete-post` has no liveness
	// premise — and changes nothing the second time. Proof: `t-delete`
	// applied to the tombstoned store.
	let (status, json) = flow.delete_tweet(alice, pid).await;
	assert_eq!((status, json), ok(), "delete again");
	let twice = flow.state();
	assert_eq!(twice.posts[&pid].status, 1);

	// The tombstone survives closing and reopening the file: the state lives
	// in the file, not in the connection (reentrancy: `boot-dbⁿ-idem`,
	// `boot-preserves-data`, section 1).
	let flow = flow.restart().await;
	assert_eq!(flow.state(), twice);
	assert_eq!(flow.timeline_seq(pid), Some(pid));
	let (status, json) = flow.get_tweet(Some(alice), pid).await;
	assert_eq!((status, json), denied(), "deleted read after restart");
	flow.shutdown().await;
}
#[rocket::async_test]
async fn delete_keeps_the_reply_list() {
	let flow = Flow::new("delete-reply-list").await;
	let alice = login_with(&flow, "alice", "pw").await;
	let bob = login_with(&flow, "bob", "pw").await;
	let (_status, json) = flow.post_tweet(alice, "parent").await;
	let parent = issued_pid(&json);
	let (_status, json) = flow.post_reply(bob, "first", parent).await;
	let r1 = issued_pid(&json);
	let (_status, json) = flow.post_reply(alice, "second", parent).await;
	let r2 = issued_pid(&json);

	// The read of the live parent carries its reply list, newest first: the
	// ids the two `successful-reply`s prepended. Proof: `t-publish-reply`,
	// `wf-reply-updates-parent`, `wf-reply-growth`, `t-read-post`, `t-return`.
	let (status, json) = flow.get_tweet(Some(bob), parent).await;
	assert_eq!(
		(status, json),
		(
			Status::Ok,
			Some(serde_json::json!({
				"username": "alice",
				"text": "parent",
				"likes": 0,
				"replies": [r2, r1],
			})),
		),
		"the reply list of a live parent"
	);

	// `delete-post` keeps the reply list: the tombstone flips its status and
	// nothing else, so the children stay stored and live with the tombstone as
	// their parent. Proof: `t-delete`, `wf-delete-replies-kept`,
	// `wf-delete-tombstone`.
	let (status, json) = flow.delete_tweet(alice, parent).await;
	assert_eq!((status, json), ok(), "delete");
	let after = flow.state();
	assert_eq!(after.posts[&parent].status, 1);
	for rid in [r1, r2] {
		assert_eq!(after.posts[&rid].parent, Some(parent), "child {rid} parent");
		assert_eq!(after.posts[&rid].status, 0, "child {rid} status");
	}

	// No list is carried out: `read-post` needs a live post, so the tombstone
	// answers `denied` logged in and anonymous. Proof: `t-read-post-failed`
	// (the live premise), `t-read-post-anonymous-denied`.
	let (status, json) = flow.get_tweet(Some(alice), parent).await;
	assert_eq!((status, json), denied(), "tombstone read");
	let (status, json) = flow.get_tweet(None, parent).await;
	assert_eq!((status, json), denied(), "tombstone anonymous read");

	// A third reply to the tombstone is `denied` (`failed-reply`), and the
	// stored rows are untouched. Proof: `t-publish-reply-denied`.
	let (status, json) = flow.post_reply(bob, "third", parent).await;
	assert_eq!((status, json), denied(), "reply to a tombstone");
	assert_eq!(flow.state(), after);
	flow.shutdown().await;
}

#[rocket::async_test]
async fn delete_tweet_failures_leave_the_world_unchanged() {
	let flow = Flow::new("delete-failed").await;
	let alice = login_with(&flow, "alice", "pw").await;
	let bob = login_with(&flow, "bob", "pw").await;
	let (_status, json) = flow.post_tweet(alice, "hello").await;
	let pid = issued_pid(&json);
	let before = flow.state();

	// `failed-delete-not-author`: a post the session's user did not author is
	// `denied`, and the row is untouched. Proof: `t-delete-failed`,
	// `wf-delete-non-author-inert`.
	let (status, json) = flow.delete_tweet(bob, pid).await;
	assert_eq!((status, json), denied(), "non-author delete");

	// `failed-delete-non-existant-post`: a missing post is `denied`. Proof:
	// `t-delete-failed-missing`, `wf-delete-missing-inert`.
	let (status, json) = flow.delete_tweet(alice, 999).await;
	assert_eq!((status, json), denied(), "missing delete");

	// `failed-access`: an invalid session answers `expired`, whatever the post
	// is. Proof: `t-access-inert`, `wf-delete-expired-inert`.
	let (status, json) = flow.delete_tweet(alice + 500, pid).await;
	assert_eq!((status, json), expired(), "expired delete");
	let (status, json) = flow.delete_tweet(alice + 500, 999).await;
	assert_eq!(
		(status, json),
		expired(),
		"expired delete of a missing post"
	);

	assert_eq!(flow.state(), before);
	flow.shutdown().await;
}

#[rocket::async_test]
async fn like_tweet_adds_the_liker_once() {
	let flow = Flow::new("like").await;
	let alice = login_with(&flow, "alice", "pw").await;
	let bob = login_with(&flow, "bob", "pw").await;
	let (status, json) = flow.post_tweet(alice, "hello").await;
	let pid = issued_pid(&json);
	assert_eq!(
		(status, json),
		(Status::Ok, Some(serde_json::json!({"tweet_id": "1"})))
	);

	// `like-post`: a readable post's like list gains the session's user, and
	// the read-back carries the like *count*. Proof: `t-like`,
	// `wf-like-update`, `t-read-post`.
	let (status, json) = flow.like_tweet(bob, pid).await;
	assert_eq!((status, json), ok(), "like");
	assert_eq!(
		flow.state().likes[&pid],
		BTreeSet::from(["bob".to_string()])
	);
	let (status, json) = flow.get_tweet(Some(alice), pid).await;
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
		"read after like"
	);

	// Liking twice is idempotent: `Post.likes` is a set and the `likes` table's
	// primary key `(post_id, username)` collapses the repeat, so the count
	// stays at one. Proof: section 5 (`prop_duplicate_inserts_are_deduplicated`,
	// `likes_primary_key_is_unique`); the like row is deduplicated, `no-duplicate-likes`.
	let (status, json) = flow.like_tweet(bob, pid).await;
	assert_eq!((status, json), ok(), "like twice");
	let (_status, json) = flow.get_tweet(Some(alice), pid).await;
	assert_eq!(
		json.expect("the returned post")["likes"],
		serde_json::json!(1),
		"the like count is unchanged"
	);
	assert_eq!(flow.state().posts[&pid].status, 0);

	// A second account's like is a different row: the like list of the post
	// gains `alice` and keeps `bob` (`like-post`'s other-user clause).
	let (status, json) = flow.like_tweet(alice, pid).await;
	assert_eq!((status, json), ok(), "second like");
	assert_eq!(
		flow.state().likes[&pid],
		BTreeSet::from(["alice".to_string(), "bob".to_string()])
	);
	flow.shutdown().await;
}

#[rocket::async_test]
async fn like_tweet_needs_a_readable_post() {
	let flow = Flow::new("like-denied").await;
	let alice = login_with(&flow, "alice", "pw").await;
	let bob = login_with(&flow, "bob", "pw").await;
	let carol = login_with(&flow, "carol", "pw0").await;
	// `carol` is the seeded followers-only fixture, so her post is private.
	let (_status, json) = flow.post_tweet(carol, "secret").await;
	let private = issued_pid(&json);
	let (_status, json) = flow.post_tweet(alice, "public").await;
	let public = issued_pid(&json);
	let before = flow.state();

	// `failed-like-post`: a post the session cannot read is `denied`. Carol's
	// followers-only post is unreadable for bob, and a missing post is
	// unreadable too (`can-read-post` on `nothing`). Proof: `t-like-failed`,
	// `wf-like-denied-inert`.
	let (status, json) = flow.like_tweet(bob, private).await;
	assert_eq!((status, json), denied(), "like a private post");
	let (status, json) = flow.like_tweet(bob, 999).await;
	assert_eq!((status, json), denied(), "like a missing post");

	// `can-read-post` has no author exemption: carol cannot like her own
	// followers-only post unless she follows herself. Proof:
	// `t-like-failed` (the `followers-only` premise), `wf-like-denied-inert`.
	let (status, json) = flow.like_tweet(carol, private).await;
	assert_eq!((status, json), denied(), "author likes own private post");

	// `failed-access`: an invalid session is `expired` before the post is even
	// looked at. Proof: `t-access-inert`, `wf-like-expired-inert`.
	let (status, json) = flow.like_tweet(bob + 500, public).await;
	assert_eq!((status, json), expired(), "like expired");

	assert_eq!(flow.state(), before);

	// Once bob follows carol the post is readable and the like succeeds:
	// `t-follow` then `t-like`. Proof: `wf-like-update`.
	let (status, json) = flow.follow(bob, "carol").await;
	assert_eq!((status, json), ok(), "follow");
	let (status, json) = flow.like_tweet(bob, private).await;
	assert_eq!((status, json), ok(), "like after follow");
	assert_eq!(
		flow.state().likes[&private],
		BTreeSet::from(["bob".to_string()])
	);
	flow.shutdown().await;
}

#[rocket::async_test]
async fn unlike_tweet_takes_the_liker_out() {
	let flow = Flow::new("unlike").await;
	let alice = login_with(&flow, "alice", "pw").await;
	let bob = login_with(&flow, "bob", "pw").await;
	let (_status, json) = flow.post_tweet(alice, "hello").await;
	let pid = issued_pid(&json);
	let (status, json) = flow.like_tweet(bob, pid).await;
	assert_eq!((status, json), ok(), "like");

	// `unlike-post`: the like list loses the session's user, the count drops,
	// and the row goes with it. Proof: `t-unlike`, `wf-unlike-update`.
	let (status, json) = flow.unlike_tweet(bob, pid).await;
	assert_eq!((status, json), ok(), "unlike");
	assert!(flow.state().likes.is_empty());
	let (_status, json) = flow.get_tweet(Some(alice), pid).await;
	assert_eq!(
		json.expect("the returned post")["likes"],
		serde_json::json!(0),
		"the like count dropped"
	);

	// Unliking again stores nothing: `unlike-post` has no premise that the
	// user liked the post, and the `likes` table's primary key makes the
	// removal a no-op. Proof: section 5 (`prop_duplicate_inserts_are_deduplicated`).
	let (status, json) = flow.unlike_tweet(bob, pid).await;
	assert_eq!((status, json), ok(), "unlike twice");
	assert!(flow.state().likes.is_empty());

	// A like by another account is untouched by bob's unlike
	// (`unlike-post`'s other-user clause). Proof: `t-unlike`.
	let (status, json) = flow.like_tweet(alice, pid).await;
	assert_eq!((status, json), ok(), "alice likes");
	let (status, json) = flow.unlike_tweet(bob, pid).await;
	assert_eq!((status, json), ok(), "bob unlikes");
	assert_eq!(
		flow.state().likes[&pid],
		BTreeSet::from(["alice".to_string()])
	);
	flow.shutdown().await;
}

#[rocket::async_test]
async fn unlike_tweet_needs_a_readable_post() {
	let flow = Flow::new("unlike-denied").await;
	let carol = login_with(&flow, "carol", "pw0").await;
	let (_status, json) = flow.post_tweet(carol, "secret").await;
	let private = issued_pid(&json);
	let before = flow.state();

	// `failed-unlike-post`: unreadable and missing posts are `denied`, and the
	// `likes` table keeps whatever it held. Proof: `t-unlike-failed`,
	// `wf-unlike-denied-inert`.
	let (status, json) = flow.unlike_tweet(carol, private).await;
	assert_eq!((status, json), denied(), "unlike a private post");
	let (status, json) = flow.unlike_tweet(carol, 999).await;
	assert_eq!((status, json), denied(), "unlike a missing post");

	// `failed-access`: an invalid session is `expired`. Proof:
	// `t-access-inert`, `wf-unlike-expired-inert`.
	let (status, json) = flow.unlike_tweet(carol + 500, private).await;
	assert_eq!((status, json), expired(), "unlike expired");

	assert_eq!(flow.state(), before);
	flow.shutdown().await;
}

#[rocket::async_test]
async fn likes_and_deletes_interact() {
	let flow = Flow::new("interact").await;
	let alice = login_with(&flow, "alice", "pw").await;
	let bob = login_with(&flow, "bob", "pw").await;
	let (_status, json) = flow.post_tweet(alice, "hello").await;
	let pid = issued_pid(&json);
	let (status, json) = flow.like_tweet(bob, pid).await;
	assert_eq!((status, json), ok(), "like");

	// Liking a deleted post is `failed-like-post`: `can-read-post` needs a
	// live post. Proof: `t-like-failed` (the `deleted` premise),
	// `wf-like-denied-inert`.
	let (status, json) = flow.delete_tweet(alice, pid).await;
	assert_eq!((status, json), ok(), "delete");
	let (status, json) = flow.like_tweet(bob, pid).await;
	assert_eq!((status, json), denied(), "like a deleted post");
	let (status, json) = flow.unlike_tweet(bob, pid).await;
	assert_eq!((status, json), denied(), "unlike a deleted post");

	// The delete kept bob's like row: `delete-post` changes the status and
	// nothing else, so the like list of a tombstone is the one it was. Proof:
	// `t-delete`, `wf-delete-tombstone`.
	assert_eq!(
		flow.state().likes[&pid],
		BTreeSet::from(["bob".to_string()])
	);
	assert_eq!(flow.state().posts[&pid].status, 1);

	// A reply to a deleted post is `denied` too (`can-read-post` on the
	// parent), and the tombstone's replies stay. Proof: `t-publish-reply-denied`.
	let (status, json) = flow.post_reply(bob, "ghost", pid).await;
	assert_eq!((status, json), denied(), "reply to a tombstone");
	let (status, json) = flow.post_tweet(bob, "live").await;
	assert_eq!(
		(status, json),
		(Status::Ok, Some(serde_json::json!({"tweet_id": "2"})))
	);
	let (status, json) = flow.post_reply(bob, "answer", 2).await;
	assert_eq!(
		(status, json),
		(Status::Ok, Some(serde_json::json!({ "tweet_id": "3" }))),
		"reply to a live post"
	);
	flow.shutdown().await;
}

#[rocket::async_test]
async fn malformed_bodies_are_rejected() {
	let flow = Flow::new("mutation-bad-body").await;
	// Transport contracts, not spec `∀`s: `to-request` only emits a
	// well-formed body — two canonical decimals for each of the three
	// mutation endpoints — and `Interface.agda` defines no parsing of a
	// malformed request. Proof: section 9's `parseNum1`/`parseNum2` and the
	// field-count lemmas (`rt-num2`, the endpoint parsers of 9.3).
	for route in ["delete-tweet", "like-tweet", "unlike-tweet"] {
		let (status, json) = flow.call(route, "1\r\n").await;
		assert_eq!(status, Status::BadRequest, "{route}: one line");
		assert_eq!(
			json.expect("an error body")["error"],
			serde_json::json!("WrongFieldCount"),
			"{route}: one line"
		);
		let (status, json) = flow.call(route, "1\r\n2\r\n3\r\n").await;
		assert_eq!(status, Status::BadRequest, "{route}: three lines");
		assert_eq!(
			json.expect("an error body")["error"],
			serde_json::json!("WrongFieldCount"),
			"{route}: three lines"
		);
		let (status, json) = flow.call(route, "x\r\n1\r\n").await;
		assert_eq!(status, Status::BadRequest, "{route}: bad token");
		assert_eq!(
			json.expect("an error body")["error"],
			serde_json::json!("BadNumber"),
			"{route}: bad token"
		);
		let (status, json) = flow.call(route, "1\r\ny\r\n").await;
		assert_eq!(status, Status::BadRequest, "{route}: bad id");
		assert_eq!(
			json.expect("an error body")["error"],
			serde_json::json!("BadNumber"),
			"{route}: bad id"
		);
	}
	// None of the rejections stored anything.
	let state = flow.state();
	assert_eq!(state.accounts.len(), 1);
	assert!(state.accounts.contains_key("carol"));
	assert!(state.posts.is_empty());
	assert!(state.sessions.is_empty());
	assert!(state.likes.is_empty());
	flow.shutdown().await;
}

#[rocket::async_test]
async fn a_post_id_the_store_never_issued_is_denied() {
	let flow = Flow::new("mutation-never-issued").await;
	let alice = login_with(&flow, "alice", "pw").await;

	// The store holds accounts and sessions and no post: `AUTOINCREMENT`
	// counts from one, so `0` is below the floor, `1` is the id the counter
	// hands out first, and `999` and `2147483647` (the top of the backend's
	// `i32` narrowing of the spec's `Nat`) are above it. None of them names a
	// stored post, so all four endpoints deny — `failed-delete-non-existant-post`,
	// `failed-like-post`, `failed-unlike-post`, `cant-read-post-public` — and
	// the world is exactly the one taken before them. Proof:
	// `wf-post-at-no-post`, `wf-delete-no-post-inert`,
	// `wf-like-no-post-inert`, `wf-unlike-no-post-inert` (ImplProofs.agda
	// sections 12.6 and 13.4), and for the reads `t-read-post-failed-missing`
	// with section 12.2's `wf-read-anon-inert`, `wf-read-auth-inert`.
	let before = flow.state();
	assert!(before.posts.is_empty());
	for pid in NEVER_ISSUED_PIDS {
		let (status, json) = flow.delete_tweet(alice, pid).await;
		assert_eq!((status, json), denied(), "delete of never-issued {pid}");
		let (status, json) = flow.like_tweet(alice, pid).await;
		assert_eq!((status, json), denied(), "like of never-issued {pid}");
		let (status, json) = flow.unlike_tweet(alice, pid).await;
		assert_eq!((status, json), denied(), "unlike of never-issued {pid}");
		let (status, json) = flow.get_tweet(Some(alice), pid).await;
		assert_eq!((status, json), denied(), "read of never-issued {pid}");
		let (status, json) = flow.get_tweet(None, pid).await;
		assert_eq!(
			(status, json),
			denied(),
			"anonymous read of never-issued {pid}"
		);
	}

	// An invalid session answers `expired` before the id is looked at, on a
	// missing post as on any other. Proof: `t-access-inert`,
	// `wf-delete-expired-inert`, `wf-like-expired-inert`,
	// `wf-unlike-expired-inert`, `wf-read-auth-inert`.
	let stale = alice + 500;
	for pid in NEVER_ISSUED_PIDS {
		let (status, json) = flow.delete_tweet(stale, pid).await;
		assert_eq!(
			(status, json),
			expired(),
			"expired delete of never-issued {pid}"
		);
		let (status, json) = flow.like_tweet(stale, pid).await;
		assert_eq!(
			(status, json),
			expired(),
			"expired like of never-issued {pid}"
		);
		let (status, json) = flow.unlike_tweet(stale, pid).await;
		assert_eq!(
			(status, json),
			expired(),
			"expired unlike of never-issued {pid}"
		);
		let (status, json) = flow.get_tweet(Some(stale), pid).await;
		assert_eq!(
			(status, json),
			expired(),
			"expired read of never-issued {pid}"
		);
	}

	// No denied step wrote anything: not a post, a like row, a session or an
	// account. In particular the `likes` table cannot hold a row under an id
	// no post carries — the foreign key on `likes.post_id` would reject one,
	// and no failed constructor inserts. Proof: the `wf-*-inert` lemmas above,
	// and the schema's references (§2, `References-resolve`).
	assert_eq!(flow.state(), before);
	assert!(flow.state().likes.is_empty());

	// The first publish takes id `1` — the id denied above — and only that id
	// becomes mutable; the rest stay missing. Proof: `t-publish-post`,
	// `wf-publish-issues-unused`, and §13.4 again for the ids it does not
	// issue.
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
		let (status, json) = flow.delete_tweet(alice, *pid).await;
		assert_eq!((status, json), denied(), "delete of never-issued {pid}");
		let (status, json) = flow.like_tweet(alice, *pid).await;
		assert_eq!((status, json), denied(), "like of never-issued {pid}");
		let (status, json) = flow.unlike_tweet(alice, *pid).await;
		assert_eq!((status, json), denied(), "unlike of never-issued {pid}");
		let (status, json) = flow.get_tweet(Some(alice), *pid).await;
		assert_eq!((status, json), denied(), "read of never-issued {pid}");
	}
	assert_eq!(flow.state().posts.len(), 1);
	flow.shutdown().await;
}

#[rocket::async_test]
async fn the_missing_id_answers_survive_a_restart() {
	let flow = Flow::new("mutation-missing-restart").await;
	let alice = login_with(&flow, "alice", "pw").await;
	let (_status, json) = flow.post_tweet(alice, "hello").await;
	let pid = issued_pid(&json);

	// A missing id denies on all four endpoints, and the answers are the
	// ones the file holds, not the ones the connection cached. Proof: §13.4.
	let before = flow.state();
	let (status, json) = flow.delete_tweet(alice, 999).await;
	assert_eq!((status, json), denied(), "missing delete");
	let (status, json) = flow.like_tweet(alice, 999).await;
	assert_eq!((status, json), denied(), "missing like");
	let (status, json) = flow.unlike_tweet(alice, 999).await;
	assert_eq!((status, json), denied(), "missing unlike");
	let (status, json) = flow.get_tweet(Some(alice), 999).await;
	assert_eq!((status, json), denied(), "missing read");
	let (status, json) = flow.get_tweet(None, 999).await;
	assert_eq!((status, json), denied(), "missing anonymous read");
	assert_eq!(flow.state(), before);

	// The instance is shut down — which closes its connection — and the same
	// file is served again. The negative answers are a fact about the stored
	// world, so the reopened instance gives them again: the missing id still
	// denies for the session that was open before the restart (the sessions
	// table outlived it) and still answers `expired` for one that was not.
	// Proof: the reentrancy contracts of section 1 (`boot-dbⁿ-idem`,
	// `boot-preserves-data`) plus §13.4 for the answers.
	let flow = flow.restart().await;
	assert_eq!(flow.state(), before);
	assert_eq!(flow.state().posts[&pid].status, 0);
	let (status, json) = flow.delete_tweet(alice, 999).await;
	assert_eq!((status, json), denied(), "missing delete after restart");
	let (status, json) = flow.like_tweet(alice, 999).await;
	assert_eq!((status, json), denied(), "missing like after restart");
	let (status, json) = flow.unlike_tweet(alice, 999).await;
	assert_eq!((status, json), denied(), "missing unlike after restart");
	let (status, json) = flow.get_tweet(Some(alice), 999).await;
	assert_eq!((status, json), denied(), "missing read after restart");
	let (status, json) = flow.get_tweet(None, 999).await;
	assert_eq!(
		(status, json),
		denied(),
		"missing anonymous read after restart"
	);
	let (status, json) = flow.delete_tweet(alice + 500, 999).await;
	assert_eq!((status, json), expired(), "expired delete after restart");
	let (status, json) = flow.get_tweet(Some(alice + 500), 999).await;
	assert_eq!((status, json), expired(), "expired read after restart");
	// And the post the flow published before the restart is still mutable.
	// Proof: `t-delete`, `wf-delete-tombstone`.
	let (status, json) = flow.delete_tweet(alice, pid).await;
	assert_eq!((status, json), ok(), "delete after restart");
	assert_eq!(flow.state().posts[&pid].status, 1);
	flow.shutdown().await;
}

#[rocket::async_test]
async fn the_i32_id_bound_is_a_parse_decision() {
	let flow = Flow::new("mutation-id-bound").await;
	let alice = login_with(&flow, "alice", "pw").await;
	let before = flow.state();

	// `2147483647` is `i32::MAX`, the top of the backend's narrowing of the
	// spec's `Nat` (`request.rs:27-29`): a canonical decimal within the bound,
	// so the body parses (`decodeNat-render`, section 9.1) and the *step*
	// answers `denied`, because the id was never issued. Proof: `rt-num2`,
	// `wd-delete-tweet`, `wd-like`, `wd-unlike`, `wd-get-tweet-anon`,
	// `wf-post-at-no-post`.
	let bound = "2147483647".to_string();
	let token = alice.to_string();
	for route in ["delete-tweet", "like-tweet", "unlike-tweet"] {
		let body = unlines_crlf(&[token.clone(), bound.clone()]);
		let (status, json) = flow.call(route, &body).await;
		assert_eq!((status, json), denied(), "{route}: the id bound");
	}
	let body = unlines_crlf(std::slice::from_ref(&bound));
	let (status, json) = flow.call("get-tweet", &body).await;
	assert_eq!((status, json), denied(), "get-tweet: the id bound");
	let body = unlines_crlf(&[token.clone(), bound]);
	let (status, json) = flow.call("get-tweet", &body).await;
	assert_eq!(
		(status, json),
		denied(),
		"get-tweet: the id bound, logged in"
	);

	// `2147483648` is `2^31`, the bound itself: the parse layer rejects it as
	// `BadNumber` before any step runs, so it never reaches the store. That is
	// the documented narrowing, not a spec constructor. Proof:
	// `decode≤-overflow` (section 9.1, `BOUND = 2147483648`), mapped by
	// `server.rs` to 400.
	let over = "2147483648".to_string();
	let mut bodies = vec![("get-tweet", unlines_crlf(std::slice::from_ref(&over)))];
	for route in ["delete-tweet", "like-tweet", "unlike-tweet"] {
		bodies.push((route, unlines_crlf(&[alice.to_string(), over.clone()])));
	}
	for (route, body) in bodies {
		let (status, json) = flow.call(route, &body).await;
		assert_eq!(status, Status::BadRequest, "{route}: over the bound");
		assert_eq!(
			json.expect("an error body")["error"],
			serde_json::json!("BadNumber"),
			"{route}: over the bound"
		);
	}

	// None of it stored anything: the bound is decided on the wire, and a
	// denied step writes nothing. Proof: the `wf-*-inert` lemmas of §13.2.
	assert_eq!(flow.state(), before);
	flow.shutdown().await;
}

#[rocket::async_test]
async fn a_missing_id_answers_expired_behind_a_revoked_session() {
	let flow = Flow::new("mutation-revoked-missing").await;
	let alice = login_with(&flow, "alice", "pw").await;
	let bob = login_with(&flow, "bob", "pw").await;
	let (_status, json) = flow.post_tweet(alice, "hello").await;
	let pid = issued_pid(&json);
	let (status, json) = flow.like_tweet(bob, pid).await;
	assert_eq!((status, json), ok(), "like");

	// The world is not empty: one live post, one like row on it, two
	// sessions. The ids below are the ones the counter did not hand out
	// (`AUTOINCREMENT` counts from one, so `0` is under the floor and `999`
	// and `i32::MAX` are above it). Proof: `wf-post-at-no-post`.
	let missing = [0, 999, i32::MAX];

	// The wire `logout` revokes alice's session: the row is kept and its
	// flag flipped, so the id stays used but is no longer valid. Proof:
	// `t-logout`, `wf-logout-post`, `wf-logout-invalidates`.
	let (status, json) = flow.logout(alice).await;
	assert_eq!((status, json), ok(), "logout");
	let before = flow.state();
	assert_eq!(
		before.sessions.get(&alice),
		Some(&("alice".to_string(), true)),
		"the revoked row is kept"
	);
	assert_eq!(
		before.likes.get(&pid).cloned(),
		Some(BTreeSet::from(["bob".to_string()]))
	);

	// `failed-access` is the first check of every authenticated command, so
	// it answers before the post id is looked at: a revoked session denies
	// a missing id exactly as it denies a stored one, and it is `expired`,
	// not `denied`. Proof: `t-access-inert` with `wf-delete-expired-inert`,
	// `wf-like-expired-inert`, `wf-unlike-expired-inert`,
	// `wf-read-auth-inert` (sections 13.2, 13.4 and 12.2).
	for probe in &missing {
		let (status, json) = flow.delete_tweet(alice, *probe).await;
		assert_eq!((status, json), expired(), "expired delete of {probe}");
		let (status, json) = flow.like_tweet(alice, *probe).await;
		assert_eq!((status, json), expired(), "expired like of {probe}");
		let (status, json) = flow.unlike_tweet(alice, *probe).await;
		assert_eq!((status, json), expired(), "expired unlike of {probe}");
		let (status, json) = flow.get_tweet(Some(alice), *probe).await;
		assert_eq!((status, json), expired(), "expired read of {probe}");
	}

	// The anonymous read carries no session to check, so the missing id is
	// what answers: `denied`, on a post that does not exist and on every one
	// of the ids above. Proof: `t-read-post-failed-missing`,
	// `wf-read-anon-inert`.
	for probe in &missing {
		let (status, json) = flow.get_tweet(None, *probe).await;
		assert_eq!((status, json), denied(), "anonymous read of {probe}");
	}

	// None of it moved the world: the revoked row is still revoked, the live
	// post is still live and still carries bob's like. Proof: `t-access-inert`,
	// `wf-read-anon-inert`, `wf-read-auth-inert`.
	assert_eq!(flow.state(), before);

	// The revocation lives in the file, not in the connection: the reopened
	// instance gives the same answers for the same ids, and the session the
	// revoked one leaves is not reused — a fresh login takes the next id and
	// denies the missing ones like any other session. Proof:
	// `boot-preserves-data` (section 1) with `wf-logout-invalidates`, and
	// `wf-login-next-unused` under the fresh-id invariant.
	let flow = flow.restart().await;
	assert_eq!(flow.state(), before);
	for probe in &missing {
		let (status, json) = flow.delete_tweet(alice, *probe).await;
		assert_eq!((status, json), expired(), "expired delete of {probe}");
		let (status, json) = flow.get_tweet(Some(alice), *probe).await;
		assert_eq!(
			(status, json),
			expired(),
			"expired read of {probe} after restart"
		);
	}
	let (status, json) = flow.login("alice", "pw").await;
	assert_eq!(status, Status::Ok, "fresh login");
	let fresh = issued_sid(&json);
	assert_ne!(fresh, alice, "the revoked id is not reused");
	for probe in &missing {
		let (status, json) = flow.delete_tweet(fresh, *probe).await;
		assert_eq!((status, json), denied(), "delete of {probe}");
		let (status, json) = flow.like_tweet(fresh, *probe).await;
		assert_eq!((status, json), denied(), "like of {probe}");
		let (status, json) = flow.unlike_tweet(fresh, *probe).await;
		assert_eq!((status, json), denied(), "unlike of {probe}");
		let (status, json) = flow.get_tweet(Some(fresh), *probe).await;
		assert_eq!((status, json), denied(), "read of {probe}");
	}
	assert_eq!(flow.state().posts.len(), 1);
	flow.shutdown().await;
}

#[rocket::async_test]
async fn a_like_row_cannot_be_stored_under_a_missing_post() {
	let flow = Flow::new("mutation-orphan").await;
	let alice = login_with(&flow, "alice", "pw").await;
	let before = flow.state();

	// The pre-state fixture that would corrupt the missing-id answers — a
	// like row under a post id the store does not carry — cannot be written.
	// `likes.post_id` is a foreign key to `posts.id` and the production
	// `connect` runs `PRAGMA foreign_keys = ON` on every connection
	// (`src/db.rs:30`), so SQLite rejects the row on the fixture connection
	// too. The `likes` table therefore holds no orphan, and no denied
	// `like`/`unlike` on a missing id can be answered against one. Proof:
	// `References-resolve` (ImplProofs.agda section 2), over the
	// missing-post premise `wf-post-at-no-post` (section 12.6).
	for probe in [0, 1, 999, i32::MAX] {
		let stored = flow.seed_like(probe, "alice");
		assert!(
			stored.is_err(),
			"a like under post {probe} was stored: the orphan fixture is reachable"
		);
	}
	assert_eq!(flow.state(), before);
	assert!(flow.state().likes.is_empty());

	// So the four endpoints deny the missing ids on their own, on an empty
	// `likes` table as on any other. Proof: `failed-delete-non-existant-post`,
	// `failed-like-post`, `failed-unlike-post`, `cant-read-post-public`, with
	// `wf-delete-no-post-inert`, `wf-like-no-post-inert`,
	// `wf-unlike-no-post-inert`, `wf-read-auth-inert`, `wf-read-anon-inert`.
	for probe in [0, 999, i32::MAX] {
		let (status, json) = flow.delete_tweet(alice, probe).await;
		assert_eq!((status, json), denied(), "delete of {probe}");
		let (status, json) = flow.like_tweet(alice, probe).await;
		assert_eq!((status, json), denied(), "like of {probe}");
		let (status, json) = flow.unlike_tweet(alice, probe).await;
		assert_eq!((status, json), denied(), "unlike of {probe}");
		let (status, json) = flow.get_tweet(Some(alice), probe).await;
		assert_eq!((status, json), denied(), "read of {probe}");
		let (status, json) = flow.get_tweet(None, probe).await;
		assert_eq!((status, json), denied(), "anonymous read of {probe}");
	}
	assert_eq!(flow.state(), before);

	// Once a real post exists, its like row is the only one the table can
	// hold: the denied like and unlike of a neighbouring missing id leave it
	// where it is, and no row appears under the missing id. Proof:
	// `t-like`, `wf-like-update` against `wf-like-denied-inert` and
	// `wf-unlike-denied-inert`.
	let (_status, json) = flow.post_tweet(alice, "hello").await;
	let pid = issued_pid(&json);
	let (status, json) = flow.like_tweet(alice, pid).await;
	assert_eq!((status, json), ok(), "like");
	let stored = flow.state();
	assert_eq!(
		stored.likes.get(&pid).cloned(),
		Some(BTreeSet::from(["alice".to_string()]))
	);
	let (status, json) = flow.unlike_tweet(alice, 999).await;
	assert_eq!((status, json), denied(), "unlike of the missing neighbour");
	let (status, json) = flow.like_tweet(alice, 999).await;
	assert_eq!((status, json), denied(), "like of the missing neighbour");
	let after = flow.state();
	assert_eq!(after, stored, "a denied like/unlike moved the world");
	assert!(
		!after.likes.contains_key(&999),
		"an orphan like row appeared"
	);
	flow.shutdown().await;
}

#[rocket::async_test]
async fn the_mirrored_routes_are_the_production_routes() {
	// The mirror exists only because the wired server answers parsed
	// commands, not outcomes (`src/server.rs:28-30`). This test pins the
	// mirror against the production `server::rocket()`: the three mutation
	// endpoints are production routes answering the `Command` `from-input`
	// assigns, and a malformed body is rejected identically by both — the same
	// `parse_action` decision, the same `ApiError`. When the execution task
	// lands and the mirror's handlers are replaced by the production ones,
	// this test keeps passing.
	let flow = Flow::new("mutation-parity").await;
	let prod = Client::tracked(server::rocket())
		.await
		.expect("the local client cannot launch the production server");

	let mut model = MutModel::new();
	let actions = [
		Action::Signup("alice".to_string(), "pw".to_string()),
		Action::Login("alice".to_string(), "pw".to_string()),
		Action::PostTweet(LoginToken(1), "hello".to_string()),
		Action::Follow(LoginToken(1), "carol".to_string()),
		Action::Like(LoginToken(1), TweetId(1)),
		Action::Unlike(LoginToken(1), TweetId(1)),
		Action::DeleteTweet(LoginToken(1), TweetId(1)),
		Action::GetTweet(Some(LoginToken(1)), TweetId(1)),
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
			Action::Follow(LoginToken(sid), u) => model.follow(*sid, u),
			Action::Like(LoginToken(sid), TweetId(pid)) => model.like(*sid, *pid),
			Action::Unlike(LoginToken(sid), TweetId(pid)) => model.unlike(*sid, *pid),
			Action::DeleteTweet(LoginToken(sid), TweetId(pid)) => model.delete(*sid, *pid),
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
		("delete-tweet", "1\r\n"),
		("like-tweet", "x\r\n"),
		("unlike-tweet", "1\r\n2\r\n3\r\n"),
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
