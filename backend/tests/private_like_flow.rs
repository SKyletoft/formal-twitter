//! Network integration tests for likes on private posts over the wire: what
//! a follower, a non-follower, an anonymous client, the author, a revoked
//! session and a tombstoned post each get back from `like-tweet`,
//! `unlike-tweet`, `get-tweet` and the timelines — and how the like count
//! moves as the follow edges move — against a persistent database file.
//!
//! Every request goes out on the local Rocket client as the spec's
//! `to-request` (`Interface.agda:52`) body — the endpoint's lines joined by
//! `unlines-crlf` — and comes back as the JSON of the [`Outcome`] the
//! `Step` constructor `spec/Twitter.agda` prescribes. The flow runs over a
//! database *file* that is opened, migrated and served by one server
//! instance, closed, and reopened by another: the like rows, the follow
//! edges the likes hang on, the sessions, the tombstones and the
//! `AUTOINCREMENT` counters a flow leaves behind must live in the file, not
//! in the connection.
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
//! # The likes under test, across the visibility rules
//!
//! `like-post` / `failed-like-post` (`spec/Twitter.agda:587`) and
//! `unlike-post` / `failed-unlike-post` (`:621`) are gated on
//! `ValidSession` + `CanReadPost` — the same `can-read-post` (`:290`) the
//! reads run: a `deleted` post is unreadable whatever its visibility, a live
//! `everyone` post is readable by everyone, and a live `followers-only` post
//! only by a follower of the author, with **no author exemption**. Over the
//! wire that is:
//!
//! * a like of a private post by a non-follower answers `denied`
//!   (`failed-like-post`), stores no like row, and the count never leaks —
//!   the denied reader's `get-tweet` and the anonymous one both answer
//!   `denied` (`cant-read-post-private`);
//! * the count is observable exactly where the read is: a follower's
//!   `get-tweet` carries `length likes` (`return-post`, `:362`), the
//!   `global-timeline` carries only `everyone` posts anonymously and the
//!   readable ones logged in, and the `private-timeline` shows the private
//!   post with its count;
//! * the like row survives a re-lock: like while a follower, then
//!   `unfollow-user`, then `unlike` is `denied` (`failed-unlike-post` — the
//!   world is untouched, no retraction), a re-`follow` shows the count
//!   still `1`, and only then does the `unlike` succeed;
//! * a tombstone denies both endpoints to everyone, prior likers included
//!   (`delete-post` flips the status; `can-read-post` decides `deleted`
//!   first);
//! * a reply to a `followers-only` parent is `followers-only`
//!   (`new-reply-private`, `t-reply-vis`), so the replier's non-followers
//!   are denied the like on the reply; replying to an unreadable private
//!   post answers `failed-reply`;
//! * `failed-access` decides first: after `logout` both like and unlike
//!   answer `expired`, even where the session's user could read the post;
//! * two likers move independently: each `unlike` removes only its own row
//!   (`like-post`/`unlike-post` other-user clauses), and the like list is a
//!   set — a double like stores one row (`no-duplicate-likes`) and an
//!   unlike without a prior like still succeeds.
//!
//! The seeded `carol` — password `pw0`, `followers-only` default, written
//! before serving, the same convention as `make_followers_only` in
//! `src/step.rs:588` — is the fixture that cannot be produced by the flow
//! itself: every `signup` stores the `everyone` default, so a private post
//! from a fresh account needs a follow to be unreadable at all.
//!
//! # Proofs
//!
//! The wire half of the pipeline is `backend/ImplProofs.agda` section 10:
//! `wd-like` and `wd-unlike` decode the two-line bodies to `like` and
//! `unlike`. The single-step equations are section 8.6 (`t-like`,
//! `t-unlike`, `t-like-failed`, `t-unlike-failed`, `t-read-post`,
//! `t-access-inert`). The sequence-level facts are section 20 — this
//! flow's own section: `wfl-seq` over `WFLike` is the sequence statement
//! the properties below run; `wfl-like-answers` / `wfl-unlike-answers`
//! answer the two endpoints step by step; `wfl-like-denied-inert`,
//! `wfl-unlike-denied-inert`, `wfl-like-expired-inert`,
//! `wfl-unlike-expired-inert` are the world-untouched clauses;
//! `wfl-like-update` / `wfl-unlike-update` are the post-state equations;
//! `wfl-can-read?-after-follow-true`, `wfl-can-read?-after-unfollow-false`,
//! `wfl-can-read?-deleted-false` and `wfl-can-read?-private-reply-false`
//! are the decisions driving the denials; and
//! `wfl-like-after-follow-success`, `wfl-like-then-unlike`,
//! `wfl-unlike-after-unfollow-denied`,
//! `wfl-read-after-relock-refollow-returns`, `wfl-like-after-delete-denied`
//! and `wfl-like-after-private-reply-denied` are the composed sequences
//! the fixed tests below run. The like-list deduplication is section 5's
//! (`likes_primary_key_is_unique`), the restart checks are the reentrancy
//! contracts of section 1 (`boot-dbⁿ-idem`, `boot-preserves-data`).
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
/// `Interface.agda:52` joins (the mirror in `tests/server.rs`): the three
/// auth endpoints, the write endpoints that move a post, an edge or a like
/// (`post-tweet`, `post-reply`, `delete-tweet`, `follow-user`,
/// `unfollow-user`, `like-tweet`, `unlike-tweet` — the last two are the
/// two-line bodies `wd-like`/`wd-unlike` decode, section 10) and the three
/// reads the like counts show up in (`get-tweet` in both forms,
/// `global-timeline` in both forms, `private-timeline`).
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
// The server under test: the private-like flow's routes, executing on a file
// ---------------------------------------------------------------------------

/// The status and JSON body `to-output ∘ to-response` of `Interface.agda`
/// prescribes for an [`Outcome`]: `success` is `ok` (200 and no body at
/// all), the failures answer the error bodies of `to-response` under their
/// own status — `signup-failed` a 400, `denied` a 403, `expired` a 401 — and
/// the issued session, the created post, the returned timeline and the
/// returned post answer the JSON objects `to-response` spells out, the ids
/// as quoted strings.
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

/// The endpoints the flow needs: all thirteen, the two like endpoints
/// included — the like count is observable through the reads, so the flow
/// mounts the whole surface.
fn private_like_app() -> Rocket<Build> {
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
// The stored state, and the model of the spec it is compared against
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq, Eq)]
struct Stored {
	/// `accounts`: username → (password, `default-visibility`).
	accounts: BTreeMap<String, (String, i32)>,
	/// `sessions`: id → (username, revoked).
	sessions: BTreeMap<i32, (String, bool)>,
	/// `posts`: id → the stored post.
	posts: BTreeMap<i32, RPost>,
	/// `follows`: the stored (follower, followee) edges.
	follows: BTreeSet<(String, String)>,
	/// `likes`: post id → the stored likers.
	likes: BTreeMap<i32, BTreeSet<String>>,
	/// `timelines`: post id → its `seq` (one entry per stored post).
	timelines: BTreeMap<i32, i32>,
}

/// A stored post: `posts.author`, `posts.text`, `posts.visibility` (0
/// `everyone`, 1 `followers-only`), `posts.status` (0 `live`, 1 `deleted`)
/// and `posts.parent`.
#[derive(Clone, Debug, PartialEq, Eq)]
struct RPost {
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
					RPost {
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

/// The model of the spec's `Step` constructors the private-like flow drives:
/// an account is a username, its password and its default visibility, a
/// session an id, its user and its revoked flag, a post the stored fields,
/// an edge the (follower, followee) pair, a like row the (post, liker) pair,
/// and ids are handed out by counters. Written from the `Step`
/// constructors — `new-post`, `new-reply`, `delete-post`, `follow-user`,
/// `unfollow-user`, `like-post`, `unlike-post`, `read-post-logged-in`,
/// `read-post-anonymously`, `cant-read-post-*`, `failed-like-post`,
/// `failed-unlike-post`, `get-personal-timeline`, `get-global-timeline`,
/// `failed-access` — not from the code.
#[derive(Clone, Debug)]
struct PlModel {
	accounts: BTreeMap<String, (String, i32)>,
	sessions: BTreeMap<i32, (String, bool)>,
	posts: BTreeMap<i32, RPost>,
	follows: BTreeSet<(String, String)>,
	likes: BTreeMap<i32, BTreeSet<String>>,
	timelines: BTreeMap<i32, i32>,
	next_pid: i32,
	next_sid: i32,
}

impl PlModel {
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

	/// `can-read-post`: a live post, `everyone` visible or `followers-only`
	/// with the session's user following the post's author. The spec has no
	/// author exemption — the author of a private post is denied it too
	/// unless they follow themselves. Proof: `t-can-read-post?`.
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

	/// `is-public`: the anonymous timeline's filter — a live `everyone`
	/// post. Proof: `t-timelines-global-anon`.
	fn is_public(&self, pid: i32) -> bool {
		self.posts
			.get(&pid)
			.is_some_and(|p| p.visibility == 0 && p.status == 0)
	}

	/// `follows-post-author`: the post exists and the user follows its
	/// author — the second filter of the personal timeline, on top of
	/// `can-read-post`. Proof: `t-timelines`.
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
	/// parent forces `followers-only` — `t-reply-vis`), a parent the
	/// publisher cannot read is `Denied` (`failed-reply`), and the post is
	/// stored live under a fresh id with its timeline entry (`seq = pid`).
	/// Proof: `t-publish-post`, `t-publish-reply`.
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
			RPost {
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
	/// `posts.status` to the tombstone. The row, its like rows and its
	/// timeline entry stay — `delete-post` changes the status and nothing
	/// else — so a deleted post drops out of the read predicates only.
	/// Proof: `t-delete`.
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
	/// set is set-like (`add-follower` is idempotent). Proof: `t-follow`,
	/// `wf-follow-success`.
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
	/// was. Proof: `t-unfollow`, `wf-unfollow-success`.
	fn unfollow(&mut self, sid: i32, followee: &str) -> Outcome {
		let Some(user) = self.valid(sid) else {
			return Outcome::Expired;
		};
		self.follows.remove(&(user, followee.to_string()));
		Outcome::Success
	}

	/// `like-post` / `failed-like-post` / `failed-access`: a readable post's
	/// like list gains the session's user. The list is a set (`Post.likes`
	/// is deduplicated — `no-duplicate-likes` — and the schema stores it
	/// under the primary key `(post_id, username)`), so liking a post the
	/// user already likes stores nothing new. Proof: `t-like`.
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
	/// liked stores nothing (`unlike-post` has no premise that the user is
	/// in `Post.likes`), and a post whose last liker leaves holds no like
	/// rows. Proof: `t-unlike`.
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
	/// `cant-read-post-*`: the logged-in read answers whenever
	/// `can-read-post` holds, the anonymous one for public live posts only
	/// (the spec defines no constructor for an anonymous read of anything
	/// else; `Denied` is the only sane `to-output` mapping — documented
	/// deviation). Proof: `t-can-read-post?`'s three branches.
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
	/// (`replies-of` orders by id descending). Proof: `t-read-post`.
	fn returned(&self, pid: i32, post: &RPost) -> Outcome {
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

	/// `get-global-timeline` / `failed-access`: the filters run first and
	/// `take n` last — the logged-in form keeps the posts `can-read-post`
	/// admits, the anonymous one only the public live posts. `newest-first`
	/// is the timeline's `seq` order; `publish` stores `seq = pid` and ids
	/// are monotonic, so it is the id order, descending. Proof:
	/// `t-timelines-global-in`, `t-timelines-global-anon`.
	fn global_timeline(&self, sid: Option<i32>, n: usize) -> Outcome {
		let newest_first: Vec<i32> = self.timelines.keys().copied().rev().collect();
		match sid {
			Some(sid) => {
				if self.valid(sid).is_none() {
					return Outcome::Expired;
				}
				Outcome::ReturnedTimeline(
					newest_first
						.into_iter()
						.filter(|pid| self.can_read(sid, *pid))
						.take(n)
						.collect(),
				)
			}
			None => Outcome::ReturnedTimeline(
				newest_first
					.into_iter()
					.filter(|pid| self.is_public(*pid))
					.take(n)
					.collect(),
			),
		}
	}

	/// `get-personal-timeline` / `failed-access`: `take n ∘ filterᵇ
	/// (follows-post-author user) ∘ filter (can-read-post sid) ∘
	/// World.newest-first` (`Twitter.agda:559-566`). Proof:
	/// `t-timelines`.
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
		let client = Client::tracked(private_like_app().manage(Arc::new(Mutex::new(conn))))
			.await
			.expect("the local client cannot launch the private-like server");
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

	async fn post_reply(&self, sid: i32, text: &str, parent: i32) -> (Status, Option<Value>) {
		let lines = vec![sid.to_string(), text.to_string(), parent.to_string()];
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

	async fn like_tweet(&self, sid: i32, pid: i32) -> (Status, Option<Value>) {
		let lines = vec![sid.to_string(), pid.to_string()];
		self.call("like-tweet", &unlines_crlf(&lines)).await
	}

	async fn unlike_tweet(&self, sid: i32, pid: i32) -> (Status, Option<Value>) {
		let lines = vec![sid.to_string(), pid.to_string()];
		self.call("unlike-tweet", &unlines_crlf(&lines)).await
	}

	async fn get_tweet(&self, sid: Option<i32>, pid: i32) -> (Status, Option<Value>) {
		let lines = match sid {
			Some(sid) => vec![sid.to_string(), pid.to_string()],
			None => vec![pid.to_string()],
		};
		self.call("get-tweet", &unlines_crlf(&lines)).await
	}

	async fn global_timeline(&self, sid: Option<i32>, n: usize) -> (Status, Option<Value>) {
		let lines = match sid {
			Some(sid) => vec![sid.to_string(), n.to_string()],
			None => vec![n.to_string()],
		};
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
/// resolves to an unused id: a like or an unlike of it is `denied` —
/// `failed-like-post`/`failed-unlike-post` on a missing post, §13.4 — and a
/// read of it is `denied` too).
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
/// ids issued so far; a negative index means "not issued" and resolves to
/// the unused id `9999`. The two reads that have an anonymous form carry
/// one — `get-tweet` and the logged-in `global-timeline` — so the
/// anonymous branch of `t-can-read-post?` and of the anonymous global
/// timeline shows up in the generated flows too, and the like and unlike
/// endpoints run against every reader the generated sessions name.
#[derive(Clone, Debug)]
enum Cmd {
	Signup(usize, usize),
	Login(usize, usize),
	Logout(i32),
	Publish(i32, usize, i32),
	Delete(i32, i32),
	Follow(i32, usize),
	Unfollow(i32, usize),
	Like(i32, i32),
	Unlike(i32, i32),
	Read(Option<i32>, i32),
	Global(Option<i32>, usize),
	Personal(i32, usize),
}

impl Cmd {
	fn to_action(&self, sids: &[i32], pids: &[i32]) -> Action {
		match self {
			Cmd::Signup(u, p) => Action::Signup(USERS[*u].to_string(), PASSWORDS[*p].to_string()),
			Cmd::Login(u, p) => Action::Login(USERS[*u].to_string(), PASSWORDS[*p].to_string()),
			Cmd::Logout(sid) => Action::Logout(LoginToken(sid_of(*sid, sids))),
			Cmd::Publish(sid, txt, parent) => {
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
			Cmd::Follow(sid, u) => {
				Action::Follow(LoginToken(sid_of(*sid, sids)), USERS[*u].to_string())
			}
			Cmd::Unfollow(sid, u) => {
				Action::Unfollow(LoginToken(sid_of(*sid, sids)), USERS[*u].to_string())
			}
			Cmd::Like(sid, pid) => {
				Action::Like(LoginToken(sid_of(*sid, sids)), TweetId(pid_of(*pid, pids)))
			}
			Cmd::Unlike(sid, pid) => {
				Action::Unlike(LoginToken(sid_of(*sid, sids)), TweetId(pid_of(*pid, pids)))
			}
			Cmd::Read(sid, pid) => {
				let tk = sid.map(|s| LoginToken(sid_of(s, sids)));
				Action::GetTweet(tk, TweetId(pid_of(*pid, pids)))
			}
			Cmd::Global(sid, n) => {
				let tk = sid.map(|s| LoginToken(sid_of(s, sids)));
				Action::GlobalTimeline(tk, *n)
			}
			Cmd::Personal(sid, n) => Action::PrivateTimeline(LoginToken(sid_of(*sid, sids)), *n),
		}
	}

	/// The same step through the model of the spec.
	fn apply(&self, model: &mut PlModel, sids: &[i32], pids: &[i32]) -> Outcome {
		match self {
			Cmd::Signup(u, p) => model.signup(USERS[*u], PASSWORDS[*p]),
			Cmd::Login(u, p) => model.login(USERS[*u], PASSWORDS[*p]),
			Cmd::Logout(sid) => model.logout(sid_of(*sid, sids)),
			Cmd::Publish(sid, txt, parent) => {
				let parent = (*parent >= 0).then(|| pid_of(*parent, pids));
				model.publish(sid_of(*sid, sids), TEXTS[*txt], parent)
			}
			Cmd::Delete(sid, pid) => model.delete(sid_of(*sid, sids), pid_of(*pid, pids)),
			Cmd::Follow(sid, u) => model.follow(sid_of(*sid, sids), USERS[*u]),
			Cmd::Unfollow(sid, u) => model.unfollow(sid_of(*sid, sids), USERS[*u]),
			Cmd::Like(sid, pid) => model.like(sid_of(*sid, sids), pid_of(*pid, pids)),
			Cmd::Unlike(sid, pid) => model.unlike(sid_of(*sid, sids), pid_of(*pid, pids)),
			Cmd::Read(sid, pid) => {
				let sid = sid.map(|s| sid_of(s, sids));
				model.read(sid, pid_of(*pid, pids))
			}
			Cmd::Global(sid, n) => {
				let sid = sid.map(|s| sid_of(s, sids));
				model.global_timeline(sid, *n)
			}
			Cmd::Personal(sid, n) => model.personal_timeline(sid_of(*sid, sids), *n),
		}
	}
}

impl Arbitrary for Cmd {
	fn arbitrary(g: &mut Gen) -> Self {
		// The reads carry a token four times out of five, so the anonymous
		// branch shows up often enough to be decided both ways.
		let anon = |g: &mut Gen| (usize::arbitrary(g) % 5 == 0).then_some(0);
		let len = |g: &mut Gen| usize::arbitrary(g) % 4;
		match usize::arbitrary(g) % 12 {
			0 => Cmd::Signup(
				usize::arbitrary(g) % USERS.len(),
				usize::arbitrary(g) % PASSWORDS.len(),
			),
			1 => Cmd::Login(
				usize::arbitrary(g) % USERS.len(),
				usize::arbitrary(g) % PASSWORDS.len(),
			),
			2 => Cmd::Logout(gen_idx(g)),
			3 => Cmd::Publish(gen_idx(g), usize::arbitrary(g) % TEXTS.len(), gen_idx(g)),
			4 => Cmd::Delete(gen_idx(g), gen_idx(g)),
			5 => Cmd::Follow(gen_idx(g), usize::arbitrary(g) % USERS.len()),
			6 => Cmd::Unfollow(gen_idx(g), usize::arbitrary(g) % USERS.len()),
			7 => Cmd::Like(gen_idx(g), gen_idx(g)),
			8 => Cmd::Unlike(gen_idx(g), gen_idx(g)),
			9 => Cmd::Read(anon(g), gen_idx(g)),
			10 => Cmd::Global(anon(g), len(g)),
			_ => Cmd::Personal(gen_idx(g), len(g)),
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
		let actions: Vec<Cmd> = (0..usize::arbitrary(g) % 18)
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
	let mut flow = Flow::new("private-like-flow").await;
	let mut model = PlModel::new();
	let mut sids: Vec<i32> = Vec::new();
	let mut pids: Vec<i32> = Vec::new();

	for (i, cmd) in sc.actions.iter().enumerate() {
		if restart && sc.cut == Some(i) {
			flow = flow.restart().await;
			// The reopened file holds exactly what the flow stored: the
			// like rows, the private posts, the tombstones, the edges the
			// likes hang on and the sessions — nothing of it lived in the
			// connection that just closed.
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
		// `wf-login-issues-unused` (section 11) under the `wf-fresh`
		// invariant.
		if let Outcome::IssuedSession(sid) = expected
			&& before.sessions.contains_key(&sid)
		{
			return Err(format!(
				"{ctx}: the session id {sid} was used before the step"
			));
		}
		// `successful-post`/`successful-reply`'s premise `post-at before pid
		// ≡ unused`: the id it issues was not in the store before the step.
		// Proof: `wf-publish-issues-unused` (section 12) under the
		// `wf-fresh-pid` invariant.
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
		// also what makes every `failed-*` and `denied` constructor's "world
		// unchanged" clause hold — a denied like of a private post stores no
		// like row (`failed-like-post`, `wfl-like-denied-inert`), a denied
		// unlike retracts nothing (`failed-unlike-post`,
		// `wfl-unlike-denied-inert`), an expired like or unlike consumes
		// nothing (`failed-access`, `t-access-inert`), and a read — anonymous
		// (`wfr-read-anon-inert`) or logged in (`wfr-read-auth-inert`, §19.2)
		// — leaves the world untouched whatever it answers, so the like count
		// never moves a step it merely observes.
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
// Properties (proofs in ImplProofs.agda sections 5, 8, 10, 11, 12, 19 and 20)
// ---------------------------------------------------------------------------

quickcheck! {
	/// The private-like flow over the wire: a random sequence of signup,
	/// login, logout, post-tweet, post-reply, delete-tweet, follow-user,
	/// unfollow-user, like-tweet, unlike-tweet, get-tweet (anonymous and
	/// logged in), global-timeline (anonymous and logged in) and
	/// private-timeline, dispatched over the local client to a server that
	/// executes on a database file. Every answer is the `Step` constructor
	/// the model prescribes, on the wire `to-output ∘ to-response` maps it
	/// to; every issued post and session id was unused before the step; the
	/// stored accounts, sessions, posts, follows, likes and timelines equal
	/// the modelled ones after every step — so a denied like of a private
	/// post stores no row, a denied unlike retracts nothing, a like row
	/// survives the re-lock its post falls into, and a deleted post keeps
	/// its tombstone row and its like rows.
	/// Proofs: the `wd-*` lemmas (section 10) for the wire half;
	/// `t-like`, `t-unlike`, `t-like-failed`, `t-unlike-failed`,
	/// `t-can-read-post?`'s branches, `t-publish-post`, `t-publish-reply`,
	/// `t-delete`, `t-follow`, `t-unfollow`, `t-access-inert`,
	/// `t-timelines-*` (section 8) for the steps; section 20 — the
	/// sequence statement `wfl-seq` over `WFLike`, then
	/// `wfl-like-answers`, `wfl-unlike-answers`,
	/// `wfl-like-expired-answers`, `wfl-unlike-expired-answers`,
	/// `wfl-read-denied-answers`, `wfl-read-returned-answers`,
	/// `wfl-global-answers`, `wfl-global-anon-answers`,
	/// `wfl-personal-answers` (the endpoints, answer by answer),
	/// `wfl-like-denied-inert`, `wfl-unlike-denied-inert`,
	/// `wfl-like-expired-inert`, `wfl-unlike-expired-inert` (the
	/// world-untouched clauses), `wfl-like-update`, `wfl-unlike-update`
	/// (the post-state equations); section 11's `wf-login-issues-unused`
	/// and section 12's `wf-publish-issues-unused` for the freshness
	/// premises; section 5's `likes_primary_key_is_unique` for the
	/// like-list deduplication.
	fn prop_private_like_flow(sc: Scenario) -> bool {
		run_sync(run(&sc, false)).unwrap_or_else(|e| panic!("{e}"));
		true
	}

	/// The same flow with the database closed and reopened halfway: the new
	/// server instance reads the like rows, the private posts, the
	/// tombstones, the follow edges and the sessions the flow already left
	/// behind, and the rest of the sequence behaves exactly as if the
	/// restart had not happened — the denied unlike is still denied, decided
	/// by the file, not by the connection. The reentrancy is the loop's
	/// contract (`boot-dbⁿ-idem`, `boot-preserves-data`, section 1); the
	/// steps after the restart are proved by the same lemmas as above.
	fn prop_private_like_flow_restarts(sc: Scenario) -> bool {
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

/// The `returned-timeline` wire: 200 with the id list.
fn timeline(xs: Vec<i32>) -> (Status, Option<Value>) {
	(Status::Ok, Some(serde_json::json!({ "timeline": xs })))
}

/// The `returned-post` wire: 200 with the post's author, text, like count
/// and newest-first reply list.
fn posted(author: &str, text: &str, likes: usize, replies: Vec<i32>) -> (Status, Option<Value>) {
	(
		Status::Ok,
		Some(serde_json::json!({
			"username": author,
			"text": text,
			"likes": likes,
			"replies": replies,
		})),
	)
}

/// Log a user in and return the session id the wire issued.
async fn login_with(flow: &Flow, username: &str, password: &str) -> i32 {
	let (status, json) = flow.login(username, password).await;
	assert_eq!(status, Status::Ok, "login {username}");
	issued_sid(&json)
}

/// Matrix item 1: the like count is observable exactly where the read is.
/// A follower's `get-tweet` of the private post carries the count, the
/// non-follower's and the anonymous one answer `denied` (the count never
/// leaks), the anonymous `global-timeline` carries only the public post,
/// and the `private-timeline` shows the private post with its count.
/// Proof: `wfl-like-after-follow-success` (the count after a follower's
/// like), `wfl-read-denied-answers` / `wfl-read-returned-answers` (the
/// reads), `wfl-global-anon-answers`, `wfl-global-answers`,
/// `wfl-personal-answers` (the timelines), `t-can-read-post?`'s branches.
#[rocket::async_test]
async fn like_count_observability_across_visibility() {
	let flow = Flow::new("private-like-matrix").await;
	flow.signup("alice", "pw").await;
	flow.signup("bob", "pw").await;
	let sid_a = login_with(&flow, "alice", "pw").await;
	let sid_b = login_with(&flow, "bob", "pw").await;
	let sid_c = login_with(&flow, "carol", "pw0").await;

	// `new-post`: alice's public post (her default is `everyone`), carol's
	// private one (the fixture's default is `followers-only`). Proof:
	// `t-publish-post`.
	let (status, json) = flow.post_tweet(sid_a, "public").await;
	assert_eq!(status, Status::Ok, "post public");
	let p_public = issued_pid(&json);
	let (status, json) = flow.post_tweet(sid_c, "secret").await;
	assert_eq!(status, Status::Ok, "post private");
	let p_priv = issued_pid(&json);
	assert_eq!(flow.state().posts[&p_priv].visibility, 1);

	// Before any like: the count is zero where the read is, and the denied
	// readers never see a post at all. Proof: `wfl-read-denied-answers`.
	let (status, json) = flow.get_tweet(Some(sid_b), p_priv).await;
	assert_eq!((status, json), denied(), "non-follower read");
	let (status, json) = flow.get_tweet(None, p_priv).await;
	assert_eq!((status, json), denied(), "anonymous read");

	// bob follows carol and likes: `like-post` adds exactly bob's row.
	// Proof: `t-follow`, `t-like`, `wfl-like-after-follow-success`.
	let (status, json) = flow.follow(sid_b, "carol").await;
	assert_eq!((status, json), ok(), "follow");
	let (status, json) = flow.like_tweet(sid_b, p_priv).await;
	assert_eq!((status, json), ok(), "like");
	assert_eq!(
		flow.state().likes[&p_priv],
		BTreeSet::from(["bob".to_string()]),
		"the like row is stored"
	);

	// The follower's read carries the count; everyone else's is `denied` —
	// the non-follower, the anonymous client and the author herself (no
	// author exemption: `t-can-read-post?` checks the edge set, and carol
	// follows nobody). Proof: `t-read-post`, `wfl-read-returned-answers`,
	// `wfl-read-denied-answers`.
	let (status, json) = flow.get_tweet(Some(sid_b), p_priv).await;
	assert_eq!(
		(status, json),
		posted("carol", "secret", 1, vec![]),
		"the follower sees the count"
	);
	let (status, json) = flow.get_tweet(Some(sid_a), p_priv).await;
	assert_eq!(
		(status, json),
		denied(),
		"the non-follower never sees the post"
	);
	let (status, json) = flow.get_tweet(None, p_priv).await;
	assert_eq!(
		(status, json),
		denied(),
		"the anonymous client never sees it"
	);
	let (status, json) = flow.get_tweet(Some(sid_c), p_priv).await;
	assert_eq!(
		(status, json),
		denied(),
		"the author is denied her own post"
	);

	// The timelines answer the same decision: the anonymous global timeline
	// carries only the public post, bob's logged-in one carries both,
	// alice's only the public one, and bob's private timeline shows the
	// private post (he follows its author, and can read it). Proof:
	// `t-timelines-global-anon`, `t-timelines-global-in`, `t-timelines`.
	let (status, json) = flow.global_timeline(None, 10).await;
	assert_eq!(
		(status, json),
		timeline(vec![p_public]),
		"the anonymous global timeline"
	);
	let (status, json) = flow.global_timeline(Some(sid_b), 10).await;
	assert_eq!(
		(status, json),
		timeline(vec![p_priv, p_public]),
		"bob's global timeline"
	);
	let (status, json) = flow.global_timeline(Some(sid_a), 10).await;
	assert_eq!(
		(status, json),
		timeline(vec![p_public]),
		"alice's global timeline"
	);
	let (status, json) = flow.private_timeline(sid_b, 10).await;
	assert_eq!(
		(status, json),
		timeline(vec![p_priv]),
		"bob's private timeline"
	);
	let (status, json) = flow.private_timeline(sid_a, 10).await;
	assert_eq!((status, json), timeline(vec![]), "alice's private timeline");

	// The reads moved nothing: the world holds the two posts, the three
	// accounts, the one edge and the one like row. Proof:
	// `wfr-read-anon-inert`, `wfr-read-auth-inert` (§19.2), `t-access-inert`.
	let state = flow.state();
	assert_eq!(state.posts.len(), 2);
	assert_eq!(state.likes.len(), 1);
	assert_eq!(
		state.follows,
		BTreeSet::from([("bob".to_string(), "carol".to_string())])
	);
	flow.shutdown().await;
}

/// Matrix item 2: the like row survives the re-lock. Like while a follower,
/// `unfollow-user`, `unlike` is denied (no retraction — `failed-unlike-post`
/// leaves the world untouched), the read stays denied (the count does not
/// leak through the re-lock), a re-`follow` shows the count still `1`, and
/// only then does the `unlike` succeed and drop the count to `0`.
/// Proof: `wfl-like-after-follow-success`,
/// `wfl-unlike-after-unfollow-denied`,
/// `wfl-read-after-relock-refollow-returns`, `wfl-like-then-unlike`,
/// `wfl-unlike-denied-inert`, `wfl-unlike-update`.
#[rocket::async_test]
async fn like_survives_unfollow_until_refollow() {
	let flow = Flow::new("private-like-relock").await;
	flow.signup("bob", "pw").await;
	let sid_c = login_with(&flow, "carol", "pw0").await;
	let sid_b = login_with(&flow, "bob", "pw").await;

	let (status, json) = flow.post_tweet(sid_c, "secret").await;
	assert_eq!(status, Status::Ok, "post");
	let pid = issued_pid(&json);
	let (status, json) = flow.follow(sid_b, "carol").await;
	assert_eq!((status, json), ok(), "follow");
	let (status, json) = flow.like_tweet(sid_b, pid).await;
	assert_eq!((status, json), ok(), "like while a follower");
	let (status, json) = flow.get_tweet(Some(sid_b), pid).await;
	assert_eq!(
		(status, json),
		posted("carol", "secret", 1, vec![]),
		"the count is 1"
	);

	// `remove-follower` re-locks the post: the unlike is `denied` —
	// `failed-unlike-post` — and the like row stays: the denied step leaves
	// the world untouched, so there is no retraction while the post is
	// unreadable. Proof: `t-unlike-failed`, `wfl-unlike-denied-inert`,
	// `wfl-unlike-after-unfollow-denied`.
	let (status, json) = flow.unfollow(sid_b, "carol").await;
	assert_eq!((status, json), ok(), "unfollow");
	let (status, json) = flow.unlike_tweet(sid_b, pid).await;
	assert_eq!((status, json), denied(), "the unlike while re-locked");
	let (status, json) = flow.get_tweet(Some(sid_b), pid).await;
	assert_eq!(
		(status, json),
		denied(),
		"the re-locked read does not leak the count"
	);
	assert_eq!(
		flow.state().likes[&pid],
		BTreeSet::from(["bob".to_string()]),
		"the denied unlike retracted nothing"
	);

	// A re-`follow` unlocks the post again, and the like row survived the
	// re-lock: the count is still `1`. Proof: `t-follow`,
	// `wfl-read-after-relock-refollow-returns`, `wfl-can-read?-after-follow-true`.
	let (status, json) = flow.follow(sid_b, "carol").await;
	assert_eq!((status, json), ok(), "refollow");
	let (status, json) = flow.get_tweet(Some(sid_b), pid).await;
	assert_eq!(
		(status, json),
		posted("carol", "secret", 1, vec![]),
		"the count survived the re-lock"
	);

	// And now the unlike succeeds: `unlike-post` takes exactly bob's row
	// out, and the count is back to `0`. Proof: `t-unlike`,
	// `wfl-like-then-unlike`, `wfl-unlike-update`.
	let (status, json) = flow.unlike_tweet(sid_b, pid).await;
	assert_eq!((status, json), ok(), "the unlike while readable again");
	let (status, json) = flow.get_tweet(Some(sid_b), pid).await;
	assert_eq!(
		(status, json),
		posted("carol", "secret", 0, vec![]),
		"the count is 0"
	);
	assert!(!flow.state().likes.contains_key(&pid), "no like rows left");
	flow.shutdown().await;
}

/// Matrix item 3: the tombstone denies both endpoints to everyone, prior
/// likers included — `delete-post` flips the status, `can-read-post` decides
/// `deleted` first, and the like rows stay (nothing retracts them). Same for
/// a deleted public post.
/// Proof: `wfl-like-after-delete-denied`, `wfl-can-read?-deleted-false`,
/// `t-delete`, `wfl-like-denied-inert`, `wfl-unlike-denied-inert`.
#[rocket::async_test]
async fn deleted_post_denies_like_and_unlike() {
	let flow = Flow::new("private-like-tombstone").await;
	flow.signup("alice", "pw").await;
	flow.signup("bob", "pw").await;
	let sid_a = login_with(&flow, "alice", "pw").await;
	let sid_b = login_with(&flow, "bob", "pw").await;
	let sid_c = login_with(&flow, "carol", "pw0").await;

	// carol's private post, liked by a follower before the delete.
	let (status, json) = flow.post_tweet(sid_c, "secret").await;
	assert_eq!(status, Status::Ok, "post");
	let p_priv = issued_pid(&json);
	let (status, json) = flow.follow(sid_b, "carol").await;
	assert_eq!((status, json), ok(), "follow");
	let (status, json) = flow.like_tweet(sid_b, p_priv).await;
	assert_eq!((status, json), ok(), "like");
	let (status, json) = flow.get_tweet(Some(sid_b), p_priv).await;
	assert_eq!(
		(status, json),
		posted("carol", "secret", 1, vec![]),
		"readable before the delete"
	);

	// `delete-post`: the author flips the status; the row, its timeline
	// entry and its like rows stay. Proof: `t-delete`.
	let (status, json) = flow.delete_tweet(sid_c, p_priv).await;
	assert_eq!((status, json), ok(), "delete");
	let before = flow.state();

	// The tombstone denies like and unlike to the prior liker, to the author
	// (no exemption) and to the non-follower alike: `deleted` decides first
	// in `can-read-post`, so `failed-like-post`/`failed-unlike-post` hold
	// for everyone, and the denied steps store nothing — the like row
	// survives the tombstone untouched. Proof:
	// `wfl-like-after-delete-denied`, `wfl-can-read?-deleted-false`,
	// `wfl-like-denied-inert`, `wfl-unlike-denied-inert`.
	let (status, json) = flow.like_tweet(sid_b, p_priv).await;
	assert_eq!(
		(status, json),
		denied(),
		"the prior liker likes the tombstone"
	);
	let (status, json) = flow.unlike_tweet(sid_b, p_priv).await;
	assert_eq!(
		(status, json),
		denied(),
		"the prior liker unlikes the tombstone"
	);
	let (status, json) = flow.like_tweet(sid_c, p_priv).await;
	assert_eq!((status, json), denied(), "the author likes the tombstone");
	let (status, json) = flow.get_tweet(None, p_priv).await;
	assert_eq!(
		(status, json),
		denied(),
		"the anonymous read of the tombstone"
	);
	assert_eq!(flow.state(), before, "the denied steps stored nothing");
	assert_eq!(
		flow.state().likes[&p_priv],
		BTreeSet::from(["bob".to_string()]),
		"the like row survived the tombstone"
	);

	// A deleted public post: same decision. alice posts publicly, bob likes,
	// alice deletes; the like and the unlike are denied to bob now.
	let (status, json) = flow.post_tweet(sid_a, "public").await;
	assert_eq!(status, Status::Ok, "post public");
	let p_public = issued_pid(&json);
	let (status, json) = flow.like_tweet(sid_b, p_public).await;
	assert_eq!((status, json), ok(), "like the public post");
	let (status, json) = flow.delete_tweet(sid_a, p_public).await;
	assert_eq!((status, json), ok(), "delete the public post");
	let (status, json) = flow.like_tweet(sid_b, p_public).await;
	assert_eq!(
		(status, json),
		denied(),
		"the like of the deleted public post"
	);
	let (status, json) = flow.unlike_tweet(sid_b, p_public).await;
	assert_eq!(
		(status, json),
		denied(),
		"the unlike of the deleted public post"
	);
	flow.shutdown().await;
}

/// Matrix item 4: a reply to a `followers-only` parent is
/// `followers-only` (`t-reply-vis`), so the replier's non-followers are
/// denied the like on the reply while the replier's followers are allowed;
/// and replying to a private post one cannot read answers `failed-reply`.
/// Proof: `wfl-like-after-private-reply-denied`,
/// `wfl-like-after-private-reply-success`,
/// `wfl-can-read?-private-reply-false`, `wfr-reply-followers-only-vis`,
/// `t-publish-reply`, `t-like`.
#[rocket::async_test]
async fn reply_to_private_post_likes() {
	let flow = Flow::new("private-like-reply").await;
	flow.signup("alice", "pw").await;
	flow.signup("bob", "pw").await;
	let sid_a = login_with(&flow, "alice", "pw").await;
	let sid_b = login_with(&flow, "bob", "pw").await;
	let sid_c = login_with(&flow, "carol", "pw0").await;

	// carol's private post.
	let (status, json) = flow.post_tweet(sid_c, "secret").await;
	assert_eq!(status, Status::Ok, "post");
	let p_priv = issued_pid(&json);

	// `failed-reply`: alice — who cannot read the post — is denied the
	// reply. Proof: `t-publish-reply`.
	let (status, json) = flow.post_reply(sid_a, "under it", p_priv).await;
	assert_eq!((status, json), denied(), "reply to an unreadable parent");

	// bob follows carol, so he can read the post and reply under it; the
	// reply inherits `followers-only` whatever bob's default is. Proof:
	// `t-follow`, `t-publish-reply`, `t-reply-vis`.
	let (status, json) = flow.follow(sid_b, "carol").await;
	assert_eq!((status, json), ok(), "follow");
	let (status, json) = flow.post_reply(sid_b, "a secret reply", p_priv).await;
	assert_eq!(status, Status::Ok, "reply");
	let p_reply = issued_pid(&json);
	assert_eq!(flow.state().posts[&p_reply].visibility, 1);

	// The like on the reply follows the same visibility rule as the post
	// itself: the reply's author is the replier (bob), and a `followers-only`
	// reply is readable by the replier's followers only — there is no author
	// exemption, so bob cannot like his own private reply. alice — a
	// non-follower of the replier — is denied; carol — the replier's
	// follower — is allowed, and the count shows on her read. Proof:
	// `wfl-like-after-private-reply-denied`,
	// `wfl-like-after-private-reply-success`, `t-like`, `t-like-failed`.
	let (status, json) = flow.like_tweet(sid_a, p_reply).await;
	assert_eq!(
		(status, json),
		denied(),
		"the non-follower of the replier likes the private reply"
	);
	let (status, json) = flow.follow(sid_c, "bob").await;
	assert_eq!((status, json), ok(), "carol follows the replier");
	let (status, json) = flow.like_tweet(sid_c, p_reply).await;
	assert_eq!(
		(status, json),
		ok(),
		"the replier's follower likes the private reply"
	);
	let (status, json) = flow.get_tweet(Some(sid_c), p_reply).await;
	assert_eq!(
		(status, json),
		posted("bob", "a secret reply", 1, vec![]),
		"the follower reads the reply with its count"
	);
	let (status, json) = flow.get_tweet(Some(sid_a), p_reply).await;
	assert_eq!(
		(status, json),
		denied(),
		"the non-follower never sees the reply"
	);
	assert!(
		!flow
			.state()
			.likes
			.get(&p_reply)
			.is_some_and(|l| l.contains("alice")),
		"alice stored no row"
	);
	flow.shutdown().await;
}

/// Matrix item 5: `failed-access` decides first — after `logout` both like
/// and unlike answer `expired`, even where the session's user could read the
/// post, and the like row survives the revocation. Proof:
/// `t-access-inert`, `wfl-like-expired-inert`, `wfl-unlike-expired-inert`,
/// `wfl-like-expired-answers`, `wfl-unlike-expired-answers`.
#[rocket::async_test]
async fn logout_precedes_like_visibility() {
	let flow = Flow::new("private-like-revoked").await;
	flow.signup("bob", "pw").await;
	let sid_c = login_with(&flow, "carol", "pw0").await;
	let sid_b = login_with(&flow, "bob", "pw").await;
	let (status, json) = flow.post_tweet(sid_c, "secret").await;
	assert_eq!(status, Status::Ok, "post");
	let pid = issued_pid(&json);
	let (status, json) = flow.follow(sid_b, "carol").await;
	assert_eq!((status, json), ok(), "follow");
	let (status, json) = flow.like_tweet(sid_b, pid).await;
	assert_eq!((status, json), ok(), "like");

	// `logout` revokes the session (`t-logout`), and both like and unlike
	// over the revoked id answer `expired` — `failed-access` beats the post
	// check, so the reader is expired, not denied and not success. Proof:
	// `t-access-inert`'s `tc-like`/`tc-unlike` clauses.
	let (status, json) = flow.logout(sid_b).await;
	assert_eq!((status, json), ok(), "logout");
	let (status, json) = flow.like_tweet(sid_b, pid).await;
	assert_eq!(
		(status, json),
		expired(),
		"the like over the revoked session"
	);
	let (status, json) = flow.unlike_tweet(sid_b, pid).await;
	assert_eq!(
		(status, json),
		expired(),
		"the unlike over the revoked session"
	);
	assert_eq!(
		flow.state().likes[&pid],
		BTreeSet::from(["bob".to_string()]),
		"the revoked steps consumed nothing"
	);

	// The edge and the like row survived the logout, so a fresh login reads
	// the post with its count — and the unlike works again. Proof:
	// `t-login-success`, `t-follow` (the edge moved once and stayed),
	// `t-unlike`.
	let sid_b2 = login_with(&flow, "bob", "pw").await;
	let (status, json) = flow.get_tweet(Some(sid_b2), pid).await;
	assert_eq!(
		(status, json),
		posted("carol", "secret", 1, vec![]),
		"the fresh session reads the count"
	);
	let (status, json) = flow.unlike_tweet(sid_b2, pid).await;
	assert_eq!((status, json), ok(), "the unlike on the fresh session");
	flow.shutdown().await;
}

/// Matrix item 6: two likers move independently — the count is `2`, and each
/// `unlike` removes only its own row (`like-post`/`unlike-post` other-user
/// clauses). Proof: `wfl-like-update`, `wfl-unlike-update`,
/// `t-like`, `t-unlike`; the set-like collapse of a repeat is section 5's
/// `likes_primary_key_is_unique`.
#[rocket::async_test]
async fn two_likers_move_independently() {
	let flow = Flow::new("private-like-two").await;
	flow.signup("alice", "pw").await;
	flow.signup("bob", "pw").await;
	let sid_a = login_with(&flow, "alice", "pw").await;
	let sid_b = login_with(&flow, "bob", "pw").await;
	let sid_c = login_with(&flow, "carol", "pw0").await;

	let (status, json) = flow.follow(sid_a, "carol").await;
	assert_eq!((status, json), ok(), "alice follows");
	let (status, json) = flow.follow(sid_b, "carol").await;
	assert_eq!((status, json), ok(), "bob follows");
	let (status, json) = flow.post_tweet(sid_c, "secret").await;
	assert_eq!(status, Status::Ok, "post");
	let pid = issued_pid(&json);
	let (status, json) = flow.like_tweet(sid_b, pid).await;
	assert_eq!((status, json), ok(), "bob likes");
	let (status, json) = flow.like_tweet(sid_a, pid).await;
	assert_eq!((status, json), ok(), "alice likes");
	let (status, json) = flow.get_tweet(Some(sid_b), pid).await;
	assert_eq!(
		(status, json),
		posted("carol", "secret", 2, vec![]),
		"the count is 2"
	);

	// bob's unlike takes only his row out: alice's stays, and the count is
	// `1`. Proof: `t-unlike`, `wfl-unlike-update`.
	let (status, json) = flow.unlike_tweet(sid_b, pid).await;
	assert_eq!((status, json), ok(), "bob unlikes");
	let (status, json) = flow.get_tweet(Some(sid_b), pid).await;
	assert_eq!(
		(status, json),
		posted("carol", "secret", 1, vec![]),
		"the count is 1"
	);
	assert_eq!(
		flow.state().likes[&pid],
		BTreeSet::from(["alice".to_string()]),
		"only alice's row is left"
	);

	// The double like stores one row: bob likes twice and the count stays
	// `2` after alice's row is there — `no-duplicate-likes`. Proof: section
	// 5's `likes_primary_key_is_unique`, `t-like` (the update is set-like).
	let (status, json) = flow.like_tweet(sid_b, pid).await;
	assert_eq!((status, json), ok(), "bob likes again");
	let (status, json) = flow.like_tweet(sid_b, pid).await;
	assert_eq!((status, json), ok(), "bob likes a third time");
	let (status, json) = flow.get_tweet(Some(sid_b), pid).await;
	assert_eq!(
		(status, json),
		posted("carol", "secret", 2, vec![]),
		"the repeat stored nothing new"
	);
	assert_eq!(
		flow.state().likes[&pid],
		BTreeSet::from(["alice".to_string(), "bob".to_string()]),
		"two rows, set-like"
	);
	flow.shutdown().await;
}

/// Matrix item 7: idempotency on a private post — a double like stores one
/// row, and an unlike without a prior like still succeeds (it stores
/// nothing; `unlike-post` has no premise that the user is in
/// `Post.likes`). Proof: section 5's dedup lemmas, `t-unlike`,
/// `wfl-unlike-answers`.
#[rocket::async_test]
async fn double_like_and_unlike_without_like() {
	let flow = Flow::new("private-like-idem").await;
	flow.signup("bob", "pw").await;
	let sid_b = login_with(&flow, "bob", "pw").await;
	let sid_c = login_with(&flow, "carol", "pw0").await;

	let (status, json) = flow.post_tweet(sid_c, "secret").await;
	assert_eq!(status, Status::Ok, "post");
	let pid = issued_pid(&json);
	let (status, json) = flow.follow(sid_b, "carol").await;
	assert_eq!((status, json), ok(), "follow");

	// An unlike without a prior like: `success` (the removal is a no-op on
	// the empty set) and no rows anywhere. Proof: `t-unlike`,
	// `wfl-unlike-answers`.
	let (status, json) = flow.unlike_tweet(sid_b, pid).await;
	assert_eq!((status, json), ok(), "the unlike without a prior like");
	assert!(flow.state().likes.is_empty(), "no rows stored");

	// The double like stores one row: the count is `1` after two likes.
	// Proof: section 5's `likes_primary_key_is_unique`, `t-like`.
	let (status, json) = flow.like_tweet(sid_b, pid).await;
	assert_eq!((status, json), ok(), "the first like");
	let (status, json) = flow.like_tweet(sid_b, pid).await;
	assert_eq!((status, json), ok(), "the second like");
	let (status, json) = flow.get_tweet(Some(sid_b), pid).await;
	assert_eq!(
		(status, json),
		posted("carol", "secret", 1, vec![]),
		"one row, set-like"
	);
	assert_eq!(
		flow.state().likes[&pid].len(),
		1,
		"the repeat stored nothing new"
	);
	flow.shutdown().await;
}

/// Matrix item 8: likes, edges and tombstones survive the database
/// close/reopen — the file-backed, reentrant flow. Proof: the reentrancy
/// contracts (`boot-dbⁿ-idem`, `boot-preserves-data`, section 1), the
/// restart property `prop_private_like_flow_restarts`.
#[rocket::async_test]
async fn likes_survive_a_restart() {
	let flow = Flow::new("private-like-restart").await;
	flow.signup("alice", "pw").await;
	flow.signup("bob", "pw").await;
	let sid_a = login_with(&flow, "alice", "pw").await;
	let sid_b = login_with(&flow, "bob", "pw").await;
	let sid_c = login_with(&flow, "carol", "pw0").await;

	let (status, json) = flow.post_tweet(sid_c, "secret").await;
	assert_eq!(status, Status::Ok, "post");
	let p_priv = issued_pid(&json);
	let (status, json) = flow.follow(sid_b, "carol").await;
	assert_eq!((status, json), ok(), "follow");
	let (status, json) = flow.like_tweet(sid_b, p_priv).await;
	assert_eq!((status, json), ok(), "like");
	// A tombstone on the side: alice's public post, deleted.
	let (status, json) = flow.post_tweet(sid_a, "public").await;
	assert_eq!(status, Status::Ok, "post");
	let p_public = issued_pid(&json);
	let (status, json) = flow.delete_tweet(sid_a, p_public).await;
	assert_eq!((status, json), ok(), "delete");
	let stored = flow.state();

	// A second instance over the same file: the connection closed, the file
	// still holds the like row, the edge, the tombstone and the sessions.
	// Proof: `boot-preserves-data` (section 1).
	let flow = flow.restart().await;
	assert_eq!(flow.state(), stored);

	// Every decision holds across the restart, decided by the file: the
	// count is still observable, the like row is still there, the tombstone
	// still denies, and the unlike still works. Proof:
	// `wfl-like-after-follow-success` and `wfl-like-then-unlike` read off
	// the reopened store; `boot-dbⁿ-idem` (section 1) for the re-seed.
	let sid_b2 = login_with(&flow, "bob", "pw").await;
	let (status, json) = flow.get_tweet(Some(sid_b2), p_priv).await;
	assert_eq!(
		(status, json),
		posted("carol", "secret", 1, vec![]),
		"the count survived the restart"
	);
	let (status, json) = flow.like_tweet(sid_b2, p_public).await;
	assert_eq!(
		(status, json),
		denied(),
		"the tombstone still denies after restart"
	);
	let (status, json) = flow.unlike_tweet(sid_b2, p_priv).await;
	assert_eq!((status, json), ok(), "the unlike survived the restart");
	let (status, json) = flow.get_tweet(Some(sid_b2), p_priv).await;
	assert_eq!(
		(status, json),
		posted("carol", "secret", 0, vec![]),
		"the count is 0 after restart"
	);
	flow.shutdown().await;
}

#[rocket::async_test]
async fn the_mirrored_routes_are_the_production_routes() {
	// The mirror exists only because the wired server answers parsed
	// commands, not outcomes (`src/server.rs:28-30`). This test pins the
	// mirror against the production `server::rocket()`: the thirteen
	// endpoints the flow uses are production routes answering the `Command`
	// `from-input` assigns — `like-tweet` and `unlike-tweet` to
	// `Command::Like`/`Command::Unlike`, the two-line bodies `wd-like` and
	// `wd-unlike` decode — and a malformed body is rejected identically by
	// both — the same `parse_action` decision, the same `ApiError`. When the
	// execution task lands and the mirror's handlers are replaced by the
	// production ones, this test keeps passing.
	let flow = Flow::new("private-like-parity").await;
	let prod = Client::tracked(server::rocket())
		.await
		.expect("the local client cannot launch the production server");

	let mut model = PlModel::new();
	let actions = [
		Action::Signup("alice".to_string(), "pw".to_string()),
		Action::Signup("bob".to_string(), "pw".to_string()),
		Action::Login("carol".to_string(), "pw0".to_string()),
		Action::Login("alice".to_string(), "pw".to_string()),
		Action::PostTweet(LoginToken(2), "public".to_string()),
		Action::PostTweet(LoginToken(1), "secret".to_string()),
		Action::Follow(LoginToken(2), "carol".to_string()),
		Action::PostReply(LoginToken(2), "under it".to_string(), TweetId(2)),
		Action::Like(LoginToken(2), TweetId(2)),
		Action::Unlike(LoginToken(2), TweetId(2)),
		Action::Like(LoginToken(2), TweetId(9999)),
		Action::Unlike(LoginToken(9999), TweetId(2)),
		Action::DeleteTweet(LoginToken(1), TweetId(1)),
		Action::GetTweet(Some(LoginToken(1)), TweetId(1)),
		Action::GetTweet(None, TweetId(1)),
		Action::GlobalTimeline(Some(LoginToken(1)), 5),
		Action::GlobalTimeline(None, 5),
		Action::PrivateTimeline(LoginToken(1), 5),
		Action::Unfollow(LoginToken(2), "carol".to_string()),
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
			Action::Like(LoginToken(sid), TweetId(pid)) => model.like(*sid, *pid),
			Action::Unlike(LoginToken(sid), TweetId(pid)) => model.unlike(*sid, *pid),
			Action::GetTweet(tk, TweetId(pid)) => {
				model.read(tk.as_ref().map(|LoginToken(s)| *s), *pid)
			}
			Action::GlobalTimeline(tk, n) => {
				model.global_timeline(tk.as_ref().map(|LoginToken(s)| *s), *n)
			}
			Action::PrivateTimeline(LoginToken(sid), n) => model.personal_timeline(*sid, *n),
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
	// remainder — so the rejections are checked on the numeric endpoints,
	// including the two like bodies. Proof: section 9's `parseNum1`,
	// `parseTokText` and the field-count lemmas (`rt-tok-text`, the
	// endpoint parsers of 9.3).
	for (route, body) in [
		("get-tweet", ""),
		("get-tweet", "x\r\n"),
		("global-timeline", "1\r\n2\r\n3\r\n"),
		("private-timeline", "x\r\n"),
		("post-reply", "1\r\n"),
		("delete-tweet", "x\r\n"),
		("like-tweet", ""),
		("like-tweet", "x\r\n"),
		("like-tweet", "1\r\n2\r\n3\r\n"),
		("unlike-tweet", ""),
		("unlike-tweet", "x\r\n"),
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
