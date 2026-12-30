//! The HTTP interface of `spec/Interface.agda`: request parsing (`to-request`
//! read from the wire), the `Action` → `Command` mapping (`from-input`), and
//! response rendering (`to-output` ∘ `to-response`).
//!
//! Every endpoint is a POST whose body is the spec's `unlines-crlf` framing:
//! one value per CRLF-terminated line, with the token first.  `get-tweet` and
//! `global-timeline` accept either the authenticated body (`[token, value]`)
//! or the anonymous body (`[value]`), distinguished by line count.
//!
//! The spec only defines responses for well-formed actions.  Malformed
//! requests (wrong line count, non-numeric ids) are answered with
//! `400 {"error": "bad_request"}`, an extension outside the spec's `Response`
//! set; the reference clients never produce them.
use std::sync::Mutex;
use std::time::{SystemTime, UNIX_EPOCH};

use diesel::sqlite::SqliteConnection;
use rocket::http::Status;
use rocket::response::{Responder, Response, Result as ResponseResult};
use rocket::{State, get, post};

use crate::cache::{Cache, Timestamp};
use crate::engine::{self, Command, Result};
use crate::model::{PostId, SessionId, World, can_read_post, is_post_public};
use crate::store;

/// Cache bounds: at most this many cached read results, each fresh for this
/// many milliseconds.  The bounds are what keeps the RAM cache bounded; see
/// `crate::cache`.
const CACHE_MAX_ENTRIES: usize = 512;
const CACHE_TTL_MS: u64 = 60_000;

/// The shared server state: the world (the RAM cache of the database), its
/// database connection, and the bounded cache of read results.
pub struct AppState {
	pub world: World,
	pub conn: SqliteConnection,
	pub cache: Cache<CacheKey, Result>,
}

impl AppState {
	pub fn new(world: World, conn: SqliteConnection) -> Self {
		AppState {
			world,
			conn,
			cache: Cache::new(CACHE_MAX_ENTRIES, CACHE_TTL_MS),
		}
	}
}

/// What a cached read result is for: a post view, or a timeline of a given
/// length for a given session (or anonymously).
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum CacheKey {
	Post(PostId),
	GlobalTimeline(Option<SessionId>, usize),
	PersonalTimeline(SessionId, usize),
}

type Shared = Mutex<AppState>;

/// `Response` does not implement `Responder` in rocket 0.5, so route handlers
/// return this newtype (see rocket's own `response-framing` test).
struct ApiResponse(Response<'static>);

impl<'r> Responder<'r, 'static> for ApiResponse {
	fn respond_to(self, _: &'r rocket::Request<'_>) -> ResponseResult<'static> {
		Ok(self.0)
	}
}

/// Run `cmd` against the world and render its result.
///
/// * Reads are served from the RAM cache when a fresh entry exists; otherwise
///   the world is stepped on a clone and the result is cached for the next
///   identical request.
/// * Writes go to the database first: the delta between the old and the new
///   world is written in one transaction, and only then are the world and the
///   caches updated and the response served.  A failed write leaves both the
///   world and the database untouched.
fn handle(state: &State<Shared>, cmd: Command) -> ApiResponse {
	let mut app = match state.lock() {
		Ok(app) => app,
		Err(_) => return internal_error(),
	};
	if !engine::mutates(&cmd)
		&& let Some(result) = cached_result(&mut app, &cmd)
	{
		return response_for(result);
	}
	let mutates = engine::mutates(&cmd);
	let cache_key = cache_key_for(&cmd);
	let mut next = app.world.clone();
	let result = engine::step(&mut next, cmd);
	if mutates {
		// `world` and `conn` are disjoint fields of the state; borrow them
		// through one mutable borrow of the guard so they don't conflict.
		let state: &mut AppState = &mut app;
		if let Err(e) = store::save_delta(&state.world, &next, &mut state.conn) {
			eprintln!("database write failed: {e}");
			return internal_error();
		}
		state.world = next;
		state.cache.clear();
	} else if let Some(key) = cache_key {
		cache_read(&mut app, key, &result);
	}
	response_for(result)
}

/// The cached result for a read command, if a fresh entry exists.  `None`
/// when the command is not cacheable, the session may not read the result, or
/// nothing is cached — the caller then computes the result normally.
fn cached_result(app: &mut AppState, cmd: &Command) -> Option<Result> {
	let now = now_ms();
	match cmd {
		Command::ReadPost { sid, pid } => {
			// The permission check runs against the live world, never the
			// cache, so a cached view is only ever served to a session that
			// may read the post.
			let readable = match sid {
				Some(sid) => can_read_post(&app.world, *sid, *pid),
				None => is_post_public(&app.world, *pid),
			};
			if !readable {
				return None;
			}
			app.cache.get(&CacheKey::Post(*pid), now)
		}
		Command::ReadGlobalTimeline { sid, n } => {
			// An invalid session steps to `expired`; don't cache that.
			if let Some(sid) = sid
				&& app.world.valid_session(*sid).is_none()
			{
				return None;
			}
			app.cache.get(&CacheKey::GlobalTimeline(*sid, *n), now)
		}
		Command::ReadPersonalTimeline { sid, n } => {
			app.world.valid_session(*sid)?;
			app.cache.get(&CacheKey::PersonalTimeline(*sid, *n), now)
		}
		_ => None,
	}
}

/// The cache key of a read command, if it is cacheable at all.
fn cache_key_for(cmd: &Command) -> Option<CacheKey> {
	match cmd {
		Command::ReadPost { pid, .. } => Some(CacheKey::Post(*pid)),
		Command::ReadGlobalTimeline { sid, n } => Some(CacheKey::GlobalTimeline(*sid, *n)),
		Command::ReadPersonalTimeline { sid, n } => Some(CacheKey::PersonalTimeline(*sid, *n)),
		_ => None,
	}
}

/// Cache the result of a successful read so the next identical request is
/// served from RAM.  Only successful reads are cached: a denied or expired
/// result depends on state a mutation may change, and mutations clear the
/// cache anyway.
fn cache_read(app: &mut AppState, key: CacheKey, result: &Result) {
	let now = now_ms();
	match result {
		// `step` already enforced readability: a denied read returns `Denied`,
		// which is not cached.
		Result::ReturnedPost { .. } | Result::ReturnedTimeline(_) => {
			app.cache.insert(key, now, result.clone());
		}
		_ => {}
	}
}

/// Milliseconds since the Unix epoch; the cache's time unit.
fn now_ms() -> Timestamp {
	SystemTime::now()
		.duration_since(UNIX_EPOCH)
		.map(|d| d.as_millis() as u64)
		.unwrap_or(0)
}

fn internal_error() -> ApiResponse {
	ApiResponse(error_response(
		Status::InternalServerError,
		r#"{"error": "internal_error"}"#,
	))
}

// ---------------------------------------------------------------------------
// Request parsing
// ---------------------------------------------------------------------------

/// Split a spec-framed body into its lines.  `unlines-crlf` terminates every
/// line with CRLF, so the split yields a trailing empty piece that is dropped.
fn body_lines(body: &str) -> Vec<&str> {
	let mut lines: Vec<&str> = body.split("\r\n").collect();
	if lines.last() == Some(&"") {
		lines.pop();
	}
	lines
}

fn parse_id(s: &str) -> Option<PostId> {
	s.parse().ok()
}

/// `400 {"error": "bad_request"}` for malformed requests (see module docs).
fn bad_request() -> ApiResponse {
	ApiResponse(error_response(
		Status::BadRequest,
		r#"{"error": "bad_request"}"#,
	))
}

// ---------------------------------------------------------------------------
// Routes
// ---------------------------------------------------------------------------

#[post("/api/post-tweet", data = "<body>")]
fn post_tweet(body: String, state: &State<Shared>) -> ApiResponse {
	match body_lines(&body).as_slice() {
		[token, text] => match parse_id(token) {
			Some(sid) => handle(
				state,
				Command::Publish {
					sid,
					text: (*text).to_owned(),
					parent: None,
				},
			),
			None => bad_request(),
		},
		_ => bad_request(),
	}
}

#[post("/api/post-reply", data = "<body>")]
fn post_reply(body: String, state: &State<Shared>) -> ApiResponse {
	match body_lines(&body).as_slice() {
		[token, text, parent] => match (parse_id(token), parse_id(parent)) {
			(Some(sid), Some(ppid)) => handle(
				state,
				Command::Publish {
					sid,
					text: (*text).to_owned(),
					parent: Some(ppid),
				},
			),
			_ => bad_request(),
		},
		_ => bad_request(),
	}
}

#[post("/api/delete-tweet", data = "<body>")]
fn delete_tweet(body: String, state: &State<Shared>) -> ApiResponse {
	match body_lines(&body).as_slice() {
		[token, pid] => match (parse_id(token), parse_id(pid)) {
			(Some(sid), Some(pid)) => handle(state, Command::Delete { sid, pid }),
			_ => bad_request(),
		},
		_ => bad_request(),
	}
}

#[post("/api/like-tweet", data = "<body>")]
fn like_tweet(body: String, state: &State<Shared>) -> ApiResponse {
	match body_lines(&body).as_slice() {
		[token, pid] => match (parse_id(token), parse_id(pid)) {
			(Some(sid), Some(pid)) => handle(state, Command::Like { sid, pid }),
			_ => bad_request(),
		},
		_ => bad_request(),
	}
}

#[post("/api/unlike-tweet", data = "<body>")]
fn unlike_tweet(body: String, state: &State<Shared>) -> ApiResponse {
	match body_lines(&body).as_slice() {
		[token, pid] => match (parse_id(token), parse_id(pid)) {
			(Some(sid), Some(pid)) => handle(state, Command::Unlike { sid, pid }),
			_ => bad_request(),
		},
		_ => bad_request(),
	}
}

#[post("/api/follow-user", data = "<body>")]
fn follow_user(body: String, state: &State<Shared>) -> ApiResponse {
	match body_lines(&body).as_slice() {
		[token, followee] => match parse_id(token) {
			Some(sid) => handle(
				state,
				Command::Follow {
					sid,
					followee: (*followee).to_owned(),
				},
			),
			None => bad_request(),
		},
		_ => bad_request(),
	}
}

#[post("/api/unfollow-user", data = "<body>")]
fn unfollow_user(body: String, state: &State<Shared>) -> ApiResponse {
	match body_lines(&body).as_slice() {
		[token, followee] => match parse_id(token) {
			Some(sid) => handle(
				state,
				Command::Unfollow {
					sid,
					followee: (*followee).to_owned(),
				},
			),
			None => bad_request(),
		},
		_ => bad_request(),
	}
}

#[post("/api/get-tweet", data = "<body>")]
fn get_tweet(body: String, state: &State<Shared>) -> ApiResponse {
	match body_lines(&body).as_slice() {
		[token, pid] => match (parse_id(token), parse_id(pid)) {
			(Some(sid), Some(pid)) => handle(
				state,
				Command::ReadPost {
					sid: Some(sid),
					pid,
				},
			),
			_ => bad_request(),
		},
		[pid] => match parse_id(pid) {
			Some(pid) => handle(state, Command::ReadPost { sid: None, pid }),
			None => bad_request(),
		},
		_ => bad_request(),
	}
}

#[post("/api/global-timeline", data = "<body>")]
fn global_timeline(body: String, state: &State<Shared>) -> ApiResponse {
	match body_lines(&body).as_slice() {
		[token, len] => match (parse_id(token), parse_id(len)) {
			(Some(sid), Some(n)) => handle(
				state,
				Command::ReadGlobalTimeline {
					sid: Some(sid),
					n: n as usize,
				},
			),
			_ => bad_request(),
		},
		[len] => match parse_id(len) {
			Some(n) => handle(
				state,
				Command::ReadGlobalTimeline {
					sid: None,
					n: n as usize,
				},
			),
			None => bad_request(),
		},
		_ => bad_request(),
	}
}

#[post("/api/private-timeline", data = "<body>")]
fn private_timeline(body: String, state: &State<Shared>) -> ApiResponse {
	match body_lines(&body).as_slice() {
		[token, len] => match (parse_id(token), parse_id(len)) {
			(Some(sid), Some(n)) => {
				handle(state, Command::ReadPersonalTimeline { sid, n: n as usize })
			}
			_ => bad_request(),
		},
		_ => bad_request(),
	}
}

#[post("/api/login", data = "<body>")]
fn login(body: String, state: &State<Shared>) -> ApiResponse {
	match body_lines(&body).as_slice() {
		[username, password] => handle(
			state,
			Command::Authenticate {
				username: (*username).to_owned(),
				password: (*password).to_owned(),
			},
		),
		_ => bad_request(),
	}
}

#[post("/api/logout", data = "<body>")]
fn logout(body: String, state: &State<Shared>) -> ApiResponse {
	match body_lines(&body).as_slice() {
		[token] => match parse_id(token) {
			Some(sid) => handle(state, Command::RevokeToken { sid }),
			None => bad_request(),
		},
		_ => bad_request(),
	}
}

#[post("/api/signup", data = "<body>")]
fn signup(body: String, state: &State<Shared>) -> ApiResponse {
	match body_lines(&body).as_slice() {
		[username, password] => handle(
			state,
			Command::Register {
				username: (*username).to_owned(),
				password: (*password).to_owned(),
			},
		),
		_ => bad_request(),
	}
}

/// Health/readiness probe for the integration tests; not part of the spec.
#[get("/api/health")]
fn health() -> &'static str {
	"ok"
}

/// Cache statistics for the integration tests; not part of the spec (like
/// `/api/health`).  Reports the RAM cache's size, hit/miss counters and its
/// count/time bounds.
#[get("/api/cache-stats")]
fn cache_stats(state: &State<Shared>) -> ApiResponse {
	let app = match state.lock() {
		Ok(app) => app,
		Err(_) => return internal_error(),
	};
	ApiResponse(ok_json(
		&format!(
			r#"{{"entries": {}, "hits": {}, "misses": {}, "max_entries": {}, "ttl_ms": {}}}"#,
			app.cache.len(),
			app.cache.hits(),
			app.cache.misses(),
			app.cache.max_entries(),
			app.cache.ttl_ms()
		),
		false,
	))
}

pub fn routes() -> Vec<rocket::Route> {
	rocket::routes![
		post_tweet,
		post_reply,
		delete_tweet,
		like_tweet,
		unlike_tweet,
		follow_user,
		unfollow_user,
		get_tweet,
		global_timeline,
		private_timeline,
		login,
		logout,
		signup,
		health,
		cache_stats
	]
}

// ---------------------------------------------------------------------------
// Responses (`to-output` ∘ `to-response`)
// ---------------------------------------------------------------------------

fn response_for(result: Result) -> ApiResponse {
	ApiResponse(match result {
		// ok: a 200 with an empty body.
		Result::Success => ok_response(),
		Result::Denied => error_response(Status::Forbidden, r#"{"error": "access_denied"}"#),
		Result::Expired => error_response(Status::Unauthorized, r#"{"error": "session_expired"}"#),
		Result::LoginFailed => error_response(Status::Unauthorized, r#"{"error": "login_failed"}"#),
		Result::SignupFailed => error_response(Status::BadRequest, r#"{"error": "signup_failed"}"#),
		Result::IssuedSession(sid) => ok_json(&format!(r#"{{"session_token": "{sid}"}}"#), true),
		Result::CreatedPost(pid) => ok_json(&format!(r#"{{"tweet_id": "{pid}"}}"#), false),
		Result::ReturnedTimeline(pids) => ok_json(
			&format!(r#"{{"timeline": [{}]}}"#, show_tweets(&pids)),
			true,
		),
		Result::ReturnedPost {
			author,
			text,
			likes,
			replies,
		} => ok_json(
			&format!(
				r#"{{"username": "{}", "text": "{}", "likes": {likes}, "replies": [{}]}}"#,
				escape(&author),
				escape(&text),
				show_tweets(&replies)
			),
			true,
		),
	})
}

/// `to-response ok`: 200, Date, Content-Length: 0, empty body.  Rocket sets
/// Content-Length itself from the body size.
fn ok_response() -> Response<'static> {
	Response::build()
		.status(Status::Ok)
		.raw_header("Date", rfc2822_now())
		.sized_body(0, std::io::Cursor::new(Vec::<u8>::new()))
		.finalize()
}

/// An error body with Date and Content-Type, per the spec's error responses.
fn error_response(status: Status, body: &str) -> Response<'static> {
	Response::build()
		.status(status)
		.raw_header("Date", rfc2822_now())
		.raw_header("Content-Type", "application/json")
		.sized_body(body.len(), std::io::Cursor::new(body.to_owned()))
		.finalize()
}

/// A 200 JSON body.  `no_store` adds the spec's `Cache-Control: no-store`
/// (present on timeline, session-token and tweet responses).
fn ok_json(body: &str, no_store: bool) -> Response<'static> {
	let mut builder = Response::build();
	builder.status(Status::Ok).raw_header("Date", rfc2822_now());
	if no_store {
		builder.raw_header("Cache-Control", "no-store");
	}
	builder
		.raw_header("Content-Type", "application/json")
		.sized_body(body.len(), std::io::Cursor::new(body.to_owned()))
		.finalize()
}

/// `show-tweets`: ids separated by ", ", unquoted.
fn show_tweets(pids: &[PostId]) -> String {
	pids.iter()
		.map(|pid| pid.to_string())
		.collect::<Vec<String>>()
		.join(", ")
}

/// `escape`: JSON string escaping for the tweet response's username and text.
fn escape(s: &str) -> String {
	let mut out = String::with_capacity(s.len());
	for c in s.chars() {
		match c {
			'"' => out.push_str("\\\""),
			'\\' => out.push_str("\\\\"),
			'\n' => out.push_str("\\n"),
			'\r' => out.push_str("\\r"),
			'\t' => out.push_str("\\t"),
			c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
			c => out.push(c),
		}
	}
	out
}

// ---------------------------------------------------------------------------
// Dates (the spec postulates `date : String`; HTTP wants an IMF-fixdate)
// ---------------------------------------------------------------------------

const WEEKDAYS: [&str; 7] = ["Thu", "Fri", "Sat", "Sun", "Mon", "Tue", "Wed"];
const MONTHS: [&str; 12] = [
	"Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec",
];

fn rfc2822_now() -> String {
	let secs = SystemTime::now()
		.duration_since(UNIX_EPOCH)
		.map(|d| d.as_secs())
		.unwrap_or(0);
	let days = (secs / 86_400) as i64;
	let (year, month, day) = civil_from_days(days);
	let weekday = WEEKDAYS[(((days % 7) + 7) % 7) as usize];
	format!(
		"{weekday}, {day:02} {} {year:04} {:02}:{:02}:{:02} +0000",
		MONTHS[(month - 1) as usize],
		(secs % 86_400) / 3_600,
		(secs % 3_600) / 60,
		secs % 60
	)
}

/// Days since the epoch (1970-01-01, a Thursday) to a civil date; Hinnant's
/// algorithm.
fn civil_from_days(z: i64) -> (i64, u32, u32) {
	let z = z + 719_468;
	let era = if z >= 0 { z } else { z - 146_096 } / 146_097;
	let doe = z - era * 146_097;
	let yoe = (doe - doe / 1460 + doe / 36_524 - doe / 146_096) / 365;
	let y = yoe + era * 400;
	let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
	let mp = (5 * doy + 2) / 153;
	let d = doy - (153 * mp + 2) / 5 + 1;
	let m = if mp < 10 { mp + 3 } else { mp - 9 };
	(if m <= 2 { y + 1 } else { y }, m as u32, d as u32)
}

#[cfg(test)]
mod tests {
	//! Sanity checks for the response-rendering helpers.  These have no
	//! counterpart in `ImplProofs.agda` because the spec postulates their
	//! behaviour: `escape`, `unlines-crlf` and `date` are `postulate`d in
	//! `spec/Interface.agda`, and `show-tweets` is defined only in terms of the
	//! postulated `show : Nat → String` — so there is no equational spec
	//! content to prove at the Twitter level.  The tests pin the Rust
	//! rendering to the shape the spec's `to-response` implies; the network
	//! integration tests check the rendered bodies end to end.
	use super::*;

	#[test]
	fn escape_matches_json_rules() {
		assert_eq!(escape(r#"a"b\c"#), r#"a\"b\\c"#);
		assert_eq!(escape("h\n\r\t"), "h\\n\\r\\t");
		assert_eq!(escape("\u{1}"), "\\u0001");
		assert_eq!(escape("plain"), "plain");
	}

	#[test]
	fn body_framing_splits_lines() {
		assert_eq!(body_lines("a\r\nb\r\n"), vec!["a", "b"]);
		assert_eq!(body_lines("a\r\n\r\n"), vec!["a", ""]);
		assert_eq!(body_lines(""), Vec::<&str>::new());
	}

	#[test]
	fn civil_dates_are_correct() {
		assert_eq!(civil_from_days(0), (1970, 1, 1));
		assert_eq!(civil_from_days(-1), (1969, 12, 31));
		// 2*10^9 seconds after the epoch is 2033-05-18 (day 23148).
		assert_eq!(civil_from_days(2_000_000_000 / 86_400), (2033, 5, 18));
	}

	#[test]
	fn show_tweets_matches_spec() {
		assert_eq!(show_tweets(&[]), "");
		assert_eq!(show_tweets(&[7]), "7");
		assert_eq!(show_tweets(&[3, 1, 2]), "3, 1, 2");
	}
}
