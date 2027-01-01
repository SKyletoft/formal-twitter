//! The public HTTP interface: the thirteen `/api` endpoints of
//! `spec/Interface.agda`, plus static serving of the frontend.
//!
//! Requests are `POST` with a body of CRLF-separated lines (see
//! `to-request`); responses follow `to-response` / `to-output`. Identifiers
//! travel as decimal strings because they are `u128` and a JSON number
//! cannot hold them exactly.

use std::collections::HashMap;
use std::io::Cursor;
use std::path::PathBuf;

use rocket::State;
use rocket::http::{ContentType, Header, Status};
use rocket::response::{self, Responder, Response};
use serde_json::{Map, Value};

use crate::ids::{PostId, SessionId};
use crate::logic::AppState;
use crate::model::{Command, Outcome};

/// A response with an explicit status, optional content type and optional
/// `Cache-Control: no-store` (the spec sets it on timeline, session-token
/// and tweet responses).
pub struct ApiRes {
	pub status: Status,
	pub body: Vec<u8>,
	pub content_type: Option<ContentType>,
	pub no_store: bool,
}

impl<'r> Responder<'r, 'static> for ApiRes {
	fn respond_to(self, _: &'r rocket::Request<'_>) -> response::Result<'static> {
		let mut b = Response::build();
		b.status(self.status);
		if let Some(ct) = self.content_type {
			b.header(ct);
		}
		if self.no_store {
			b.header_adjoin(Header::new("Cache-Control", "no-store"));
		}
		b.sized_body(self.body.len(), Cursor::new(self.body)).ok()
	}
}

fn json_res(status: Status, body: Value, no_store: bool) -> ApiRes {
	ApiRes {
		status,
		body: body.to_string().into_bytes(),
		content_type: Some(ContentType::JSON),
		no_store,
	}
}

fn error_res(status: Status, code: &str) -> ApiRes {
	let mut m = Map::new();
	m.insert("error".to_string(), Value::String(code.to_string()));
	json_res(status, Value::Object(m), false)
}

fn bad_request() -> ApiRes {
	error_res(Status::BadRequest, "bad_request")
}

/// `to-output`: map a spec `Result` onto the interface `Response`.
pub fn outcome_to_res(outcome: Outcome) -> ApiRes {
	match outcome {
		Outcome::Success => ApiRes {
			status: Status::Ok,
			body: Vec::new(),
			content_type: None,
			no_store: false,
		},
		Outcome::Denied => error_res(Status::Forbidden, "access_denied"),
		Outcome::Expired => error_res(Status::Unauthorized, "session_expired"),
		Outcome::LoginFailed => error_res(Status::Unauthorized, "login_failed"),
		Outcome::SignupFailed => error_res(Status::BadRequest, "signup_failed"),
		Outcome::ReturnedTimeline(ids) => {
			let arr: Vec<Value> = ids
				.into_iter()
				.map(|p| Value::String(p.to_string()))
				.collect();
			let mut m = Map::new();
			m.insert("timeline".to_string(), Value::Array(arr));
			json_res(Status::Ok, Value::Object(m), true)
		}
		Outcome::IssuedSession(sid) => {
			let mut m = Map::new();
			m.insert("session_token".to_string(), Value::String(sid.to_string()));
			json_res(Status::Ok, Value::Object(m), true)
		}
		Outcome::CreatedPost(pid) => {
			let mut m = Map::new();
			m.insert("tweet_id".to_string(), Value::String(pid.to_string()));
			json_res(Status::Ok, Value::Object(m), false)
		}
		Outcome::ReturnedPost {
			author,
			text,
			likes,
			replies,
		} => {
			let mut m = Map::new();
			m.insert("username".to_string(), Value::String(author));
			m.insert("text".to_string(), Value::String(text));
			m.insert(
				"likes".to_string(),
				Value::Number(serde_json::Number::from(likes as u64)),
			);
			m.insert(
				"replies".to_string(),
				Value::Array(
					replies
						.into_iter()
						.map(|p| Value::String(p.to_string()))
						.collect(),
				),
			);
			json_res(Status::Ok, Value::Object(m), true)
		}
	}
}

/// Split a request body into its CRLF-separated lines. The spec's
/// `unlines-crlf` terminates every line, so a well-formed body ends with
/// `\r\n`; a body without the trailing terminator is accepted too.
fn parse_fields(body: &str, min: usize) -> Option<Vec<String>> {
	let mut lines: Vec<String> = body.split("\r\n").map(|s| s.to_string()).collect();
	if lines.last().map(|l| l.is_empty()).unwrap_or(false) {
		lines.pop();
	}
	if lines.len() < min {
		return None;
	}
	lines.truncate(min);
	Some(lines)
}

fn parse_token(s: &str) -> Option<SessionId> {
	s.trim().parse::<u128>().ok().map(SessionId)
}

fn parse_post_id(s: &str) -> Option<PostId> {
	s.trim().parse::<u128>().ok().map(PostId)
}

fn parse_nat(s: &str) -> Option<u64> {
	s.trim().parse::<u64>().ok()
}

/// Run a command against the state and map the outcome.
fn run(state: &State<AppState>, cmd: Command) -> ApiRes {
	outcome_to_res(state.inner().step(&cmd))
}

// ----------------------------------------------------------------------
// /api endpoints (order of `data Action` in the spec)
// ----------------------------------------------------------------------

#[rocket::post("/api/post-tweet", data = "<body>")]
fn post_tweet(body: String, state: &State<AppState>) -> ApiRes {
	match parse_fields(&body, 2) {
		Some(fields) => match parse_token(&fields[0]) {
			Some(sid) => run(state, Command::Publish(sid, fields[1].clone(), None)),
			None => bad_request(),
		},
		None => bad_request(),
	}
}

#[rocket::post("/api/post-reply", data = "<body>")]
fn post_reply(body: String, state: &State<AppState>) -> ApiRes {
	match parse_fields(&body, 3) {
		Some(fields) => match (parse_token(&fields[0]), parse_post_id(&fields[2])) {
			(Some(sid), Some(pid)) => {
				run(state, Command::Publish(sid, fields[1].clone(), Some(pid)))
			}
			_ => bad_request(),
		},
		None => bad_request(),
	}
}

#[rocket::post("/api/delete-tweet", data = "<body>")]
fn delete_tweet(body: String, state: &State<AppState>) -> ApiRes {
	match parse_fields(&body, 2) {
		Some(fields) => match (parse_token(&fields[0]), parse_post_id(&fields[1])) {
			(Some(sid), Some(pid)) => run(state, Command::Delete(sid, pid)),
			_ => bad_request(),
		},
		None => bad_request(),
	}
}

#[rocket::post("/api/like-tweet", data = "<body>")]
fn like_tweet(body: String, state: &State<AppState>) -> ApiRes {
	match parse_fields(&body, 2) {
		Some(fields) => match (parse_token(&fields[0]), parse_post_id(&fields[1])) {
			(Some(sid), Some(pid)) => run(state, Command::Like(sid, pid)),
			_ => bad_request(),
		},
		None => bad_request(),
	}
}

#[rocket::post("/api/unlike-tweet", data = "<body>")]
fn unlike_tweet(body: String, state: &State<AppState>) -> ApiRes {
	match parse_fields(&body, 2) {
		Some(fields) => match (parse_token(&fields[0]), parse_post_id(&fields[1])) {
			(Some(sid), Some(pid)) => run(state, Command::Unlike(sid, pid)),
			_ => bad_request(),
		},
		None => bad_request(),
	}
}

#[rocket::post("/api/follow-user", data = "<body>")]
fn follow_user(body: String, state: &State<AppState>) -> ApiRes {
	match parse_fields(&body, 2) {
		Some(fields) => match parse_token(&fields[0]) {
			Some(sid) => run(state, Command::Follow(sid, fields[1].clone())),
			None => bad_request(),
		},
		None => bad_request(),
	}
}

#[rocket::post("/api/unfollow-user", data = "<body>")]
fn unfollow_user(body: String, state: &State<AppState>) -> ApiRes {
	match parse_fields(&body, 2) {
		Some(fields) => match parse_token(&fields[0]) {
			Some(sid) => run(state, Command::Unfollow(sid, fields[1].clone())),
			None => bad_request(),
		},
		None => bad_request(),
	}
}

/// One line: anonymous read of a tweet id. Two lines: token + tweet id.
#[rocket::post("/api/get-tweet", data = "<body>")]
fn get_tweet(body: String, state: &State<AppState>) -> ApiRes {
	let lines: Vec<String> = body.split("\r\n").map(|s| s.to_string()).collect();
	let mut lines = lines;
	if lines.last().map(|l| l.is_empty()).unwrap_or(false) {
		lines.pop();
	}
	match lines.len() {
		1 => match parse_post_id(&lines[0]) {
			Some(pid) => run(state, Command::ReadPost(None, pid)),
			None => bad_request(),
		},
		2 => match (parse_token(&lines[0]), parse_post_id(&lines[1])) {
			(Some(sid), Some(pid)) => run(state, Command::ReadPost(Some(sid), pid)),
			_ => bad_request(),
		},
		_ => bad_request(),
	}
}

/// One line: anonymous global timeline. Two lines: token + length.
#[rocket::post("/api/global-timeline", data = "<body>")]
fn global_timeline(body: String, state: &State<AppState>) -> ApiRes {
	let mut lines: Vec<String> = body.split("\r\n").map(|s| s.to_string()).collect();
	if lines.last().map(|l| l.is_empty()).unwrap_or(false) {
		lines.pop();
	}
	match lines.len() {
		1 => match parse_nat(&lines[0]) {
			Some(n) => run(state, Command::ReadGlobalTimeline(None, n)),
			None => bad_request(),
		},
		2 => match (parse_token(&lines[0]), parse_nat(&lines[1])) {
			(Some(sid), Some(n)) => run(state, Command::ReadGlobalTimeline(Some(sid), n)),
			_ => bad_request(),
		},
		_ => bad_request(),
	}
}

#[rocket::post("/api/private-timeline", data = "<body>")]
fn private_timeline(body: String, state: &State<AppState>) -> ApiRes {
	match parse_fields(&body, 2) {
		Some(fields) => match (parse_token(&fields[0]), parse_nat(&fields[1])) {
			(Some(sid), Some(n)) => run(state, Command::ReadPersonalTimeline(sid, n)),
			_ => bad_request(),
		},
		None => bad_request(),
	}
}

#[rocket::post("/api/logout", data = "<body>")]
fn logout(body: String, state: &State<AppState>) -> ApiRes {
	match parse_fields(&body, 1) {
		Some(fields) => match parse_token(&fields[0]) {
			Some(sid) => run(state, Command::RevokeToken(sid)),
			None => bad_request(),
		},
		None => bad_request(),
	}
}

#[rocket::post("/api/login", data = "<body>")]
fn login(body: String, state: &State<AppState>) -> ApiRes {
	match parse_fields(&body, 2) {
		Some(fields) => run(
			state,
			Command::Authenticate(fields[0].clone(), fields[1].clone()),
		),
		None => bad_request(),
	}
}

#[rocket::post("/api/signup", data = "<body>")]
fn signup(body: String, state: &State<AppState>) -> ApiRes {
	match parse_fields(&body, 2) {
		Some(fields) => run(
			state,
			Command::Register(fields[0].clone(), fields[1].clone()),
		),
		None => bad_request(),
	}
}

// ----------------------------------------------------------------------
// frontend
// ----------------------------------------------------------------------

/// The frontend is small and static: load it once at startup instead of
/// hitting the disk per request.
pub struct Frontend {
	files: HashMap<String, (ContentType, Vec<u8>)>,
}

fn content_type_for(path: &str) -> ContentType {
	if path.ends_with(".html") {
		ContentType::HTML
	} else if path.ends_with(".js") {
		ContentType::JavaScript
	} else if path.ends_with(".css") {
		ContentType::CSS
	} else {
		ContentType::Plain
	}
}

impl Frontend {
	/// `dir` holds `index.html`, `app.js`, `style.css` plus `classic/` and
	/// `modern/` subdirectories. Only whitelisted names are ever served, so
	/// no path can escape the directory.
	pub fn load(dir: &str) -> Self {
		let mut files = HashMap::new();
		let candidates: &[(&str, &str)] = &[
			("index.html", "index.html"),
			("app.js", "app.js"),
			("style.css", "style.css"),
			("classic", "classic/index.html"),
			("classic/index.html", "classic/index.html"),
			("classic/app.js", "classic/app.js"),
			("classic/style.css", "classic/style.css"),
			("modern", "modern/index.html"),
			("modern/index.html", "modern/index.html"),
			("modern/app.js", "modern/app.js"),
			("modern/style.css", "modern/style.css"),
		];
		for (route, rel) in candidates {
			let path = std::path::Path::new(dir).join(rel);
			if let Ok(bytes) = std::fs::read(&path) {
				files.insert(route.to_string(), (content_type_for(rel), bytes));
			}
		}
		Frontend { files }
	}
}

#[rocket::get("/<path..>")]
fn frontend(path: PathBuf, frontend: &State<Frontend>) -> Option<ApiRes> {
	let key = path.to_string_lossy().to_string();
	let key = key.trim_start_matches('/');
	let (ct, bytes) = frontend.files.get(key)?;
	Some(ApiRes {
		status: Status::Ok,
		body: bytes.clone(),
		content_type: Some(ct.clone()),
		no_store: false,
	})
}

pub fn api_routes() -> Vec<rocket::Route> {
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
		logout,
		login,
		signup,
		frontend,
	]
}
