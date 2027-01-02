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
use rocket::http::{ContentType, CookieJar, Header, Status};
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
	pub set_cookie: Option<String>,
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
		if let Some(cookie) = self.set_cookie {
			b.header(Header::new("Set-Cookie", cookie));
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
		set_cookie: None,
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
			set_cookie: None,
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
			parent,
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
			// `show-parent` (Interface.agda): null for no parent, the id as
			// a decimal string otherwise.
			m.insert(
				"parent".to_string(),
				match parent {
					Some(p) => Value::String(p.to_string()),
					None => Value::Null,
				},
			);
			json_res(Status::Ok, Value::Object(m), true)
		}
	}
}

/// Split a request body into its CRLF-separated fields. The spec's
/// `unlines-crlf` terminates every line, so a well-formed body ends with
/// `\r\n`; a body without the trailing terminator is accepted too.
fn split_fields(body: &str) -> Vec<String> {
	let mut lines: Vec<String> = body.split("\r\n").map(|s| s.to_string()).collect();
	if lines.last().map(|l| l.is_empty()).unwrap_or(false) {
		lines.pop();
	}
	lines
}

/// The wire grammar is exact: `to-request` (Interface.agda) emits precisely
/// an endpoint's fields and `from-input` consumes them, and parsing is
/// "entirely unvalidated on purpose" — so the server itself must enforce the
/// arity. A body with fewer or more lines than the endpoint expects is
/// malformed; extra lines are never silently dropped.
fn parse_fields(body: &str, arity: usize) -> Option<Vec<String>> {
	let lines = split_fields(body);
	if lines.len() == arity {
		Some(lines)
	} else {
		None
	}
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
	let lines = split_fields(&body);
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
	let lines = split_fields(&body);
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

/// Name of the cookie that remembers which frontend the visitor chose.
const VIEW_COOKIE: &str = "ft-view";

/// The frontend files are embedded into the binary so serving works no
/// matter the process cwd (e.g. under `nix run`, where the frontend is
/// installed at `$out/frontend` while the cwd is arbitrary). The relative
/// path resolves both in the repo checkout and in the nix build: flake.nix
/// copies `frontend/` next to the unpacked backend crate before compiling.
const EMBEDDED_MODERN_INDEX: &str = include_str!("../../frontend/modern/index.html");
const EMBEDDED_MODERN_APP_JS: &str = include_str!("../../frontend/modern/app.js");
const EMBEDDED_MODERN_STYLE_CSS: &str = include_str!("../../frontend/modern/style.css");
const EMBEDDED_CLASSIC_INDEX: &str = include_str!("../../frontend/classic/index.html");
const EMBEDDED_CLASSIC_APP_JS: &str = include_str!("../../frontend/classic/app.js");
const EMBEDDED_CLASSIC_STYLE_CSS: &str = include_str!("../../frontend/classic/style.css");

/// The frontend is small and static: load it once at startup instead of
/// hitting the disk per request. A whitelisted file that is missing on disk
/// falls back to its embedded copy, so a missing `--frontend` directory
/// still serves the whole frontend.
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
	/// Every whitelisted name is resolvable: read it from `dir` when it
	/// exists there (a sentinel file on disk wins over the embedded copy),
	/// otherwise serve the embedded bytes. `dir` holds `index.html`,
	/// `app.js`, `style.css` plus `classic/` and `modern/` subdirectories;
	/// only these exact names are ever looked up, so no path can escape the
	/// directory.
	pub fn load(dir: &str) -> Self {
		let embedded: &[(&str, &str, &[u8])] = &[
			(
				"modern",
				"modern/index.html",
				EMBEDDED_MODERN_INDEX.as_bytes(),
			),
			(
				"modern/index.html",
				"modern/index.html",
				EMBEDDED_MODERN_INDEX.as_bytes(),
			),
			(
				"modern/app.js",
				"modern/app.js",
				EMBEDDED_MODERN_APP_JS.as_bytes(),
			),
			(
				"modern/style.css",
				"modern/style.css",
				EMBEDDED_MODERN_STYLE_CSS.as_bytes(),
			),
			(
				"classic",
				"classic/index.html",
				EMBEDDED_CLASSIC_INDEX.as_bytes(),
			),
			(
				"classic/index.html",
				"classic/index.html",
				EMBEDDED_CLASSIC_INDEX.as_bytes(),
			),
			(
				"classic/app.js",
				"classic/app.js",
				EMBEDDED_CLASSIC_APP_JS.as_bytes(),
			),
			(
				"classic/style.css",
				"classic/style.css",
				EMBEDDED_CLASSIC_STYLE_CSS.as_bytes(),
			),
		];
		let mut files: HashMap<String, (ContentType, Vec<u8>)> = embedded
			.iter()
			.map(|(route, rel, bytes)| (route.to_string(), (content_type_for(rel), bytes.to_vec())))
			.collect();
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
fn frontend(path: PathBuf, jar: &CookieJar<'_>, frontend: &State<Frontend>) -> Option<ApiRes> {
	let key = path.to_string_lossy();
	let key = key.trim_matches('/');
	// `GET /` serves the chosen frontend directly: the view cookie picks
	// classic, and anything else (including no cookie) gets modern. The
	// page varies per visitor, so it must not be cached.
	if key.is_empty() {
		let view = match jar.get(VIEW_COOKIE).map(|c| c.value()) {
			Some("classic") => "classic",
			_ => "modern",
		};
		let (ct, bytes) = frontend.files.get(view)?;
		return Some(ApiRes {
			status: Status::Ok,
			body: bytes.clone(),
			content_type: Some(ct.clone()),
			no_store: true,
			set_cookie: None,
		});
	}
	let (ct, bytes) = frontend.files.get(key)?;
	// Opening one of the view pages records that choice, so the next visit
	// to `/` serves the same frontend directly.
	let set_cookie = match key {
		"classic" | "classic/index.html" => {
			Some("ft-view=classic; Path=/; Max-Age=31536000; SameSite=Lax".to_string())
		}
		"modern" | "modern/index.html" => {
			Some("ft-view=modern; Path=/; Max-Age=31536000; SameSite=Lax".to_string())
		}
		_ => None,
	};
	Some(ApiRes {
		status: Status::Ok,
		body: bytes.clone(),
		content_type: Some(ct.clone()),
		no_store: false,
		set_cookie,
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

#[cfg(test)]
mod tests {
	use super::*;
	use quickcheck_macros::quickcheck;

	/// A well-formed body: every field CRLF-terminated. An empty field list is
	/// the empty body; a single empty field is just the CRLF terminator.
	fn body_of(fields: &[String]) -> String {
		let mut s = fields.join("\r\n");
		if !fields.is_empty() {
			s.push_str("\r\n");
		}
		s
	}

	/// Property: the parser enforces the exact wire arity — a body of exactly
	/// `n` fields parses to them (with or without the trailing CRLF
	/// terminator, except where the last field is empty and therefore
	/// indistinguishable from the terminator itself); one field too few or
	/// too many is malformed, and extra lines are never silently dropped.
	/// Fields include the empty string; the CRLF wire format cannot carry
	/// `\r`/`\n` inside a field, so non-empty fields use a safe alphabet.
	/// Mirrored by the `parse-strict` lemmas in ImplProofs.agda.
	#[quickcheck]
	fn qc_parse_fields(fields: Vec<u32>, extra: Vec<u32>) -> bool {
		let field = |v: u32| {
			if v.is_multiple_of(11) {
				String::new()
			} else {
				format!("f{}", v % 1000)
			}
		};
		let fields: Vec<String> = fields.iter().map(|v| field(*v)).collect();
		let n = fields.len();
		let body = body_of(&fields);
		// A well-formed body parses to exactly its fields, with or without
		// the trailing terminator.
		let terminated = parse_fields(&body, n) == Some(fields.clone());
		let unterminated = if fields.last().is_some_and(|f| !f.is_empty()) {
			parse_fields(&fields.join("\r\n"), n) == Some(fields.clone())
		} else {
			true
		};
		let exact = terminated && unterminated;
		// One field too few (and any arity above the line count) is malformed.
		let short = (n == 0 || parse_fields(&fields[..n - 1].join("\r\n"), n).is_none())
			&& parse_fields(&body, n + 1).is_none();
		// One field too many is malformed.
		let all = {
			let mut all = fields.clone();
			for v in extra.iter().take(3) {
				all.push(field(*v));
			}
			all
		};
		let long = all.len() <= n || parse_fields(&body_of(&all), n).is_none();
		exact && short && long
	}

	/// Property: session ids, post ids and timeline lengths round-trip
	/// through their decimal wire representation, and clearly invalid fields
	/// (non-numeric, negative, overflowing) are rejected before `step` sees
	/// them. The round-trip is what makes the wire encoding injective
	/// (`parse-inverts-injective` in ImplProofs.agda).
	#[quickcheck]
	fn qc_parse_id_fields(sid: u128, pid: u128, n: u64) -> bool {
		parse_token(&sid.to_string()) == Some(SessionId(sid))
			&& parse_post_id(&pid.to_string()) == Some(PostId(pid))
			&& parse_nat(&n.to_string()) == Some(n)
			&& parse_token("abc").is_none()
			&& parse_token("").is_none()
			&& parse_token("-1").is_none()
			&& parse_token("12abc").is_none()
			&& parse_token(&format!("{}0", u128::MAX)).is_none()
			&& parse_post_id(&format!("{}0", u128::MAX)).is_none()
			&& parse_nat(&format!("{}0", u64::MAX)).is_none()
	}

	/// Property: every outcome maps to the documented response — status,
	/// content type, body and no-store flag — matching Interface.agda's
	/// `to-output` / `to-response`: ok, permission-error,
	/// outdated-login-token, login-error, signup-error, tweet-id,
	/// session-token, timeline, tweet. Ids travel as decimal strings, so they
	/// round-trip through the JSON. The tweet body carries the post's parent
	/// per `show-parent`: `null` without one, the id as a decimal string with
	/// one (`parent_seed` alternates the two cases across runs). Mirrored by
	/// the `to-output-*` and `show-parent-*` lemmas in ImplProofs.agda.
	#[quickcheck]
	fn qc_outcome_to_res(
		sid: u128,
		pid: u128,
		likes: u64,
		timeline: Vec<u128>,
		user: String,
		text: String,
		parent_seed: u128,
	) -> bool {
		let well_formed = |res: &ApiRes, code: Status, no_store: bool, json: bool| {
			res.status == code
				&& res.no_store == no_store
				&& res.content_type == if json { Some(ContentType::JSON) } else { None }
		};
		let body = |res: &ApiRes| String::from_utf8_lossy(&res.body).into_owned();

		// ok: 200, empty body, no content type, cacheable.
		let ok = outcome_to_res(Outcome::Success);
		well_formed(&ok, Status::Ok, false, false)
			&& ok.body.is_empty()
			// permission-error: 403 access_denied.
			&& {
				let r = outcome_to_res(Outcome::Denied);
				well_formed(&r, Status::Forbidden, false, true)
					&& body(&r) == "{\"error\":\"access_denied\"}"
			}
			// outdated-login-token: 401 session_expired.
			&& {
				let r = outcome_to_res(Outcome::Expired);
				well_formed(&r, Status::Unauthorized, false, true)
					&& body(&r) == "{\"error\":\"session_expired\"}"
			}
			// login-error: 401 login_failed.
			&& {
				let r = outcome_to_res(Outcome::LoginFailed);
				well_formed(&r, Status::Unauthorized, false, true)
					&& body(&r) == "{\"error\":\"login_failed\"}"
			}
			// signup-error: 400 signup_failed.
			&& {
				let r = outcome_to_res(Outcome::SignupFailed);
				well_formed(&r, Status::BadRequest, false, true)
					&& body(&r) == "{\"error\":\"signup_failed\"}"
			}
			// tweet-id: 200, the id as a decimal string, JSON, cacheable.
			&& {
				let r = outcome_to_res(Outcome::CreatedPost(PostId(pid)));
				well_formed(&r, Status::Ok, false, true)
					&& body(&r) == format!("{{\"tweet_id\":\"{pid}\"}}")
			}
			// session-token: 200, JSON, no-store.
			&& {
				let r = outcome_to_res(Outcome::IssuedSession(SessionId(sid)));
				well_formed(&r, Status::Ok, true, true)
					&& body(&r) == format!("{{\"session_token\":\"{sid}\"}}")
			}
			// timeline: 200, JSON, ids as decimal strings in order, no-store.
			&& {
				let ids: Vec<PostId> = timeline.iter().map(|v| PostId(*v)).collect();
				let r = outcome_to_res(Outcome::ReturnedTimeline(ids));
				let expected = timeline
					.iter()
					.map(|v| format!("\"{v}\""))
					.collect::<Vec<String>>()
					.join(",");
				well_formed(&r, Status::Ok, true, true)
					&& body(&r) == format!("{{\"timeline\":[{expected}]}}")
			}
			// tweet: 200 JSON with the fields, likes as a number, replies and
			// parent as ids (parent null without one), no-store. serde_json
			// sorts the keys, so the expected body is built the same way.
			&& {
				let replies: Vec<PostId> = timeline.iter().map(|v| PostId(*v)).collect();
				let parent = if parent_seed.is_multiple_of(2) {
					Some(PostId(parent_seed))
				} else {
					None
				};
				let r = outcome_to_res(Outcome::ReturnedPost {
					author: user.clone(),
					text: text.clone(),
					likes: likes as usize,
					replies,
					parent,
				});
				let expected = serde_json::json!({
					"likes": likes,
					"parent": parent.map(|p| Value::String(p.to_string())).unwrap_or(Value::Null),
					"replies": timeline.iter().map(|v| v.to_string()).collect::<Vec<String>>(),
					"text": text,
					"username": user,
				});
				let expected_text = expected.to_string();
				well_formed(&r, Status::Ok, true, true) && body(&r) == expected_text
			}
	}
}
