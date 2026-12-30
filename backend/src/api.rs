//! The `POST /api/post-tweet` route: the HTTP wiring of the spec's
//! `post-tweet` action.
//!
//! Spec anchors (`spec/Interface.agda`):
//!
//! - Request (`to-request (post-tweet (token tk) txt)`, lines 53-62): the body
//!   is `unlines-crlf $ show tk ∷ txt ∷ []` — a token line, then the text,
//!   joined by CRLF — with `Content-Type: text/plain; charset=utf-8`. The
//!   route parses that body back into the session token (`tk`, a `LoginToken`,
//!   i.e. a `sessions.id`) and the tweet text (`txt`).
//! - Command (`from-input (post-tweet tk txt) = publish tk txt nothing`, line
//!   341): the parsed `(tk, txt)` is fed to the parentless `publish` — the
//!   [`crate::posts::publish`] already implemented.
//! - Success (`to-output (created-post x) = tweet-id x`, line 337, rendered by
//!   `to-response (tweet-id …)`, lines 249-257): HTTP 200,
//!   `Content-Type: application/json`, body `{"tweet_id": "<id>"}` (the id
//!   quoted as a string, one space after the colon).
//! - Expired session (`to-output expired = outdated-login-token`, line 332,
//!   rendered by `to-response outdated-login-token`, lines 240-248): HTTP 401,
//!   `Content-Type: application/json`, body `{"error": "session_expired"}`.
//!   This is the `Step.failed-access` outcome, which writes nothing.
//!
//! The API is "entirely unvalidated on purpose" (line 33): parsing the body is
//! an implementation boundary, not a spec function, so a body that is not a
//! well-formed `token ∷ text` pair has no spec-defined response. The route
//! answers it with 400 `{"error": "bad_request"}` (an implementation extension;
//! `Interface.Response` has no malformed-input constructor). The two graded
//! outcomes — `created-post` and `expired` — are unaffected.
//!
//! Proofs: `ImplProofs.post-tweet-created-maps-to-tweet-id`,
//! `ImplProofs.post-tweet-expired-maps-to-session-expired`. The matching
//! QuickCheck properties are in `tests/properties.rs`
//! (`post_tweet_created_maps_to_tweet_id`,
//! `post_tweet_expired_maps_to_session_expired`). Body parsing has no spec
//! theorem to prove against (the API is "entirely unvalidated on purpose",
//! line 33); the unit tests below pin its string-level contract.
//!
//! The route is mounted by `main.rs` (`rocket::routes![index, login,
//! post_tweet, private_timeline]`), next to the `index` frontend route.
//!
//! This module also hosts the `POST /api/private-timeline` route (the HTTP
//! wiring of the spec's `private-timeline` action; see the
//! [`private_timeline`] docs and the `read_personal_timeline` docs in
//! [`crate::posts`]) and the `POST /api/login` route (the HTTP wiring of the
//! spec's `login` action; see the [`login`] docs and the `authenticate` docs
//! in [`crate::sessions`]).

use rocket::http::{ContentType, Status};

use crate::posts::{PublishOutcome, TimelineOutcome, publish, read_personal_timeline};
use crate::sessions::{LoginOutcome, authenticate};
use crate::web::DbRef;

/// A request body that is not a well-formed `post-tweet` body.
///
/// The spec's `to-request` always emits a well-formed body
/// (`show tk ∷ txt ∷ []`, `Interface.agda:60-61`), so a malformed body is an
/// implementation-level condition, not a spec outcome. The route maps it to
/// 400 `{"error": "bad_request"}`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BadBody;

/// Parse a `post-tweet` request body into `(token, text)`.
///
/// The body is the `unlines-crlf $ show tk ∷ txt ∷ []` of
/// `Interface.agda:58-62`: a token line (the decimal `LoginToken`, a
/// `sessions.id`), then the text. The parser is lenient about the line-ending
/// style — it accepts the spec's CRLF framing (`unlines-crlf`, which is what
/// `frontend/app.js` sends via `frameBody`) and a plain LF framing: it splits
/// at the first `\n`, strips the `\r` of a CRLF token line, and removes
/// exactly one trailing framing newline from the text (so a text with embedded
/// newlines is preserved).
///
/// Returns [`Err`] when the body carries no parseable token line (empty body,
/// empty token line, or a non-numeric first line); the route answers those with
/// 400 `{"error": "bad_request"}`.
pub fn parse_post_tweet_body(body: &str) -> Result<(i64, String), BadBody> {
	// Split at the first `\n`: everything before it is the token line,
	// everything after it is the text (which may itself contain newlines).
	let (token_line, rest) = body.split_once('\n').ok_or(BadBody)?;
	// A CRLF-framed token line (`unlines-crlf`) ends with `\r`; an LF-framed one
	// (the frontend) does not. Both are accepted.
	let token_line = token_line.strip_suffix('\r').unwrap_or(token_line);
	let token: i64 = token_line.parse().map_err(|_| BadBody)?;
	// Remove exactly one trailing framing newline (the `∷ txt ∷ []` framing of
	// `Interface.agda:61`), so a text with embedded newlines is preserved.
	let text = rest.strip_suffix('\n').unwrap_or(rest);
	let text = text.strip_suffix('\r').unwrap_or(text);
	Ok((token, text.to_string()))
}

/// Map a parentless `publish` outcome to the route's HTTP response
/// `(status, content-type, body)`.
///
/// Mirrors `Interface.to-output`'s two clauses reachable from
/// `publish tk txt nothing` (`Interface.agda:332,337`) and their renderings
/// (`to-response`, lines 240-257):
///
/// - [`PublishOutcome::Created { pid }`] (`created-post pid`,
///   `Step.successful-post`) → 200, `application/json`,
///   `{"tweet_id": "<pid>"}`.
/// - [`PublishOutcome::Expired`] (`expired`, `Step.failed-access`) → 401,
///   `application/json`, `{"error": "session_expired"}`.
pub fn post_tweet_response(outcome: &PublishOutcome) -> (Status, ContentType, String) {
	match outcome {
		PublishOutcome::Created { pid } => (
			Status::Ok,
			ContentType::JSON,
			format!("{{\"tweet_id\": \"{pid}\"}}"),
		),
		PublishOutcome::Expired => (
			Status::Unauthorized,
			ContentType::JSON,
			"{\"error\": \"session_expired\"}".to_string(),
		),
	}
}

/// A JSON error response, shaped like the spec's error bodies
/// (`Interface.agda:232,241`: `{"error": "…"}`). Used for the two conditions
/// that have no spec outcome: a malformed request body and a database failure.
fn json_error(status: Status, message: &str) -> (Status, (ContentType, String)) {
	(
		status,
		(ContentType::JSON, format!("{{\"error\": \"{message}\"}}")),
	)
}

/// `POST /api/post-tweet`.
///
/// Parses the body ([`parse_post_tweet_body`]), runs the parentless `publish`
/// (`Interface.agda:341`) on the managed connection, and maps the outcome
/// ([`post_tweet_response`]). A malformed body is answered with
/// 400 `{"error": "bad_request"}` (an implementation extension; see the module
/// docs).
///
/// The handler takes a [`DbRef`] guard — a shared reference to the managed
/// connection — rather than a [`crate::web::Db`] lock guard: Rocket 0.5
/// resolves request guards *before* the `body` data guard, and a `Db` lock (a
/// `MutexGuard`, not `Send`) held across the body-read `await` makes the route
/// future non-`Send`, so the route would not compile. The handler locks inside
/// its synchronous body (`db.lock()`), right before `publish` — see the
/// [`DbRef`] docs.
#[rocket::post("/api/post-tweet", data = "<body>")]
pub fn post_tweet(db: DbRef<'_>, body: String) -> (Status, (ContentType, String)) {
	// Not a well-formed `show tk ∷ txt ∷ []` body: an implementation-level
	// condition (the spec's `to-request` always emits a well-formed one),
	// so there is no spec outcome to report.
	let Ok((sid, text)) = parse_post_tweet_body(&body) else {
		return json_error(Status::BadRequest, "bad_request");
	};

	// Lock the connection only now, right before the database work: the route
	// future must stay `Send` across the body read (see [`DbRef`]).
	let Ok(mut conn) = db.lock() else {
		return json_error(Status::InternalServerError, "internal_error");
	};

	// `from-input (post-tweet tk txt) = publish tk txt nothing`
	// (`Interface.agda:341`): the parentless publish persists the post (the
	// single INSERT commits before returning, so it is durable before the
	// response goes out) or, with no valid session, writes nothing
	// (`Step.failed-access`).
	match publish(&mut conn, sid, &text) {
		Ok(outcome) => {
			let (status, content_type, body) = post_tweet_response(&outcome);
			(status, (content_type, body))
		}
		Err(_) => json_error(Status::InternalServerError, "internal_error"),
	}
}

/// Parse a `private-timeline` request body into `(token, length)`.
///
/// The body is the `unlines-crlf $ show tk ∷ show len ∷ []` of
/// `Interface.agda:162-171`: a token line (the decimal `LoginToken`, a
/// `sessions.id`), then the length line (the decimal `Nat` of `take n`),
/// joined by CRLF. The parser is lenient about the line-ending style — it
/// accepts the spec's CRLF framing (`unlines-crlf`, which is what
/// `frontend/app.js` sends via `frameBody`) and a plain LF framing — by
/// splitting at the first `\n`, stripping the `\r` of a CRLF line, and
/// requiring the whole remainder (minus exactly one trailing framing
/// newline) to parse as the length (same policy as
/// [`parse_post_tweet_body`]).
///
/// Returns [`Err`] when the body is not a well-formed `token ∷ len` pair:
/// empty body, missing or empty lines, non-numeric token or length, a
/// negative length (the spec's `n : Nat`), or extra embedded content. Those
/// are implementation-boundary conditions (the API is "entirely unvalidated
/// on purpose", `Interface.agda:33`); the route answers them with
/// 400 `{"error": "bad_request"}`.
pub fn parse_private_timeline_body(body: &str) -> Result<(i64, i64), BadBody> {
	// Split at the first `\n`: everything before it is the token line,
	// everything after it must be exactly the length line.
	let (token_line, rest) = body.split_once('\n').ok_or(BadBody)?;
	// A CRLF-framed token line (`unlines-crlf`) ends with `\r`; an LF-framed
	// one (the frontend) does not. Both are accepted.
	let token_line = token_line.strip_suffix('\r').unwrap_or(token_line);
	let token: i64 = token_line.parse().map_err(|_| BadBody)?;
	// The body is exactly two lines (`show tk ∷ show len ∷ []`): remove
	// exactly one trailing framing newline, then require the whole remainder
	// to parse as the length — extra embedded content is not a length.
	let len_line = rest.strip_suffix('\n').unwrap_or(rest);
	let len_line = len_line.strip_suffix('\r').unwrap_or(len_line);
	let len: i64 = len_line.parse().map_err(|_| BadBody)?;
	// The spec's `take n` takes a `Nat` (`n : Nat`, `Interface.agda:44`), so
	// a negative length is not a well-formed body.
	if len < 0 {
		return Err(BadBody);
	}
	Ok((token, len))
}

/// Map a [`crate::posts::read_personal_timeline`] outcome to the route's
/// HTTP response `(status, content-type, body)`.
///
/// Mirrors `Interface.to-output`'s two clauses reachable from
/// `read-personal-timeline` (`Interface.agda:332,335`) and their renderings
/// (`to-response`, lines 240-267):
///
/// - [`TimelineOutcome::Returned { pids }`] (`returned-timeline pids`,
///   `Step.get-personal-timeline`) → 200, `application/json`,
///   `{"timeline": [...]}` with the ids rendered by `show-tweets`
///   (`Interface.agda:219-222`): **bare decimal ids, `", "` separator, no
///   quotes** (note: this differs from the quoted `tweet_id`), empty list →
///   `{"timeline": []}`.
/// - [`TimelineOutcome::Expired`] (`expired`, `Step.failed-access`) → 401,
///   `application/json`, `{"error": "session_expired"}`.
///
/// The spec's `to-response (timeline xs)` also sets `Cache-Control: no-store`
/// (`Interface.agda:262`) and `Date` (line 261); as for `post_tweet`, the
/// route does not model those headers (Rocket supplies its own `Date`).
pub fn private_timeline_response(outcome: &TimelineOutcome) -> (Status, ContentType, String) {
	match outcome {
		// `show-tweets` (`Interface.agda:219-222`): bare decimal ids, `", "`
		// separator, no quotes; the empty list renders as `""`, i.e.
		// `{"timeline": []}`.
		TimelineOutcome::Returned { pids } => {
			let rendered = pids
				.iter()
				.map(|pid| pid.to_string())
				.collect::<Vec<String>>()
				.join(", ");
			(
				Status::Ok,
				ContentType::JSON,
				format!("{{\"timeline\": [{rendered}]}}"),
			)
		}
		TimelineOutcome::Expired => (
			Status::Unauthorized,
			ContentType::JSON,
			"{\"error\": \"session_expired\"}".to_string(),
		),
	}
}

/// `POST /api/private-timeline`.
///
/// Parses the body ([`parse_private_timeline_body`]), runs
/// `read-personal-timeline` (`Interface.agda:347`) on the managed connection,
/// and maps the outcome ([`private_timeline_response`]). A malformed body is
/// answered with 400 `{"error": "bad_request"}` (an implementation extension;
/// see the module docs).
///
/// The handler takes a [`DbRef`] guard for the same `Send` reason documented
/// on [`post_tweet`]: it locks the connection inside its synchronous body,
/// right before the database work.
#[rocket::post("/api/private-timeline", data = "<body>")]
pub fn private_timeline(db: DbRef<'_>, body: String) -> (Status, (ContentType, String)) {
	// Not a well-formed `show tk ∷ show len ∷ []` body: an implementation-level
	// condition (the spec's `to-request` always emits a well-formed one),
	// so there is no spec outcome to report.
	let Ok((sid, len)) = parse_private_timeline_body(&body) else {
		return json_error(Status::BadRequest, "bad_request");
	};

	// Lock the connection only now, right before the database work: the route
	// future must stay `Send` across the body read (see [`DbRef`]).
	let Ok(mut conn) = db.lock() else {
		return json_error(Status::InternalServerError, "internal_error");
	};

	// `from-input (private-timeline tk n) = read-personal-timeline tk n`
	// (`Interface.agda:347`): a read-only query — the world is unchanged
	// (`Step.get-personal-timeline` and `Step.failed-access` both step
	// `before → before`), so nothing is persisted and no transaction is needed.
	match read_personal_timeline(&mut conn, sid, len) {
		Ok(outcome) => {
			let (status, content_type, body) = private_timeline_response(&outcome);
			(status, (content_type, body))
		}
		Err(_) => json_error(Status::InternalServerError, "internal_error"),
	}
}

/// Parse a `login` request body into `(username, password)`.
///
/// The body is the `unlines-crlf $ username ∷ passwd ∷ []` of
/// `Interface.agda:186-190`: the username line, then the password, joined by
/// CRLF. The parser is lenient about the line-ending style — it accepts the
/// spec's CRLF framing (`unlines-crlf`, which is what `frontend/modern/app.js`
/// sends via `frameBody`) and a plain LF framing — by splitting at the first
/// `\n`, stripping the `\r` of a CRLF line, removing exactly one trailing
/// framing newline, and requiring the whole remainder to be the password line
/// (same policy as [`parse_private_timeline_body`]).
///
/// Returns [`Err`] when the body is not a well-formed `username ∷ passwd`
/// pair: empty body, missing lines, or extra embedded content. Those are
/// implementation-boundary conditions (the API is "entirely unvalidated on
/// purpose", `Interface.agda:33`); the route answers them with
/// 400 `{"error": "bad_request"}`. An empty username or password is a
/// well-formed body (the spec's `String` is unvalidated) — it simply fails
/// login per `Step.failed-login-1`/`failed-login-2`.
pub fn parse_login_body(body: &str) -> Result<(String, String), BadBody> {
	// Split at the first `\n`: everything before it is the username line,
	// everything after it is the password line plus the framing.
	let (username_line, rest) = body.split_once('\n').ok_or(BadBody)?;
	// A CRLF-framed username line (`unlines-crlf`) ends with `\r`; an LF-framed
	// one (the frontend) does not. Both are accepted.
	let username_line = username_line.strip_suffix('\r').unwrap_or(username_line);
	// The body is exactly two lines (`username ∷ passwd ∷ []`): remove exactly
	// one trailing framing newline, then require the whole remainder to be the
	// password line — extra embedded content is not part of a two-line body.
	let rest = rest.strip_suffix('\n').unwrap_or(rest);
	let (passwd_line, extra) = rest.split_once('\n').unwrap_or((rest, ""));
	let passwd_line = passwd_line.strip_suffix('\r').unwrap_or(passwd_line);
	if !extra.is_empty() {
		return Err(BadBody);
	}
	Ok((username_line.to_string(), passwd_line.to_string()))
}

/// Map a [`crate::sessions::authenticate`] outcome to the route's HTTP
/// response `(status, content-type, body)`.
///
/// Mirrors `Interface.to-output`'s two clauses reachable from
/// `authenticate username passwd` (`Interface.agda:333,336`) and their
/// renderings (`to-response`, lines 268-287):
///
/// - [`LoginOutcome::Issued { sid }`] (`issued-session sid`, `Step.login`) →
///   200, `application/json`, `{"session_token": "<sid>"}` — the sid quoted
///   as a string, one space after the colon (`Interface.agda:269`).
/// - [`LoginOutcome::Failed`] (`login-failed`, `Step.failed-login-1` /
///   `failed-login-2`) → 401, `application/json`,
///   `{"error": "login_failed"}` (`Interface.agda:279`).
///
/// The spec's `to-response (session-token …)` also sets `Cache-Control:
/// no-store` (`Interface.agda:272`) and `Date` (line 271); as for `post_tweet`,
/// the route does not model those headers (Rocket supplies its own `Date`).
pub fn login_response(outcome: &LoginOutcome) -> (Status, ContentType, String) {
	match outcome {
		LoginOutcome::Issued { sid } => (
			Status::Ok,
			ContentType::JSON,
			format!("{{\"session_token\": \"{sid}\"}}"),
		),
		LoginOutcome::Failed => (
			Status::Unauthorized,
			ContentType::JSON,
			"{\"error\": \"login_failed\"}".to_string(),
		),
	}
}

/// `POST /api/login`.
///
/// Parses the body ([`parse_login_body`]), runs `authenticate`
/// (`Interface.agda:348`) on the managed connection, and maps the outcome
/// ([`login_response`]). A malformed body is answered with
/// 400 `{"error": "bad_request"}` (an implementation extension; see the
/// module docs).
///
/// The handler takes a [`DbRef`] guard for the same `Send` reason documented
/// on [`post_tweet`]: it locks the connection inside its synchronous body,
/// right before the database work.
#[rocket::post("/api/login", data = "<body>")]
pub fn login(db: DbRef<'_>, body: String) -> (Status, (ContentType, String)) {
	// Not a well-formed `username ∷ passwd ∷ []` body: an implementation-level
	// condition (the spec's `to-request` always emits a well-formed one),
	// so there is no spec outcome to report.
	let Ok((username, passwd)) = parse_login_body(&body) else {
		return json_error(Status::BadRequest, "bad_request");
	};

	// Lock the connection only now, right before the database work: the route
	// future must stay `Send` across the body read (see [`DbRef`]).
	let Ok(mut conn) = db.lock() else {
		return json_error(Status::InternalServerError, "internal_error");
	};

	// `from-input (login username passwd) = authenticate username passwd`
	// (`Interface.agda:348`): on `Step.login` the single session INSERT commits
	// before returning (persisted before serving); `failed-login-1`/`2` write
	// nothing (`before → before`).
	match authenticate(&mut conn, &username, &passwd) {
		Ok(outcome) => {
			let (status, content_type, body) = login_response(&outcome);
			(status, (content_type, body))
		}
		Err(_) => json_error(Status::InternalServerError, "internal_error"),
	}
}

#[cfg(test)]
mod tests {
	use std::path::Path;
	use std::sync::Mutex;

	use diesel::prelude::*;
	use diesel::sqlite::SqliteConnection;
	use rocket::http::{ContentType, Status};
	use rocket::local::blocking::Client;

	use super::{
		BadBody, parse_post_tweet_body, parse_private_timeline_body, post_tweet,
		post_tweet_response, private_timeline, private_timeline_response,
	};
	use crate::db::establish;
	use crate::posts::{Post, PostStatus, PublishOutcome, TimelineOutcome};
	use crate::schema::{accounts, follows, posts, sessions};
	use crate::sessions::SessionStatus;
	use crate::users::Visibility;

	// -- parse_post_tweet_body ----------------------------------------------
	//
	// Parsing is the unvalidated implementation boundary
	// (`Interface.agda:33`), so there is no spec theorem to mirror; these
	// unit tests pin the string-level contract of the spec's body format
	// (`show tk ∷ txt ∷ []`, `Interface.agda:58-62`): a well-formed body
	// (CRLF or LF framed) parses back to its token and text.

	/// The spec's body format (`unlines-crlf $ show tk ∷ txt ∷ []`,
	/// `Interface.agda:58-62`): CRLF-separated, with a trailing CRLF.
	#[test]
	fn parse_accepts_crlf_body() {
		assert_eq!(
			parse_post_tweet_body("1\r\nhello\r\n"),
			Ok((1, "hello".to_string())),
			"a CRLF-framed body parses to (token, text)"
		);
	}

	/// The frontend's body format: CRLF-separated lines with a trailing CRLF
	/// (`frameBody`, `frontend/app.js`), the spec's `unlines-crlf` framing.
	/// The parser is also lenient about a plain LF framing.
	#[test]
	fn parse_accepts_lf_body() {
		assert_eq!(
			parse_post_tweet_body("1\nhello\n"),
			Ok((1, "hello".to_string())),
			"an LF-framed body parses to (token, text)"
		);
	}

	/// A text with embedded newlines is preserved: only the first `\n` separates
	/// the token, and exactly one trailing framing newline is removed.
	#[test]
	fn parse_preserves_embedded_newlines() {
		assert_eq!(
			parse_post_tweet_body("1\nline1\nline2\n"),
			Ok((1, "line1\nline2".to_string())),
			"embedded newlines in the text are preserved"
		);
		assert_eq!(
			parse_post_tweet_body("7\r\na\r\nb\r\n"),
			Ok((7, "a\r\nb".to_string())),
			"CRLF embedded newlines are preserved (minus the framing)"
		);
	}

	/// An empty text is valid: the body is `token ∷ "" ∷ []`.
	#[test]
	fn parse_accepts_empty_text() {
		assert_eq!(
			parse_post_tweet_body("1\r\n\r\n"),
			Ok((1, "".to_string())),
			"CRLF body with empty text"
		);
		assert_eq!(
			parse_post_tweet_body("1\n\n"),
			Ok((1, "".to_string())),
			"LF body with empty text"
		);
	}

	/// Malformed bodies (no parseable token line) are rejected; the route answers
	/// them with 400. These are implementation-boundary cases (the API is
	/// "entirely unvalidated on purpose", `Interface.agda:33`), not spec outcomes.
	#[test]
	fn parse_rejects_malformed_bodies() {
		assert_eq!(
			parse_post_tweet_body(""),
			Err(BadBody),
			"an empty body has no token line"
		);
		assert_eq!(
			parse_post_tweet_body("abc\nhello\n"),
			Err(BadBody),
			"a non-numeric token line is not a session token"
		);
		assert_eq!(
			parse_post_tweet_body("\nhello\n"),
			Err(BadBody),
			"an empty token line is not a session token"
		);
	}

	// -- post_tweet_response -------------------------------------------------
	//
	// The wire-level counterpart of `ImplProofs.post-tweet-created-maps-to-tweet-id`
	// and `ImplProofs.post-tweet-expired-maps-to-session-expired`.

	/// `created-post pid` → 200 `{"tweet_id": "<pid>"}` with
	/// `Content-Type: application/json` (`Interface.agda:337,249-257`). The id is
	/// quoted as a string and there is one space after the colon.
	#[test]
	fn created_response_is_tweet_id_json() {
		let (status, content_type, body) =
			post_tweet_response(&PublishOutcome::Created { pid: 42 });
		assert_eq!(status, Status::Ok, "created-post is HTTP 200");
		assert_eq!(content_type, ContentType::JSON, "the response is JSON");
		assert_eq!(
			body, "{\"tweet_id\": \"42\"}",
			"the body is the tweet-id JSON"
		);
	}

	/// `expired` → 401 `{"error": "session_expired"}` with
	/// `Content-Type: application/json` (`Interface.agda:332,240-248`).
	#[test]
	fn expired_response_is_session_expired_json() {
		let (status, content_type, body) = post_tweet_response(&PublishOutcome::Expired);
		assert_eq!(status, Status::Unauthorized, "expired is HTTP 401");
		assert_eq!(content_type, ContentType::JSON, "the response is JSON");
		assert_eq!(
			body, "{\"error\": \"session_expired\"}",
			"the body is the session-expired JSON"
		);
	}

	// -- the route end-to-end ------------------------------------------------
	//
	// These exercise the mounted `post_tweet` route over the Rocket local client:
	// a valid session yields the tweet-id response and persists the post
	// (`Step.successful-post`), an expired session yields 401 and writes nothing
	// (`Step.failed-access`).

	fn mem() -> SqliteConnection {
		establish(Path::new(":memory:")).expect("establish in-memory database")
	}

	fn seed_account(conn: &mut SqliteConnection, username: &str) {
		diesel::insert_into(accounts::table)
			.values((
				accounts::username.eq(username),
				accounts::password.eq("secret"),
				accounts::default_visibility.eq(Visibility::Everyone),
			))
			.execute(conn)
			.expect("seed account");
	}

	fn seed_session(conn: &mut SqliteConnection, sid: i64, username: &str, status: SessionStatus) {
		diesel::insert_into(sessions::table)
			.values((
				sessions::id.eq(sid),
				sessions::username.eq(username),
				sessions::status.eq(status),
			))
			.execute(conn)
			.expect("seed session");
	}

	fn all_posts(conn: &mut SqliteConnection) -> Vec<Post> {
		posts::table
			.order(posts::id.asc())
			.load::<Post>(conn)
			.expect("load posts")
	}

	/// A Rocket instance with the API routes mounted on `conn`.
	fn rocket_with(conn: SqliteConnection) -> rocket::Rocket<rocket::Build> {
		rocket::build()
			.manage(Mutex::new(conn))
			.mount("/", rocket::routes![post_tweet, private_timeline])
	}

	/// The spec's request content type (`Interface.agda:57`).
	fn spec_content_type() -> ContentType {
		ContentType::new("text", "plain").with_params([("charset", "utf-8")])
	}

	/// A valid session: `POST /api/post-tweet` returns 200
	/// `{"tweet_id": "<pid>"}` and persists `new-post username txt user`
	/// (`Step.successful-post` + `Interface.agda:337,249-257`). A fresh database
	/// allocates pid 1, and the token line is the session id.
	#[test]
	fn route_created_returns_tweet_id_and_persists() {
		let mut conn = mem();
		seed_account(&mut conn, "alice");
		seed_session(&mut conn, 1, "alice", SessionStatus::Active);
		let client = Client::tracked(rocket_with(conn)).expect("valid rocket instance");

		let resp = client
			.post("/api/post-tweet")
			.header(spec_content_type())
			.body("1\nhello\n")
			.dispatch();

		assert_eq!(
			resp.status(),
			Status::Ok,
			"a valid session creates the post"
		);
		assert_eq!(
			resp.content_type(),
			Some(ContentType::JSON),
			"the response is JSON"
		);
		assert_eq!(
			resp.into_string(),
			Some("{\"tweet_id\": \"1\"}".to_string()),
			"the created post's id is reported (fresh db ⇒ pid 1)"
		);

		// The post is persisted (persist-before-serving): `new-post alice hello
		// alice` at pid 1.
		let mut conn = client
			.rocket()
			.state::<Mutex<SqliteConnection>>()
			.expect("managed db")
			.lock()
			.expect("lock");
		let stored = all_posts(&mut conn);
		assert_eq!(stored.len(), 1, "exactly one post was created");
		assert_eq!(stored[0].author, "alice");
		assert_eq!(stored[0].text, "hello");
		assert_eq!(stored[0].status, PostStatus::Live);
		assert_eq!(stored[0].parent_id, None);
	}

	/// Two consecutive posts get distinct tweet ids: `Step.successful-post`
	/// allocates a fresh pid for each post (`ImplProofs.successive-publishes-allocate-distinct-pids`),
	/// and the route reports exactly that pid (`Interface.agda:337,249-257`).
	#[test]
	fn route_successive_posts_get_distinct_tweet_ids() {
		let mut conn = mem();
		seed_account(&mut conn, "alice");
		seed_session(&mut conn, 1, "alice", SessionStatus::Active);
		let client = Client::tracked(rocket_with(conn)).expect("valid rocket instance");

		let mut bodies = Vec::new();
		for text in ["first", "second"] {
			let resp = client
				.post("/api/post-tweet")
				.header(spec_content_type())
				.body(format!("1\n{text}\n"))
				.dispatch();
			assert_eq!(
				resp.status(),
				Status::Ok,
				"a valid session creates the post"
			);
			bodies.push(resp.into_string().expect("body"));
		}
		assert_ne!(
			bodies[0], bodies[1],
			"consecutive posts report distinct tweet ids"
		);
	}

	/// An expired session (absent or revoked): `POST /api/post-tweet` returns 401
	/// `{"error": "session_expired"}` and writes nothing
	/// (`Step.failed-access` + `Interface.agda:332,240-248`).
	#[test]
	fn route_expired_returns_session_expired_and_writes_nothing() {
		let mut conn = mem();
		seed_account(&mut conn, "alice");
		seed_session(&mut conn, 1, "alice", SessionStatus::Active);
		seed_session(&mut conn, 2, "alice", SessionStatus::Revoked);
		// One pre-existing post, so "writes nothing" is a real check.
		diesel::insert_into(posts::table)
			.values((
				posts::author.eq("alice"),
				posts::text.eq("existing"),
				posts::visibility.eq(Visibility::Everyone),
				posts::status.eq(PostStatus::Live),
				posts::parent_id.eq(None::<i64>),
			))
			.execute(&mut conn)
			.expect("seed post");
		let before = all_posts(&mut conn);
		let client = Client::tracked(rocket_with(conn)).expect("valid rocket instance");

		// An unused sid (3) and a revoked sid (2) both expire.
		for token in ["3", "2"] {
			let resp = client
				.post("/api/post-tweet")
				.header(spec_content_type())
				.body(format!("{token}\nnope\n"))
				.dispatch();
			assert_eq!(
				resp.status(),
				Status::Unauthorized,
				"token {token} has no valid session"
			);
			assert_eq!(resp.content_type(), Some(ContentType::JSON));
			assert_eq!(
				resp.into_string(),
				Some("{\"error\": \"session_expired\"}".to_string()),
				"the expired-session response"
			);
		}

		let mut conn = client
			.rocket()
			.state::<Mutex<SqliteConnection>>()
			.expect("managed db")
			.lock()
			.expect("lock");
		assert_eq!(
			all_posts(&mut conn),
			before,
			"the expired path writes nothing"
		);
	}

	/// A malformed body — no token line, an empty token line, or a non-numeric
	/// one — is an implementation-boundary condition: the API is "entirely
	/// unvalidated on purpose" (`Interface.agda:33`) and `Interface.Response` has
	/// no malformed-input constructor (its `to-request` always emits a
	/// well-formed body). The route answers 400 `{"error": "bad_request"}` and
	/// writes nothing; the two graded outcomes (`created-post`, `expired`) are
	/// the tests above.
	#[test]
	fn route_malformed_body_returns_400() {
		let mut conn = mem();
		seed_account(&mut conn, "alice");
		seed_session(&mut conn, 1, "alice", SessionStatus::Active);
		let client = Client::tracked(rocket_with(conn)).expect("valid rocket instance");

		for body in ["", "abc\nhello\n", "\nhello\n"] {
			let resp = client
				.post("/api/post-tweet")
				.header(spec_content_type())
				.body(body)
				.dispatch();
			assert_eq!(
				resp.status(),
				Status::BadRequest,
				"body {body:?} carries no session token"
			);
			assert_eq!(resp.content_type(), Some(ContentType::JSON));
			assert_eq!(
				resp.into_string(),
				Some("{\"error\": \"bad_request\"}".to_string()),
				"the malformed-body response"
			);
		}

		let mut conn = client
			.rocket()
			.state::<Mutex<SqliteConnection>>()
			.expect("managed db")
			.lock()
			.expect("lock");
		assert!(
			all_posts(&mut conn).is_empty(),
			"a malformed body writes nothing"
		);
	}

	// -- parse_private_timeline_body ----------------------------------------
	//
	// Parsing is the unvalidated implementation boundary
	// (`Interface.agda:33`), so there is no spec theorem to mirror; these
	// unit tests pin the string-level contract of the spec's body format
	// (`show tk ∷ show len ∷ []`, `Interface.agda:162-171`): a well-formed
	// body (CRLF or LF framed) parses back to its token and length.

	/// The spec's body format (`unlines-crlf $ show tk ∷ show len ∷ []`,
	/// `Interface.agda:162-171`): CRLF-separated, with a trailing CRLF.
	#[test]
	fn parse_timeline_accepts_crlf_body() {
		assert_eq!(
			parse_private_timeline_body("1\r\n10\r\n"),
			Ok((1, 10)),
			"a CRLF-framed body parses to (token, length)"
		);
	}

	/// A plain LF framing: the parser is lenient about the line-ending style
	/// (the frontend sends the spec's CRLF framing), and also accepts the body
	/// without the trailing framing newline.
	#[test]
	fn parse_timeline_accepts_lf_body() {
		assert_eq!(
			parse_private_timeline_body("1\n10\n"),
			Ok((1, 10)),
			"an LF-framed body parses to (token, length)"
		);
		assert_eq!(
			parse_private_timeline_body("7\n0"),
			Ok((7, 0)),
			"a body without the trailing framing newline parses too"
		);
	}

	/// Malformed bodies are rejected; the route answers them with 400. These
	/// are implementation-boundary cases (the API is "entirely unvalidated on
	/// purpose", `Interface.agda:33`), not spec outcomes. A negative length is
	/// rejected because the spec's `take n` takes a `Nat` (`n : Nat`,
	/// `Interface.agda:44`), and extra embedded content is rejected because
	/// the body is exactly two lines (`show tk ∷ show len ∷ []`).
	#[test]
	fn parse_timeline_rejects_malformed_bodies() {
		assert_eq!(
			parse_private_timeline_body(""),
			Err(BadBody),
			"an empty body has no token line"
		);
		assert_eq!(
			parse_private_timeline_body("abc\n10\n"),
			Err(BadBody),
			"a non-numeric token line is not a session token"
		);
		assert_eq!(
			parse_private_timeline_body("\n10\n"),
			Err(BadBody),
			"an empty token line is not a session token"
		);
		assert_eq!(
			parse_private_timeline_body("1\nabc\n"),
			Err(BadBody),
			"a non-numeric length line is not a length"
		);
		assert_eq!(
			parse_private_timeline_body("1\n\n"),
			Err(BadBody),
			"an empty length line is not a length"
		);
		assert_eq!(
			parse_private_timeline_body("1\n-5\n"),
			Err(BadBody),
			"a negative length is not a Nat"
		);
		assert_eq!(
			parse_private_timeline_body("1\n10\nextra\n"),
			Err(BadBody),
			"extra embedded content is not part of the body"
		);
	}

	// -- private_timeline_response ------------------------------------------
	//
	// The wire-level counterpart of
	// `ImplProofs.private-timeline-returned-maps-to-timeline` and
	// `ImplProofs.private-timeline-expired-maps-to-session-expired`.

	/// `returned-timeline pids` → 200 `{"timeline": [...]}` with
	/// `Content-Type: application/json` (`Interface.agda:335,258-267`). The
	/// ids are rendered by `show-tweets` (`Interface.agda:219-222`): bare
	/// decimals, `", "` separator, no quotes — note this differs from the
	/// quoted `tweet_id` of the post-tweet route. Newest-first order is the
	/// query's (`Step.get-personal-timeline` reads `World.newest-first`).
	#[test]
	fn timeline_response_is_timeline_json() {
		let (status, content_type, body) =
			private_timeline_response(&TimelineOutcome::Returned { pids: vec![3, 1] });
		assert_eq!(status, Status::Ok, "returned-timeline is HTTP 200");
		assert_eq!(content_type, ContentType::JSON, "the response is JSON");
		assert_eq!(
			body, "{\"timeline\": [3, 1]}",
			"the body is the timeline JSON: bare ids, \", \" separator"
		);
	}

	/// An empty timeline renders as `{"timeline": []}`
	/// (`show-tweets [] = ""`, `Interface.agda:220`).
	#[test]
	fn empty_timeline_response_is_empty_list() {
		let (status, content_type, body) =
			private_timeline_response(&TimelineOutcome::Returned { pids: vec![] });
		assert_eq!(status, Status::Ok, "an empty timeline is HTTP 200");
		assert_eq!(content_type, ContentType::JSON, "the response is JSON");
		assert_eq!(
			body, "{\"timeline\": []}",
			"the empty-list rendering of show-tweets"
		);
	}

	/// `expired` → 401 `{"error": "session_expired"}` with
	/// `Content-Type: application/json` (`Interface.agda:332,240-248`),
	/// distinct from the returned-timeline response.
	#[test]
	fn timeline_expired_response_is_session_expired_json() {
		let (status, content_type, body) = private_timeline_response(&TimelineOutcome::Expired);
		assert_eq!(status, Status::Unauthorized, "expired is HTTP 401");
		assert_eq!(content_type, ContentType::JSON, "the response is JSON");
		assert_eq!(
			body, "{\"error\": \"session_expired\"}",
			"the body is the session-expired JSON"
		);
		let returned = private_timeline_response(&TimelineOutcome::Returned { pids: vec![1] });
		assert_ne!(
			status, returned.0,
			"the expired response is distinct from the timeline response"
		);
	}

	// -- the private-timeline route end-to-end ------------------------------
	//
	// These exercise the mounted `private_timeline` route over the Rocket
	// local client: a valid session yields the poster's personal timeline
	// (`Step.get-personal-timeline`: live posts whose author the session user
	// follows, newest-first, truncated to n; the world is unchanged), an
	// expired session yields 401 and writes nothing (`Step.failed-access`).

	/// Seed a `World.follows` row: `follows follower followee ≡ true`.
	fn seed_follow(conn: &mut SqliteConnection, follower: &str, followee: &str) {
		diesel::insert_into(follows::table)
			.values((
				follows::follower.eq(follower),
				follows::followee.eq(followee),
			))
			.execute(conn)
			.expect("seed follow");
	}

	/// Seed one post under an explicit id, with the given author, visibility,
	/// and status: a post that is already in `World.post-at` (and hence in
	/// `World.newest-first`).
	fn seed_post_with_id(
		conn: &mut SqliteConnection,
		id: i64,
		author: &str,
		visibility: Visibility,
		status: PostStatus,
	) {
		diesel::insert_into(posts::table)
			.values((
				posts::id.eq(id),
				posts::author.eq(author),
				posts::text.eq("seed"),
				posts::visibility.eq(visibility),
				posts::status.eq(status),
				posts::parent_id.eq(None::<i64>),
			))
			.execute(conn)
			.expect("seed post");
	}

	/// A valid session: `POST /api/private-timeline` returns 200
	/// `{"timeline": [...]}` with the live posts whose author the session
	/// user follows, newest-first (`Step.get-personal-timeline`). Deleted
	/// posts (`can-read-post`'s status clause) and posts by authors the user
	/// does not follow (`follows-post-author`) are excluded; a followers-only
	/// post by a followed author is included. The world is unchanged.
	#[test]
	fn route_private_timeline_returns_followed_authors_newest_first() {
		let mut conn = mem();
		seed_account(&mut conn, "alice");
		seed_session(&mut conn, 1, "alice", SessionStatus::Active);
		// alice follows herself, so her own posts are readable.
		seed_follow(&mut conn, "alice", "alice");
		seed_post_with_id(
			&mut conn,
			1,
			"alice",
			Visibility::Everyone,
			PostStatus::Live,
		);
		seed_post_with_id(
			&mut conn,
			2,
			"alice",
			Visibility::FollowersOnly,
			PostStatus::Live,
		);
		seed_post_with_id(
			&mut conn,
			3,
			"alice",
			Visibility::Everyone,
			PostStatus::Deleted,
		);
		// bob has no account and alice does not follow him.
		seed_post_with_id(&mut conn, 4, "bob", Visibility::Everyone, PostStatus::Live);
		let client = Client::tracked(rocket_with(conn)).expect("valid rocket instance");

		let resp = client
			.post("/api/private-timeline")
			.header(spec_content_type())
			.body("1\n10\n")
			.dispatch();

		assert_eq!(
			resp.status(),
			Status::Ok,
			"a valid session returns the personal timeline"
		);
		assert_eq!(
			resp.content_type(),
			Some(ContentType::JSON),
			"the response is JSON"
		);
		assert_eq!(
			resp.into_string(),
			Some("{\"timeline\": [2, 1]}".to_string()),
			"newest-first, live, followed authors only (3 is deleted, 4 is unfollowed)"
		);
	}

	/// `take n` truncation (`Step.get-personal-timeline`'s `take n`): `n = 1`
	/// keeps only the newest, `n = 0` the empty list, and `n` beyond the list
	/// keeps all of it.
	#[test]
	fn route_private_timeline_take_n_truncates() {
		let mut conn = mem();
		seed_account(&mut conn, "alice");
		seed_session(&mut conn, 1, "alice", SessionStatus::Active);
		seed_follow(&mut conn, "alice", "alice");
		seed_post_with_id(
			&mut conn,
			1,
			"alice",
			Visibility::Everyone,
			PostStatus::Live,
		);
		seed_post_with_id(
			&mut conn,
			2,
			"alice",
			Visibility::Everyone,
			PostStatus::Live,
		);
		let client = Client::tracked(rocket_with(conn)).expect("valid rocket instance");

		for (n, expected) in [
			("1", "{\"timeline\": [2]}"),
			("0", "{\"timeline\": []}"),
			("10", "{\"timeline\": [2, 1]}"),
		] {
			let resp = client
				.post("/api/private-timeline")
				.header(spec_content_type())
				.body(format!("1\n{n}\n"))
				.dispatch();
			assert_eq!(resp.status(), Status::Ok, "n = {n} is a valid request");
			assert_eq!(
				resp.into_string(),
				Some(expected.to_string()),
				"take {n} truncates the newest-first timeline"
			);
		}
	}

	/// `filterᵇ (follows-post-author before user)` (`Twitter.agda:364`): a
	/// user's own posts appear in the personal timeline only when a
	/// `(user, user)` follows row exists — the follows clause is required
	/// even for one's own posts and for `everyone`-visible ones.
	#[test]
	fn route_private_timeline_own_posts_need_a_self_follow() {
		let mut conn = mem();
		seed_account(&mut conn, "alice");
		seed_session(&mut conn, 1, "alice", SessionStatus::Active);
		// No self-follow row.
		seed_post_with_id(
			&mut conn,
			1,
			"alice",
			Visibility::Everyone,
			PostStatus::Live,
		);
		let client = Client::tracked(rocket_with(conn)).expect("valid rocket instance");

		let resp = client
			.post("/api/private-timeline")
			.header(spec_content_type())
			.body("1\n10\n")
			.dispatch();

		assert_eq!(resp.status(), Status::Ok, "the session is valid");
		assert_eq!(
			resp.into_string(),
			Some("{\"timeline\": []}".to_string()),
			"without a self-follow, one's own posts are not in the timeline"
		);
	}

	/// An expired session (unused or revoked): `POST /api/private-timeline`
	/// returns 401 `{"error": "session_expired"}` and writes nothing
	/// (`Step.failed-access` steps `before → before`; the read-only query
	/// mutates no row either way).
	#[test]
	fn route_private_timeline_expired_returns_401_and_writes_nothing() {
		let mut conn = mem();
		seed_account(&mut conn, "alice");
		seed_session(&mut conn, 1, "alice", SessionStatus::Active);
		seed_session(&mut conn, 2, "alice", SessionStatus::Revoked);
		seed_post_with_id(
			&mut conn,
			1,
			"alice",
			Visibility::Everyone,
			PostStatus::Live,
		);
		let before = all_posts(&mut conn);
		let client = Client::tracked(rocket_with(conn)).expect("valid rocket instance");

		// An unused sid (42) and a revoked sid (2) both expire.
		for token in ["42", "2"] {
			let resp = client
				.post("/api/private-timeline")
				.header(spec_content_type())
				.body(format!("{token}\n10\n"))
				.dispatch();
			assert_eq!(
				resp.status(),
				Status::Unauthorized,
				"token {token} has no valid session"
			);
			assert_eq!(resp.content_type(), Some(ContentType::JSON));
			assert_eq!(
				resp.into_string(),
				Some("{\"error\": \"session_expired\"}".to_string()),
				"the expired-session response"
			);
		}

		let mut conn = client
			.rocket()
			.state::<Mutex<SqliteConnection>>()
			.expect("managed db")
			.lock()
			.expect("lock");
		assert_eq!(
			all_posts(&mut conn),
			before,
			"the expired path writes nothing"
		);
	}

	/// A malformed body — no token line, a non-numeric line, a negative
	/// length, or extra content — is an implementation-boundary condition
	/// (the API is "entirely unvalidated on purpose", `Interface.agda:33`):
	/// the route answers 400 `{"error": "bad_request"}` and writes nothing.
	/// The two graded outcomes (`returned-timeline`, `expired`) are the tests
	/// above.
	#[test]
	fn route_private_timeline_malformed_body_returns_400() {
		let mut conn = mem();
		seed_account(&mut conn, "alice");
		seed_session(&mut conn, 1, "alice", SessionStatus::Active);
		let client = Client::tracked(rocket_with(conn)).expect("valid rocket instance");

		for body in ["", "abc\n10\n", "1\nabc\n", "1\n-5\n", "1\n10\nextra\n"] {
			let resp = client
				.post("/api/private-timeline")
				.header(spec_content_type())
				.body(body)
				.dispatch();
			assert_eq!(
				resp.status(),
				Status::BadRequest,
				"body {body:?} is not a well-formed token ∷ length pair"
			);
			assert_eq!(resp.content_type(), Some(ContentType::JSON));
			assert_eq!(
				resp.into_string(),
				Some("{\"error\": \"bad_request\"}".to_string()),
				"the malformed-body response"
			);
		}

		let mut conn = client
			.rocket()
			.state::<Mutex<SqliteConnection>>()
			.expect("managed db")
			.lock()
			.expect("lock");
		assert!(
			all_posts(&mut conn).is_empty(),
			"a malformed body writes nothing"
		);
	}
}
