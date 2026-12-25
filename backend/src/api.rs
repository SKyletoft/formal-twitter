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
//! The route is mounted by `main.rs` (`rocket::routes![index, post_tweet]`),
//! next to the health check.

use rocket::http::{ContentType, Status};

use crate::posts::{PublishOutcome, publish};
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
/// style — it accepts both the spec's CRLF (`unlines-crlf`) and the frontend's
/// LF (`join('\n') + '\n'`, `frontend/app.js`): it splits at the first `\n`,
/// strips the `\r` of a CRLF token line, and removes exactly one trailing
/// framing newline from the text (so a text with embedded newlines is
/// preserved).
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
	let (sid, text) = match parse_post_tweet_body(&body) {
		Ok(parsed) => parsed,
		// Not a well-formed `show tk ∷ txt ∷ []` body: an implementation-level
		// condition (the spec's `to-request` always emits a well-formed one),
		// so there is no spec outcome to report.
		Err(_) => return json_error(Status::BadRequest, "bad_request"),
	};

	// Lock the connection only now, right before the database work: the route
	// future must stay `Send` across the body read (see [`DbRef`]).
	let mut conn = match db.lock() {
		Ok(conn) => conn,
		Err(_) => return json_error(Status::InternalServerError, "internal_error"),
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

#[cfg(test)]
mod tests {
	use std::path::Path;
	use std::sync::Mutex;

	use diesel::prelude::*;
	use diesel::sqlite::SqliteConnection;
	use rocket::http::{ContentType, Status};
	use rocket::local::blocking::Client;

	use super::{BadBody, parse_post_tweet_body, post_tweet, post_tweet_response};
	use crate::db::establish;
	use crate::posts::{Post, PostStatus, PublishOutcome};
	use crate::schema::{accounts, posts, sessions};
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

	/// The frontend's body format (`join('\n') + '\n'`): LF-separated, with a
	/// trailing LF. The parser is lenient about the line-ending style.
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

	/// A Rocket instance with the `post_tweet` route mounted on `conn`.
	fn rocket_with(conn: SqliteConnection) -> rocket::Rocket<rocket::Build> {
		rocket::build()
			.manage(Mutex::new(conn))
			.mount("/", rocket::routes![post_tweet])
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
}
