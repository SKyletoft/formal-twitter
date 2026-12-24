//! The HTTP layer: Rocket wired to the parser ([`crate::request`]) and the
//! command type ([`crate::step`]).
//!
//! [`rocket`] builds a Rocket instance with one POST route per endpoint of
//! the spec's `Action` (the thirteen [`crate::request::Action`]
//! constructors). Each route's handler is [`dispatch`]: it rebuilds the raw
//! request text from the request parts (method, target, headers, body),
//! hands it to [`crate::request::parse_action`], and answers with the parsed
//! [`Command`] — the command the spec's `from-input` (`Interface.agda:346`)
//! assigns to that action — as JSON. A request that matches no route gets
//! the same 404 JSON the parser gives for [`ParseError::BadRoute`].
//!
//! One dispatch core behind the routes, not thirteen parsers: `request.rs`
//! stays the single source of truth, so route validation, `Content-Length`
//! checking and field decoding live in one place, and unknown routes
//! naturally yield [`ParseError::BadRoute`] instead of being split across
//! two route tables.
//!
//! Known semantic gap: Rocket's own HTTP parsing enforces `Content-Length`
//! and rejects malformed requests before the handler runs, so the parser's
//! transport-level rejections ([`ParseError::MissingContentLength`],
//! [`ParseError::TruncatedBody`], [`ParseError::BadContentLength`] and the
//! route/method mismatches) are unreachable over the wire; they stay
//! unit-tested at the parser level (`tests/request_parsing.rs`). The request
//! line's version token is likewise fixed to `HTTP/1.1`, the only one Rocket
//! serves.
//!
//! Executing the command against the database is out of scope: routes return
//! parsed commands only. The managed `Mutex<SqliteConnection>` (managed in
//! `main.rs`) is for the later execution task.
//!
//! The network property tests in `tests/server.rs` check the dispatch
//! identity — `POST to_request(a)` answers `Command::from(a)` — over the
//! wire; the matching lemmas are in `backend/ImplProofs.agda` section 10.

use rocket::data::{Data, ToByteUnit};
use rocket::http::{HeaderMap, Method, Status};
use rocket::request::{FromRequest, Outcome, Request};
use rocket::serde::json::Json;
use rocket::{Build, Rocket, catchers, routes};

use crate::request::{self, ParseError};
use crate::step::Command;

/// A request guard yielding the whole [`Request`], so the handler can rebuild
/// the raw request text (method, target, headers) that
/// [`request::parse_action`] consumes. Rocket 0.5 has no built-in guard for
/// the request line or the header map.
pub struct Raw<'r>(pub &'r Request<'r>);

#[rocket::async_trait]
impl<'r> FromRequest<'r> for Raw<'r> {
	type Error = std::convert::Infallible;

	async fn from_request(req: &'r Request<'_>) -> Outcome<Self, Self::Error> {
		Outcome::Success(Raw(req))
	}
}

/// The JSON error body: the [`ParseError`] variant name (or the transport
/// failure's own code) and a short message.
#[derive(serde::Serialize)]
pub struct ApiError {
	pub error: &'static str,
	pub message: &'static str,
}

/// Rebuild the raw request text [`request::parse_action`] parses, from the
/// request parts Rocket hands the handler: the request line, every header
/// verbatim (name and value as sent, so `Content-Length` survives untouched),
/// the blank line, then the body.
pub fn rebuild(method: Method, target: &str, headers: &HeaderMap<'_>, body: &str) -> String {
	let mut req = String::new();
	req.push_str(method.as_str());
	req.push(' ');
	req.push_str(target);
	req.push_str(" HTTP/1.1\r\n");
	for header in headers.iter() {
		req.push_str(header.name().as_str());
		req.push_str(": ");
		req.push_str(header.value());
		req.push_str("\r\n");
	}
	req.push_str("\r\n");
	req.push_str(body);
	req
}

/// The status and JSON body a [`ParseError`] maps to: an unknown route or
/// method is a 404, every other rejection a 400.
///
/// Public so `tests/response_serialization.rs` can pin all six variants at
/// the function level: three of them (`MissingContentLength`,
/// `BadContentLength`, `TruncatedBody`) are unreachable over the wire (the
/// module docs above), and the integration-test crate cannot see a private
/// function.
pub fn parse_error_response(e: ParseError) -> (Status, Json<ApiError>) {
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

/// The dispatcher: rebuild the raw request, parse it with
/// [`request::parse_action`], and answer with the command `from-input`
/// (`Interface.agda:346`) assigns to the parsed action.
async fn dispatch(raw: Raw<'_>, data: Data<'_>) -> Result<Json<Command>, (Status, Json<ApiError>)> {
	let req = raw.0;
	let uri = req.uri();
	// The request target: the raw, undecoded path and query, as sent.
	let target = match uri.query() {
		Some(query) => format!("{}?{}", uri.path().as_str(), query.as_str()),
		None => uri.path().as_str().to_string(),
	};
	// Rocket enforces `Content-Length` before the handler runs, so the body
	// is exactly what the client sent; the limit only guards memory.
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
	let request = rebuild(req.method(), &target, req.headers(), &body);
	match request::parse_action(&request) {
		Ok(action) => Ok(Json(Command::from(action))),
		Err(e) => Err(parse_error_response(e)),
	}
}

/// One POST route per endpoint of the spec's `Action`: the `<name>` of
/// `POST /api/<name> HTTP/1.1` (the table in [`request::parse_route`] is the
/// source of truth). Every route delegates to [`dispatch`].
macro_rules! api_route {
	($name:ident, $route:literal) => {
		#[rocket::post($route, data = "<data>")]
		async fn $name(
			raw: Raw<'_>,
			data: Data<'_>,
		) -> Result<Json<Command>, (Status, Json<ApiError>)> {
			dispatch(raw, data).await
		}
	};
}

api_route!(post_tweet, "/api/post-tweet");
api_route!(post_reply, "/api/post-reply");
api_route!(delete_tweet, "/api/delete-tweet");
api_route!(like_tweet, "/api/like-tweet");
api_route!(unlike_tweet, "/api/unlike-tweet");
api_route!(follow_user, "/api/follow-user");
api_route!(unfollow_user, "/api/unfollow-user");
api_route!(get_tweet, "/api/get-tweet");
api_route!(global_timeline, "/api/global-timeline");
api_route!(private_timeline, "/api/private-timeline");
api_route!(login, "/api/login");
api_route!(logout, "/api/logout");
api_route!(signup, "/api/signup");

/// Unmatched routes: the same 404 JSON the parser gives for
/// [`ParseError::BadRoute`]. (Rocket 0.5 has no catch-all route, and its
/// router matches the method too, so a known route with a wrong method
/// lands here as well.)
#[rocket::catch(404)]
fn not_found() -> (Status, Json<ApiError>) {
	(
		Status::NotFound,
		Json(ApiError {
			error: "BadRoute",
			message: "the route or method is not one of the thirteen API endpoints",
		}),
	)
}

/// The wired Rocket instance: the thirteen API routes and the 404 catcher.
/// `main.rs` manages the database state on top of it.
pub fn rocket() -> Rocket<Build> {
	rocket::build()
		.mount(
			"/",
			routes![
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
				signup
			],
		)
		.register("/", catchers![not_found])
}
