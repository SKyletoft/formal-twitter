//! Single source of truth for request shapes, validation order, and the
//! complete HTTP error-response contract.
//!
//! The spec (`spec/Interface.agda` and `spec/Twitter.agda`) is authoritative
//! for the semantic failures `expired`, `denied`, `login-failed`, and
//! `signup-failed`. Malformed wire requests are not defined by the spec; the
//! `malformed_request` response below is an explicit implementation-level
//! contract and must not be presented as a spec outcome.
//!
//! # Failure-response contract
//!
//! | Failure class | Spec source | HTTP | Exact body |
//! |---|---:|---:|---|
//! | Malformed structured request | not in spec (implementation extension) | 400 | `{"error": "malformed_request"}` |
//! | `signup-failed` | `Interface.agda` `to-output` | 400 | `{"error": "signup_failed"}` |
//! | `login-failed` | `Interface.agda` `to-output` | 401 | `{"error": "login_failed"}` |
//! | `expired` | `Interface.agda` `to-output` | 401 | `{"error": "session_expired"}` |
//! | `denied` | `Interface.agda` `to-output` | 403 | `{"error": "access_denied"}` |
//!
//! Error responses are JSON objects containing only the `error` string. The
//! spec-derived failures preserve the exact existing bodies and statuses;
//! `malformed_request` uses the same JSON spacing convention.
//!
//! Every internal malformed cause ([`MalformedRequest`]) collapses to the one
//! `malformed_request` response. Internal denial causes ([`DenialReason`])
//! collapse to the one `access_denied` response. Malformed input never maps to
//! 401 or 403, and no unsupported request shape produces 404 or 405 behavior.
//! A structurally valid request with an invalid session remains
//! `session_expired` even when its target is missing, deleted, or unreadable.
//! Internal failures are outside this contract and must not be converted into
//! a validation response.
//!
//! # Endpoint and request matrix
//!
//! All endpoints use exact method `POST`; paths are matched exactly with no
//! normalization. Body line counts are exact counts of decoded lines.
//!
//! | Request | Route | Body lines | Fields |
//! |---|---|---:|---|
//! | Post | `/api/post-tweet` | 2 | token, arbitrary single-line UTF-8 text |
//! | Reply | `/api/post-reply` | 3 | token, arbitrary single-line UTF-8 text, parent ID |
//! | Delete | `/api/delete-tweet` | 2 | token, tweet ID |
//! | Like | `/api/like-tweet` | 2 | token, tweet ID |
//! | Unlike | `/api/unlike-tweet` | 2 | token, tweet ID |
//! | Follow | `/api/follow-user` | 2 | token, arbitrary single-line UTF-8 followee |
//! | Unfollow | `/api/unfollow-user` | 2 | token, arbitrary single-line UTF-8 followee |
//! | Get tweet | `/api/get-tweet` | 1 or 2 | optional token (first line, omitted for anonymous), tweet ID |
//! | Global timeline | `/api/global-timeline` | 1 or 2 | optional token (first line, omitted for public), limit |
//! | Private timeline | `/api/private-timeline` | 2 | token, limit |
//! | Login | `/api/login` | 2 | arbitrary single-line UTF-8 username, password |
//! | Signup | `/api/signup` | 2 | arbitrary single-line UTF-8 username, password |
//! | Logout | `/api/logout` | 1 | token |
//!
//! Token and tweet/parent ID fields accept only ASCII decimal digits fitting
//! the implementation's `u64` type; limit fields accept only ASCII decimal
//! digits in `0..=MAX_TIMELINE_LIMIT` (see [`MAX_TIMELINE_LIMIT`]), where zero
//! is valid and yields an empty timeline. Leading zeros are accepted. Empty,
//! signed, whitespace-padded, non-decimal, non-ASCII, overflowing, or
//! above-cap limits are malformed; all limit failures collapse to
//! [`MalformedRequest::InvalidLimit`]. Out-of-range limits are rejected rather
//! than clamped, because clamping would diverge from the spec's `take n`.
//! An empty token line is malformed and is never an anonymous request;
//! anonymous access is encoded by omitting the token line. Text, usernames,
//! passwords, and followees have no added constraints and may be empty. Login,
//! signup, and logout are structural only here: no credential or account
//! policy is added.
//!
//! # Body framing
//!
//! The one shared decoder validates UTF-8 first and then splits on LF (`\n`)
//! or CRLF (`\r\n`) line separators. A single final terminator ends the last
//! line; it does not introduce an additional empty field. An empty body is
//! zero lines, while `"\n"` is one empty line. Field contents are not trimmed
//! or normalized, and lone `\r` characters are content rather than framing.
//! Any non-empty body without a final line terminator is invalid framing, and
//! extra separators produce extra lines that fail the endpoint line-count
//! rule. Invalid UTF-8 is a malformed request.
//!
//! # Validation phases and precedence
//!
//! 1. Structural decoding ([`decode_request`] and [`decode_body`]) takes
//!    method, path, and body and returns a typed [`Request`] only when fully
//!    valid. It performs no world or session lookup and cannot mutate state.
//! 2. Structural shape validation ([`validate_request_shape`]) rejects
//!    contradictory typed requests such as mismatched timeline selection and
//!    token presence, and rejects timeline limits above [`MAX_TIMELINE_LIMIT`].
//! 3. Semantic validation consumes the typed request and a world snapshot and
//!    returns only accepted or semantically rejected outcomes
//!    ([`SemanticError`]); malformed requests never reach it.
//! 4. Dispatch performs the mutation only after acceptance.
//!
//! [`run_validation`] runs structural decoding, shape validation, and the
//! supplied semantic validator in that order. Precedence is uniform:
//!
//! 1. structural failure -> `malformed_request`;
//! 2. invalid session -> `session_expired`;
//! 3. target authorization/visibility -> `access_denied`;
//! 4. endpoint-specific domain failure (`login_failed` or `signup_failed`);
//! 5. acceptance.
//!
//! Anonymous public-tweet reads still map an unavailable post to `expired`;
//! public timelines have no validation failure path; invalid sessions dominate
//! denial for every protected endpoint; and malformed input is detected before
//! any session or target inspection.

use crate::interaction_validation::{FollowUser, LikeTweet, UnfollowUser, UnlikeTweet};
use crate::post_validation::{DeleteTweet, PostReply, PostTweet};
use crate::read_validation::{ReadTweet, TimelineRequest, TimelineSelection};
use crate::session::SessionId;
use crate::tweet_summary::TweetId;

/// Exact HTTP method for every API endpoint in the request matrix.
pub const API_METHOD: &str = "POST";
/// Exact route for post requests.
pub const POST_TWEET_ROUTE: &str = "/api/post-tweet";
/// Exact route for reply requests.
pub const POST_REPLY_ROUTE: &str = "/api/post-reply";
/// Exact route for delete requests.
pub const DELETE_TWEET_ROUTE: &str = "/api/delete-tweet";
/// Exact route for like requests.
pub const LIKE_TWEET_ROUTE: &str = "/api/like-tweet";
/// Exact route for unlike requests.
pub const UNLIKE_TWEET_ROUTE: &str = "/api/unlike-tweet";
/// Exact route for follow requests.
pub const FOLLOW_USER_ROUTE: &str = "/api/follow-user";
/// Exact route for unfollow requests.
pub const UNFOLLOW_USER_ROUTE: &str = "/api/unfollow-user";
/// Exact route for tweet reads.
pub const GET_TWEET_ROUTE: &str = "/api/get-tweet";
/// Exact route for global timeline reads (public or authenticated).
pub const GLOBAL_TIMELINE_ROUTE: &str = "/api/global-timeline";
/// Exact route for personal/private timeline reads.
pub const PRIVATE_TIMELINE_ROUTE: &str = "/api/private-timeline";
/// Exact route for login requests.
pub const LOGIN_ROUTE: &str = "/api/login";
/// Exact route for signup requests.
pub const SIGNUP_ROUTE: &str = "/api/signup";
/// Exact route for logout requests.
pub const LOGOUT_ROUTE: &str = "/api/logout";

/// Implementation-level cap on accepted timeline limits.
///
/// The spec treats the limit as an unbounded `Nat`; rejecting limits above this
/// finite server-side bound is an implementation extension. Limits in
/// `0..=MAX_TIMELINE_LIMIT`, including zero, are valid. Larger limits are
/// malformed (`MalformedRequest::InvalidLimit`), never clamped.
pub const MAX_TIMELINE_LIMIT: usize = 1_000;

/// A structurally valid login request.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LoginRequest {
	pub username: String,
	pub password: String,
}

/// A structurally valid signup request.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SignupRequest {
	pub username: String,
	pub password: String,
}

/// A structurally valid logout request.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LogoutRequest {
	pub token: SessionId,
}

/// Every structurally valid request shape in the API matrix.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Request {
	Post(PostTweet),
	Reply(PostReply),
	Delete(DeleteTweet),
	Like(LikeTweet),
	Unlike(UnlikeTweet),
	Follow(FollowUser),
	Unfollow(UnfollowUser),
	GetTweet(ReadTweet),
	GlobalTimeline(TimelineRequest),
	PrivateTimeline(TimelineRequest),
	Login(LoginRequest),
	Signup(SignupRequest),
	Logout(LogoutRequest),
}

/// Canonical wire encoding of a typed request.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EncodedRequest {
	pub method: &'static str,
	pub path: &'static str,
	pub body: String,
}

/// Internal structural failure cause.
///
/// None of these variants reaches the wire or determines the response status:
/// every variant collapses to the one `malformed_request` response.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MalformedRequest {
	UnsupportedMethodOrRoute,
	WrongLineCount { expected: usize, actual: usize },
	InvalidUtf8,
	InvalidFraming,
	InvalidToken,
	InvalidTweetId,
	InvalidLimit,
	InvalidSelection,
	ContradictorySession,
}

/// Internal target-denial cause. Never serialized; all values collapse to the
/// one `access_denied` response.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DenialReason {
	ParentUnreadable,
	PostMissing,
	NotAuthor,
	TargetUnreadable,
}

/// Semantically rejected outcome of a structurally valid request.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SemanticError {
	Expired,
	Denied(DenialReason),
	LoginFailed,
	SignupFailed,
}

/// Combined validation failure used at the contract boundary.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ValidationError {
	Malformed(MalformedRequest),
	Semantic(SemanticError),
}

/// Wire-visible failure class.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum WireError {
	Malformed,
	SignupFailed,
	LoginFailed,
	SessionExpired,
	AccessDenied,
}

/// Exact HTTP status, content type, and body for a failure response.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ErrorResponse {
	pub status: u16,
	pub content_type: &'static str,
	pub body: &'static str,
}

const JSON_CONTENT_TYPE: &str = "application/json";

impl MalformedRequest {
	/// Collapses every structural cause to the single malformed wire class.
	pub fn wire_error(&self) -> WireError {
		WireError::Malformed
	}
}

impl SemanticError {
	/// Maps a semantic rejection to its spec-derived wire failure class.
	pub fn wire_error(&self) -> WireError {
		match self {
			Self::Expired => WireError::SessionExpired,
			Self::Denied(_) => WireError::AccessDenied,
			Self::LoginFailed => WireError::LoginFailed,
			Self::SignupFailed => WireError::SignupFailed,
		}
	}
}

impl ValidationError {
	/// Collapses this failure to its single wire-visible class.
	pub fn wire_error(&self) -> WireError {
		match self {
			Self::Malformed(error) => error.wire_error(),
			Self::Semantic(error) => error.wire_error(),
		}
	}

	/// Produces the exact HTTP status and body for this failure.
	pub fn response(&self) -> ErrorResponse {
		self.wire_error().response()
	}
}

impl WireError {
	/// Produces the exact HTTP status and body for this failure class.
	pub fn response(&self) -> ErrorResponse {
		let (status, body) = match self {
			Self::Malformed => (400, "{\"error\": \"malformed_request\"}"),
			Self::SignupFailed => (400, "{\"error\": \"signup_failed\"}"),
			Self::LoginFailed => (401, "{\"error\": \"login_failed\"}"),
			Self::SessionExpired => (401, "{\"error\": \"session_expired\"}"),
			Self::AccessDenied => (403, "{\"error\": \"access_denied\"}"),
		};
		ErrorResponse {
			status,
			content_type: JSON_CONTENT_TYPE,
			body,
		}
	}
}

fn parse_decimal<T: std::str::FromStr>(
	field: &str,
	error: MalformedRequest,
) -> Result<T, MalformedRequest> {
	if field.is_empty() || !field.bytes().all(|byte| byte.is_ascii_digit()) {
		return Err(error);
	}
	field.parse::<T>().map_err(|_| error)
}

fn parse_token(field: &str) -> Result<SessionId, MalformedRequest> {
	parse_decimal::<u64>(field, MalformedRequest::InvalidToken).map(SessionId::new)
}

fn parse_tweet_id(field: &str) -> Result<TweetId, MalformedRequest> {
	parse_decimal::<u64>(field, MalformedRequest::InvalidTweetId).map(TweetId::new)
}

fn parse_limit(field: &str) -> Result<usize, MalformedRequest> {
	let limit = parse_decimal::<usize>(field, MalformedRequest::InvalidLimit)?;
	validate_limit_bounds(limit)?;
	Ok(limit)
}

/// Validates that a timeline limit is within the implementation's accepted
/// bounds (`0..=MAX_TIMELINE_LIMIT`).
pub fn validate_limit_bounds(limit: usize) -> Result<(), MalformedRequest> {
	if limit <= MAX_TIMELINE_LIMIT {
		Ok(())
	} else {
		Err(MalformedRequest::InvalidLimit)
	}
}

fn expect_lines(lines: &[&str], expected: usize) -> Result<(), MalformedRequest> {
	if lines.len() == expected {
		Ok(())
	} else {
		Err(MalformedRequest::WrongLineCount {
			expected,
			actual: lines.len(),
		})
	}
}

fn expect_one_or_two_lines(lines: &[&str]) -> Result<(), MalformedRequest> {
	match lines.len() {
		1 | 2 => Ok(()),
		0 => Err(MalformedRequest::WrongLineCount {
			expected: 1,
			actual: 0,
		}),
		actual => Err(MalformedRequest::WrongLineCount {
			expected: 2,
			actual,
		}),
	}
}

/// Decodes raw body bytes into lines using the shared framing contract.
pub fn decode_body(body: &[u8]) -> Result<Vec<&str>, MalformedRequest> {
	if body.is_empty() {
		return Ok(Vec::new());
	}
	let text = std::str::from_utf8(body).map_err(|_| MalformedRequest::InvalidUtf8)?;
	if !text.ends_with('\n') {
		return Err(MalformedRequest::InvalidFraming);
	}
	let without_final_terminator = &text[..text.len() - 1];
	Ok(without_final_terminator
		.split('\n')
		.map(|line| line.strip_suffix('\r').unwrap_or(line))
		.collect())
}

/// Structurally decodes one request before any world or session lookup.
pub fn decode_request(method: &str, path: &str, body: &[u8]) -> Result<Request, MalformedRequest> {
	if method != API_METHOD {
		return Err(MalformedRequest::UnsupportedMethodOrRoute);
	}

	let request = match path {
		POST_TWEET_ROUTE => {
			let lines = decode_body(body)?;
			expect_lines(&lines, 2)?;
			Request::Post(PostTweet {
				token: parse_token(lines[0])?,
				text: lines[1].to_owned(),
			})
		}
		POST_REPLY_ROUTE => {
			let lines = decode_body(body)?;
			expect_lines(&lines, 3)?;
			Request::Reply(PostReply {
				token: parse_token(lines[0])?,
				text: lines[1].to_owned(),
				parent: parse_tweet_id(lines[2])?,
			})
		}
		DELETE_TWEET_ROUTE => {
			let lines = decode_body(body)?;
			expect_lines(&lines, 2)?;
			Request::Delete(DeleteTweet {
				token: parse_token(lines[0])?,
				tweet_id: parse_tweet_id(lines[1])?,
			})
		}
		LIKE_TWEET_ROUTE => {
			let lines = decode_body(body)?;
			expect_lines(&lines, 2)?;
			Request::Like(LikeTweet {
				token: parse_token(lines[0])?,
				tweet_id: parse_tweet_id(lines[1])?,
			})
		}
		UNLIKE_TWEET_ROUTE => {
			let lines = decode_body(body)?;
			expect_lines(&lines, 2)?;
			Request::Unlike(UnlikeTweet {
				token: parse_token(lines[0])?,
				tweet_id: parse_tweet_id(lines[1])?,
			})
		}
		FOLLOW_USER_ROUTE => {
			let lines = decode_body(body)?;
			expect_lines(&lines, 2)?;
			Request::Follow(FollowUser {
				token: parse_token(lines[0])?,
				followee: lines[1].to_owned(),
			})
		}
		UNFOLLOW_USER_ROUTE => {
			let lines = decode_body(body)?;
			expect_lines(&lines, 2)?;
			Request::Unfollow(UnfollowUser {
				token: parse_token(lines[0])?,
				followee: lines[1].to_owned(),
			})
		}
		GET_TWEET_ROUTE => {
			let lines = decode_body(body)?;
			expect_one_or_two_lines(&lines)?;
			let (token, tweet_id) = if lines.len() == 1 {
				(None, parse_tweet_id(lines[0])?)
			} else {
				(Some(parse_token(lines[0])?), parse_tweet_id(lines[1])?)
			};
			Request::GetTweet(ReadTweet { token, tweet_id })
		}
		GLOBAL_TIMELINE_ROUTE => {
			let lines = decode_body(body)?;
			expect_one_or_two_lines(&lines)?;
			let timeline = if lines.len() == 1 {
				TimelineRequest::public(parse_limit(lines[0])?)
			} else {
				TimelineRequest::authenticated_global(
					parse_token(lines[0])?,
					parse_limit(lines[1])?,
				)
			};
			Request::GlobalTimeline(timeline)
		}
		PRIVATE_TIMELINE_ROUTE => {
			let lines = decode_body(body)?;
			expect_lines(&lines, 2)?;
			Request::PrivateTimeline(TimelineRequest::personal(
				parse_token(lines[0])?,
				parse_limit(lines[1])?,
			))
		}
		LOGIN_ROUTE => {
			let lines = decode_body(body)?;
			expect_lines(&lines, 2)?;
			Request::Login(LoginRequest {
				username: lines[0].to_owned(),
				password: lines[1].to_owned(),
			})
		}
		SIGNUP_ROUTE => {
			let lines = decode_body(body)?;
			expect_lines(&lines, 2)?;
			Request::Signup(SignupRequest {
				username: lines[0].to_owned(),
				password: lines[1].to_owned(),
			})
		}
		LOGOUT_ROUTE => {
			let lines = decode_body(body)?;
			expect_lines(&lines, 1)?;
			Request::Logout(LogoutRequest {
				token: parse_token(lines[0])?,
			})
		}
		_ => return Err(MalformedRequest::UnsupportedMethodOrRoute),
	};

	Ok(request)
}

/// Encodes a structurally valid typed request in canonical CRLF wire form.
pub fn encode_request(request: &Request) -> Result<EncodedRequest, MalformedRequest> {
	validate_request_shape(request)?;

	let (path, lines): (&'static str, Vec<String>) = match request {
		Request::Post(request) => (
			POST_TWEET_ROUTE,
			vec![request.token.value().to_string(), request.text.clone()],
		),
		Request::Reply(request) => (
			POST_REPLY_ROUTE,
			vec![
				request.token.value().to_string(),
				request.text.clone(),
				request.parent.value().to_string(),
			],
		),
		Request::Delete(request) => (
			DELETE_TWEET_ROUTE,
			vec![
				request.token.value().to_string(),
				request.tweet_id.value().to_string(),
			],
		),
		Request::Like(request) => (
			LIKE_TWEET_ROUTE,
			vec![
				request.token.value().to_string(),
				request.tweet_id.value().to_string(),
			],
		),
		Request::Unlike(request) => (
			UNLIKE_TWEET_ROUTE,
			vec![
				request.token.value().to_string(),
				request.tweet_id.value().to_string(),
			],
		),
		Request::Follow(request) => (
			FOLLOW_USER_ROUTE,
			vec![request.token.value().to_string(), request.followee.clone()],
		),
		Request::Unfollow(request) => (
			UNFOLLOW_USER_ROUTE,
			vec![request.token.value().to_string(), request.followee.clone()],
		),
		Request::GetTweet(request) => {
			let mut lines = Vec::with_capacity(2);
			if let Some(token) = request.token {
				lines.push(token.value().to_string());
			}
			lines.push(request.tweet_id.value().to_string());
			(GET_TWEET_ROUTE, lines)
		}
		Request::GlobalTimeline(request) => {
			let mut lines = Vec::with_capacity(2);
			if let Some(token) = request.token {
				lines.push(token.value().to_string());
			}
			lines.push(request.limit.to_string());
			(GLOBAL_TIMELINE_ROUTE, lines)
		}
		Request::PrivateTimeline(request) => {
			let Some(token) = request.token else {
				return Err(MalformedRequest::ContradictorySession);
			};
			(
				PRIVATE_TIMELINE_ROUTE,
				vec![token.value().to_string(), request.limit.to_string()],
			)
		}
		Request::Login(request) => (
			LOGIN_ROUTE,
			vec![request.username.clone(), request.password.clone()],
		),
		Request::Signup(request) => (
			SIGNUP_ROUTE,
			vec![request.username.clone(), request.password.clone()],
		),
		Request::Logout(request) => (LOGOUT_ROUTE, vec![request.token.value().to_string()]),
	};

	let mut body = String::new();
	for line in lines {
		body.push_str(&line);
		body.push_str("\r\n");
	}

	Ok(EncodedRequest {
		method: API_METHOD,
		path,
		body,
	})
}

fn validate_single_line(text: &str) -> Result<(), MalformedRequest> {
	if text.contains('\n') {
		Err(MalformedRequest::InvalidFraming)
	} else {
		Ok(())
	}
}

/// Rejects typed request values that cannot be encoded as one valid wire
/// request, including contradictory timeline selection/token pairs, timeline
/// limits above `MAX_TIMELINE_LIMIT`, and free-text fields containing a line
/// separator.
pub fn validate_request_shape(request: &Request) -> Result<(), MalformedRequest> {
	match request {
		Request::Post(request) => validate_single_line(&request.text),
		Request::Reply(request) => validate_single_line(&request.text),
		Request::Follow(request) => validate_single_line(&request.followee),
		Request::Unfollow(request) => validate_single_line(&request.followee),
		Request::Login(request) => {
			validate_single_line(&request.username)?;
			validate_single_line(&request.password)
		}
		Request::Signup(request) => {
			validate_single_line(&request.username)?;
			validate_single_line(&request.password)
		}
		Request::Delete(_)
		| Request::Like(_)
		| Request::Unlike(_)
		| Request::GetTweet(_)
		| Request::Logout(_) => Ok(()),
		Request::GlobalTimeline(request) => {
			validate_limit_bounds(request.limit)?;
			match (request.selection, request.token) {
				(TimelineSelection::Public, None)
				| (TimelineSelection::AuthenticatedGlobal, Some(_)) => Ok(()),
				(TimelineSelection::Public, Some(_))
				| (TimelineSelection::AuthenticatedGlobal, None) => Err(MalformedRequest::ContradictorySession),
				(TimelineSelection::Personal, _) => Err(MalformedRequest::InvalidSelection),
			}
		}
		Request::PrivateTimeline(request) => {
			validate_limit_bounds(request.limit)?;
			match (request.selection, request.token) {
				(TimelineSelection::Personal, Some(_)) => Ok(()),
				(TimelineSelection::Personal, None) => Err(MalformedRequest::ContradictorySession),
				(TimelineSelection::Public, _) | (TimelineSelection::AuthenticatedGlobal, _) => {
					Err(MalformedRequest::InvalidSelection)
				}
			}
		}
	}
}

/// Runs structural decoding, shape validation, and semantic validation in the
/// contract's required order.
pub fn run_validation<W, T>(
	method: &str,
	path: &str,
	body: &[u8],
	world: &W,
	validate: impl FnOnce(&W, &Request) -> Result<T, SemanticError>,
) -> Result<T, ValidationError> {
	let request = decode_request(method, path, body).map_err(ValidationError::Malformed)?;
	validate_request_shape(&request).map_err(ValidationError::Malformed)?;
	validate(world, &request).map_err(ValidationError::Semantic)
}

#[cfg(test)]
mod tests {
	use std::cell::Cell;

	use quickcheck::{Arbitrary, Gen, empty_shrinker};
	use quickcheck_macros::quickcheck;

	use super::{
		API_METHOD, DELETE_TWEET_ROUTE, DenialReason, ErrorResponse, FOLLOW_USER_ROUTE,
		GET_TWEET_ROUTE, GLOBAL_TIMELINE_ROUTE, LIKE_TWEET_ROUTE, LOGIN_ROUTE, LOGOUT_ROUTE,
		LoginRequest, LogoutRequest, MAX_TIMELINE_LIMIT, MalformedRequest, POST_REPLY_ROUTE,
		POST_TWEET_ROUTE, PRIVATE_TIMELINE_ROUTE, Request, SIGNUP_ROUTE, SemanticError,
		SignupRequest, UNFOLLOW_USER_ROUTE, UNLIKE_TWEET_ROUTE, ValidationError, WireError,
		decode_body, decode_request, encode_request, parse_token, parse_tweet_id, run_validation,
		validate_limit_bounds, validate_request_shape,
	};
	use crate::interaction_validation::{
		FollowUser, LikeTweet, UnfollowUser, UnlikeTweet, validate_follow, validate_like,
		validate_unfollow, validate_unlike,
	};
	use crate::post_validation::{
		DeleteTweet, PostReply, PostTweet, validate_delete, validate_post, validate_reply,
	};
	use crate::read_validation::{
		ReadTweet, TimelineRequest, TimelineSelection, validate_read_tweet, validate_timeline,
	};
	use crate::session::{SessionId, SessionLookup, SessionStatus};
	use crate::tweet_summary::TweetId;
	use crate::visibility::{PostStatus, PostView, TimelineReadWorld, Visibility};

	type BodyBuilder = fn(&str) -> String;

	const JSON_CONTENT_TYPE: &str = "application/json";
	const MALFORMED_RESPONSE: ErrorResponse = ErrorResponse {
		status: 400,
		content_type: JSON_CONTENT_TYPE,
		body: "{\"error\": \"malformed_request\"}",
	};
	const SIGNUP_FAILED_RESPONSE: ErrorResponse = ErrorResponse {
		status: 400,
		content_type: JSON_CONTENT_TYPE,
		body: "{\"error\": \"signup_failed\"}",
	};
	const LOGIN_FAILED_RESPONSE: ErrorResponse = ErrorResponse {
		status: 401,
		content_type: JSON_CONTENT_TYPE,
		body: "{\"error\": \"login_failed\"}",
	};
	const SESSION_EXPIRED_RESPONSE: ErrorResponse = ErrorResponse {
		status: 401,
		content_type: JSON_CONTENT_TYPE,
		body: "{\"error\": \"session_expired\"}",
	};
	const ACCESS_DENIED_RESPONSE: ErrorResponse = ErrorResponse {
		status: 403,
		content_type: JSON_CONTENT_TYPE,
		body: "{\"error\": \"access_denied\"}",
	};

	fn malformed_response(error: MalformedRequest) -> ErrorResponse {
		ValidationError::Malformed(error).response()
	}

	fn assert_malformed_contract(error: MalformedRequest) {
		let response = malformed_response(error);
		assert_eq!(response, MALFORMED_RESPONSE);
		assert_ne!(response.status, 200);
		assert_ne!(response.status, 401);
		assert_ne!(response.status, 403);
	}

	fn single_line_string(g: &mut Gen) -> String {
		String::arbitrary(g)
			.chars()
			.filter(|character| *character != '\n')
			.collect()
	}

	fn arbitrary_valid_limit(g: &mut Gen) -> usize {
		usize::arbitrary(g) % (MAX_TIMELINE_LIMIT + 1)
	}

	fn has_crlf_line_endings(body: &str) -> bool {
		let bytes = body.as_bytes();
		bytes
			.iter()
			.enumerate()
			.all(|(index, &byte)| byte != b'\n' || (index > 0 && bytes[index - 1] == b'\r'))
	}

	fn expected_route(request: &Request) -> &'static str {
		match request {
			Request::Post(_) => POST_TWEET_ROUTE,
			Request::Reply(_) => POST_REPLY_ROUTE,
			Request::Delete(_) => DELETE_TWEET_ROUTE,
			Request::Like(_) => LIKE_TWEET_ROUTE,
			Request::Unlike(_) => UNLIKE_TWEET_ROUTE,
			Request::Follow(_) => FOLLOW_USER_ROUTE,
			Request::Unfollow(_) => UNFOLLOW_USER_ROUTE,
			Request::GetTweet(_) => GET_TWEET_ROUTE,
			Request::GlobalTimeline(_) => GLOBAL_TIMELINE_ROUTE,
			Request::PrivateTimeline(_) => PRIVATE_TIMELINE_ROUTE,
			Request::Login(_) => LOGIN_ROUTE,
			Request::Signup(_) => SIGNUP_ROUTE,
			Request::Logout(_) => LOGOUT_ROUTE,
		}
	}

	impl Arbitrary for Request {
		fn arbitrary(g: &mut Gen) -> Self {
			match *g
				.choose(&[0u8, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12])
				.expect("request table is non-empty")
			{
				0 => Request::Post(PostTweet {
					token: SessionId::new(u64::arbitrary(g)),
					text: single_line_string(g),
				}),
				1 => Request::Reply(PostReply {
					token: SessionId::new(u64::arbitrary(g)),
					text: single_line_string(g),
					parent: TweetId::new(u64::arbitrary(g)),
				}),
				2 => Request::Delete(DeleteTweet {
					token: SessionId::new(u64::arbitrary(g)),
					tweet_id: TweetId::new(u64::arbitrary(g)),
				}),
				3 => Request::Like(LikeTweet {
					token: SessionId::new(u64::arbitrary(g)),
					tweet_id: TweetId::new(u64::arbitrary(g)),
				}),
				4 => Request::Unlike(UnlikeTweet {
					token: SessionId::new(u64::arbitrary(g)),
					tweet_id: TweetId::new(u64::arbitrary(g)),
				}),
				5 => Request::Follow(FollowUser {
					token: SessionId::new(u64::arbitrary(g)),
					followee: single_line_string(g),
				}),
				6 => Request::Unfollow(UnfollowUser {
					token: SessionId::new(u64::arbitrary(g)),
					followee: single_line_string(g),
				}),
				7 => Request::GetTweet(ReadTweet {
					token: if bool::arbitrary(g) {
						Some(SessionId::new(u64::arbitrary(g)))
					} else {
						None
					},
					tweet_id: TweetId::new(u64::arbitrary(g)),
				}),
				8 => Request::GlobalTimeline(if bool::arbitrary(g) {
					TimelineRequest::authenticated_global(
						SessionId::new(u64::arbitrary(g)),
						arbitrary_valid_limit(g),
					)
				} else {
					TimelineRequest::public(arbitrary_valid_limit(g))
				}),
				9 => Request::PrivateTimeline(TimelineRequest::personal(
					SessionId::new(u64::arbitrary(g)),
					arbitrary_valid_limit(g),
				)),
				10 => Request::Login(LoginRequest {
					username: single_line_string(g),
					password: single_line_string(g),
				}),
				11 => Request::Signup(SignupRequest {
					username: single_line_string(g),
					password: single_line_string(g),
				}),
				_ => Request::Logout(LogoutRequest {
					token: SessionId::new(u64::arbitrary(g)),
				}),
			}
		}

		fn shrink(&self) -> Box<dyn Iterator<Item = Self>> {
			empty_shrinker()
		}
	}

	#[derive(Debug, Clone, Copy, PartialEq, Eq)]
	enum LineRule {
		Fixed(usize),
		OneOrTwo,
	}

	#[derive(Debug, Clone, Copy, PartialEq, Eq)]
	enum Endpoint {
		Post,
		Reply,
		Delete,
		Like,
		Unlike,
		Follow,
		Unfollow,
		GetTweet,
		GlobalTimeline,
		PrivateTimeline,
		Login,
		Signup,
		Logout,
	}

	impl Endpoint {
		fn path(self) -> &'static str {
			match self {
				Self::Post => POST_TWEET_ROUTE,
				Self::Reply => POST_REPLY_ROUTE,
				Self::Delete => DELETE_TWEET_ROUTE,
				Self::Like => LIKE_TWEET_ROUTE,
				Self::Unlike => UNLIKE_TWEET_ROUTE,
				Self::Follow => FOLLOW_USER_ROUTE,
				Self::Unfollow => UNFOLLOW_USER_ROUTE,
				Self::GetTweet => GET_TWEET_ROUTE,
				Self::GlobalTimeline => GLOBAL_TIMELINE_ROUTE,
				Self::PrivateTimeline => PRIVATE_TIMELINE_ROUTE,
				Self::Login => LOGIN_ROUTE,
				Self::Signup => SIGNUP_ROUTE,
				Self::Logout => LOGOUT_ROUTE,
			}
		}

		fn line_rule(self) -> LineRule {
			match self {
				Self::Post => LineRule::Fixed(2),
				Self::Reply => LineRule::Fixed(3),
				Self::Delete
				| Self::Like
				| Self::Unlike
				| Self::Follow
				| Self::Unfollow
				| Self::PrivateTimeline
				| Self::Login
				| Self::Signup => LineRule::Fixed(2),
				Self::GetTweet | Self::GlobalTimeline => LineRule::OneOrTwo,
				Self::Logout => LineRule::Fixed(1),
			}
		}
	}

	impl Arbitrary for Endpoint {
		fn arbitrary(g: &mut Gen) -> Self {
			match *g
				.choose(&[0u8, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12])
				.expect("endpoint table is non-empty")
			{
				0 => Self::Post,
				1 => Self::Reply,
				2 => Self::Delete,
				3 => Self::Like,
				4 => Self::Unlike,
				5 => Self::Follow,
				6 => Self::Unfollow,
				7 => Self::GetTweet,
				8 => Self::GlobalTimeline,
				9 => Self::PrivateTimeline,
				10 => Self::Login,
				11 => Self::Signup,
				_ => Self::Logout,
			}
		}

		fn shrink(&self) -> Box<dyn Iterator<Item = Self>> {
			empty_shrinker()
		}
	}

	const ALL_ENDPOINTS: [Endpoint; 13] = [
		Endpoint::Post,
		Endpoint::Reply,
		Endpoint::Delete,
		Endpoint::Like,
		Endpoint::Unlike,
		Endpoint::Follow,
		Endpoint::Unfollow,
		Endpoint::GetTweet,
		Endpoint::GlobalTimeline,
		Endpoint::PrivateTimeline,
		Endpoint::Login,
		Endpoint::Signup,
		Endpoint::Logout,
	];

	#[derive(Debug, Clone, Copy)]
	struct SmallLineCount(usize);

	impl Arbitrary for SmallLineCount {
		fn arbitrary(g: &mut Gen) -> Self {
			Self(usize::arbitrary(g) % 8)
		}

		fn shrink(&self) -> Box<dyn Iterator<Item = Self>> {
			empty_shrinker()
		}
	}

	fn expected_invalid_line_count(endpoint: Endpoint, actual: usize) -> Option<MalformedRequest> {
		match endpoint.line_rule() {
			LineRule::Fixed(expected) if actual != expected => {
				Some(MalformedRequest::WrongLineCount { expected, actual })
			}
			LineRule::Fixed(_) => None,
			LineRule::OneOrTwo => match actual {
				1 | 2 => None,
				0 => Some(MalformedRequest::WrongLineCount {
					expected: 1,
					actual: 0,
				}),
				_ => Some(MalformedRequest::WrongLineCount {
					expected: 2,
					actual,
				}),
			},
		}
	}

	#[derive(Debug, Clone, Copy, PartialEq, Eq)]
	enum DecimalFieldKind {
		Token,
		TweetId,
		Limit,
	}

	impl Arbitrary for DecimalFieldKind {
		fn arbitrary(g: &mut Gen) -> Self {
			match *g
				.choose(&[0u8, 1, 2])
				.expect("decimal field table is non-empty")
			{
				0 => Self::Token,
				1 => Self::TweetId,
				_ => Self::Limit,
			}
		}

		fn shrink(&self) -> Box<dyn Iterator<Item = Self>> {
			empty_shrinker()
		}
	}

	fn numeric_bodies(kind: DecimalFieldKind, value: &str) -> Vec<(&'static str, String)> {
		match kind {
			DecimalFieldKind::Token => vec![
				(POST_TWEET_ROUTE, format!("{value}\nhello\n")),
				(POST_REPLY_ROUTE, format!("{value}\ntext\n2\n")),
				(DELETE_TWEET_ROUTE, format!("{value}\n2\n")),
				(LIKE_TWEET_ROUTE, format!("{value}\n2\n")),
				(UNLIKE_TWEET_ROUTE, format!("{value}\n2\n")),
				(FOLLOW_USER_ROUTE, format!("{value}\nbob\n")),
				(UNFOLLOW_USER_ROUTE, format!("{value}\nbob\n")),
				(GET_TWEET_ROUTE, format!("{value}\n7\n")),
				(GLOBAL_TIMELINE_ROUTE, format!("{value}\n10\n")),
				(PRIVATE_TIMELINE_ROUTE, format!("{value}\n10\n")),
				(LOGOUT_ROUTE, format!("{value}\n")),
			],
			DecimalFieldKind::TweetId => vec![
				(GET_TWEET_ROUTE, format!("{value}\n")),
				(GET_TWEET_ROUTE, format!("1\n{value}\n")),
				(DELETE_TWEET_ROUTE, format!("1\n{value}\n")),
				(LIKE_TWEET_ROUTE, format!("1\n{value}\n")),
				(UNLIKE_TWEET_ROUTE, format!("1\n{value}\n")),
				(POST_REPLY_ROUTE, format!("1\ntext\n{value}\n")),
			],
			DecimalFieldKind::Limit => vec![
				(GLOBAL_TIMELINE_ROUTE, format!("{value}\n")),
				(GLOBAL_TIMELINE_ROUTE, format!("1\n{value}\n")),
				(PRIVATE_TIMELINE_ROUTE, format!("1\n{value}\n")),
			],
		}
	}

	fn timeline_wire_forms(limit: usize, field: &str) -> Vec<(&'static str, String, Request)> {
		let sid = SessionId::new(1);
		vec![
			(
				GLOBAL_TIMELINE_ROUTE,
				format!("{field}\n"),
				Request::GlobalTimeline(TimelineRequest::public(limit)),
			),
			(
				GLOBAL_TIMELINE_ROUTE,
				format!("1\n{field}\n"),
				Request::GlobalTimeline(TimelineRequest::authenticated_global(sid, limit)),
			),
			(
				PRIVATE_TIMELINE_ROUTE,
				format!("1\n{field}\n"),
				Request::PrivateTimeline(TimelineRequest::personal(sid, limit)),
			),
		]
	}

	fn tweet_id_wire_forms(value: u64, field: &str) -> Vec<(&'static str, String, Request)> {
		let sid = SessionId::new(1);
		let tid = TweetId::new(value);
		vec![
			(
				GET_TWEET_ROUTE,
				format!("{field}\n"),
				Request::GetTweet(ReadTweet {
					token: None,
					tweet_id: tid,
				}),
			),
			(
				GET_TWEET_ROUTE,
				format!("1\n{field}\n"),
				Request::GetTweet(ReadTweet {
					token: Some(sid),
					tweet_id: tid,
				}),
			),
			(
				DELETE_TWEET_ROUTE,
				format!("1\n{field}\n"),
				Request::Delete(DeleteTweet {
					token: sid,
					tweet_id: tid,
				}),
			),
			(
				LIKE_TWEET_ROUTE,
				format!("1\n{field}\n"),
				Request::Like(LikeTweet {
					token: sid,
					tweet_id: tid,
				}),
			),
			(
				UNLIKE_TWEET_ROUTE,
				format!("1\n{field}\n"),
				Request::Unlike(UnlikeTweet {
					token: sid,
					tweet_id: tid,
				}),
			),
			(
				POST_REPLY_ROUTE,
				format!("1\ntext\n{field}\n"),
				Request::Reply(PostReply {
					token: sid,
					text: "text".to_owned(),
					parent: tid,
				}),
			),
		]
	}

	fn token_wire_forms(value: u64, field: &str) -> Vec<(&'static str, String, Request)> {
		let sid = SessionId::new(value);
		vec![
			(
				POST_TWEET_ROUTE,
				format!("{field}\nhello\n"),
				Request::Post(PostTweet {
					token: sid,
					text: "hello".to_owned(),
				}),
			),
			(
				POST_REPLY_ROUTE,
				format!("{field}\ntext\n2\n"),
				Request::Reply(PostReply {
					token: sid,
					text: "text".to_owned(),
					parent: TweetId::new(2),
				}),
			),
			(
				DELETE_TWEET_ROUTE,
				format!("{field}\n2\n"),
				Request::Delete(DeleteTweet {
					token: sid,
					tweet_id: TweetId::new(2),
				}),
			),
			(
				LIKE_TWEET_ROUTE,
				format!("{field}\n2\n"),
				Request::Like(LikeTweet {
					token: sid,
					tweet_id: TweetId::new(2),
				}),
			),
			(
				UNLIKE_TWEET_ROUTE,
				format!("{field}\n2\n"),
				Request::Unlike(UnlikeTweet {
					token: sid,
					tweet_id: TweetId::new(2),
				}),
			),
			(
				FOLLOW_USER_ROUTE,
				format!("{field}\nbob\n"),
				Request::Follow(FollowUser {
					token: sid,
					followee: "bob".to_owned(),
				}),
			),
			(
				UNFOLLOW_USER_ROUTE,
				format!("{field}\nbob\n"),
				Request::Unfollow(UnfollowUser {
					token: sid,
					followee: "bob".to_owned(),
				}),
			),
			(
				GET_TWEET_ROUTE,
				format!("{field}\n7\n"),
				Request::GetTweet(ReadTweet {
					token: Some(sid),
					tweet_id: TweetId::new(7),
				}),
			),
			(
				GLOBAL_TIMELINE_ROUTE,
				format!("{field}\n10\n"),
				Request::GlobalTimeline(TimelineRequest::authenticated_global(sid, 10)),
			),
			(
				PRIVATE_TIMELINE_ROUTE,
				format!("{field}\n10\n"),
				Request::PrivateTimeline(TimelineRequest::personal(sid, 10)),
			),
			(
				LOGOUT_ROUTE,
				format!("{field}\n"),
				Request::Logout(LogoutRequest { token: sid }),
			),
		]
	}

	fn invalid_numeric_values(overflow: String) -> Vec<String> {
		let mut values = vec![
			String::new(),
			" ".to_owned(),
			"\t".to_owned(),
			"\u{00A0}".to_owned(),
			" 1".to_owned(),
			"1 ".to_owned(),
			"\t1".to_owned(),
			"1\t".to_owned(),
			"+1".to_owned(),
			"-1".to_owned(),
			"+0".to_owned(),
			"-0".to_owned(),
			"1.0".to_owned(),
			"1e3".to_owned(),
			"0x1".to_owned(),
			"abc".to_owned(),
			"1\r2".to_owned(),
			"１".to_owned(),
			"١".to_owned(),
			"²".to_owned(),
			"1\u{200B}".to_owned(),
			overflow,
		];
		values.sort();
		values.dedup();
		values
	}

	struct ValidCase {
		method: &'static str,
		path: &'static str,
		body: &'static str,
		expected: Request,
	}

	fn valid_cases() -> Vec<ValidCase> {
		vec![
			ValidCase {
				method: API_METHOD,
				path: POST_TWEET_ROUTE,
				body: "1\nhello\n",
				expected: Request::Post(PostTweet {
					token: SessionId::new(1),
					text: "hello".to_owned(),
				}),
			},
			ValidCase {
				method: API_METHOD,
				path: POST_REPLY_ROUTE,
				body: "1\nreply\n2\n",
				expected: Request::Reply(PostReply {
					token: SessionId::new(1),
					text: "reply".to_owned(),
					parent: TweetId::new(2),
				}),
			},
			ValidCase {
				method: API_METHOD,
				path: DELETE_TWEET_ROUTE,
				body: "1\n2\n",
				expected: Request::Delete(DeleteTweet {
					token: SessionId::new(1),
					tweet_id: TweetId::new(2),
				}),
			},
			ValidCase {
				method: API_METHOD,
				path: LIKE_TWEET_ROUTE,
				body: "1\n2\n",
				expected: Request::Like(LikeTweet {
					token: SessionId::new(1),
					tweet_id: TweetId::new(2),
				}),
			},
			ValidCase {
				method: API_METHOD,
				path: UNLIKE_TWEET_ROUTE,
				body: "1\n2\n",
				expected: Request::Unlike(UnlikeTweet {
					token: SessionId::new(1),
					tweet_id: TweetId::new(2),
				}),
			},
			ValidCase {
				method: API_METHOD,
				path: FOLLOW_USER_ROUTE,
				body: "1\nbob\n",
				expected: Request::Follow(FollowUser {
					token: SessionId::new(1),
					followee: "bob".to_owned(),
				}),
			},
			ValidCase {
				method: API_METHOD,
				path: UNFOLLOW_USER_ROUTE,
				body: "1\nbob\n",
				expected: Request::Unfollow(UnfollowUser {
					token: SessionId::new(1),
					followee: "bob".to_owned(),
				}),
			},
			ValidCase {
				method: API_METHOD,
				path: GET_TWEET_ROUTE,
				body: "7\n",
				expected: Request::GetTweet(ReadTweet {
					token: None,
					tweet_id: TweetId::new(7),
				}),
			},
			ValidCase {
				method: API_METHOD,
				path: GET_TWEET_ROUTE,
				body: "9\n7\n",
				expected: Request::GetTweet(ReadTweet {
					token: Some(SessionId::new(9)),
					tweet_id: TweetId::new(7),
				}),
			},
			ValidCase {
				method: API_METHOD,
				path: GLOBAL_TIMELINE_ROUTE,
				body: "10\n",
				expected: Request::GlobalTimeline(TimelineRequest::public(10)),
			},
			ValidCase {
				method: API_METHOD,
				path: GLOBAL_TIMELINE_ROUTE,
				body: "9\n10\n",
				expected: Request::GlobalTimeline(TimelineRequest::authenticated_global(
					SessionId::new(9),
					10,
				)),
			},
			ValidCase {
				method: API_METHOD,
				path: PRIVATE_TIMELINE_ROUTE,
				body: "9\n10\n",
				expected: Request::PrivateTimeline(TimelineRequest::personal(
					SessionId::new(9),
					10,
				)),
			},
			ValidCase {
				method: API_METHOD,
				path: LOGIN_ROUTE,
				body: "alice\nsecret\n",
				expected: Request::Login(LoginRequest {
					username: "alice".to_owned(),
					password: "secret".to_owned(),
				}),
			},
			ValidCase {
				method: API_METHOD,
				path: SIGNUP_ROUTE,
				body: "alice\nsecret\n",
				expected: Request::Signup(SignupRequest {
					username: "alice".to_owned(),
					password: "secret".to_owned(),
				}),
			},
			ValidCase {
				method: API_METHOD,
				path: LOGOUT_ROUTE,
				body: "9\n",
				expected: Request::Logout(LogoutRequest {
					token: SessionId::new(9),
				}),
			},
		]
	}

	#[test]
	fn valid_endpoint_shapes_decode_validate_and_roundtrip() {
		for case in valid_cases() {
			let decoded = decode_request(case.method, case.path, case.body.as_bytes())
				.expect("valid request");
			assert_eq!(decoded, case.expected);
			assert_eq!(validate_request_shape(&decoded), Ok(()));

			let encoded = encode_request(&decoded).expect("valid request should encode");
			assert_eq!(encoded.method, case.method);
			assert_eq!(encoded.path, case.path);
			assert_eq!(encoded.body, case.body.replace('\n', "\r\n"));
			assert_eq!(
				decode_request(encoded.method, encoded.path, encoded.body.as_bytes()),
				Ok(case.expected.clone())
			);

			let crlf_body = case.body.replace('\n', "\r\n");
			assert_eq!(
				decode_request(case.method, case.path, crlf_body.as_bytes()),
				Ok(case.expected)
			);
		}
	}

	#[test]
	fn body_framing_and_utf8_rules_are_shared() {
		assert_eq!(decode_body(b"1\nhello\n"), Ok(vec!["1", "hello"]));
		assert_eq!(decode_body(b"1\r\nhello\r\n"), Ok(vec!["1", "hello"]));
		assert_eq!(decode_body(b"1\nhello\r\n"), Ok(vec!["1", "hello"]));
		assert_eq!(decode_body(b"1\r\nhello\n"), Ok(vec!["1", "hello"]));
		assert_eq!(decode_body(b"9\n\n"), Ok(vec!["9", ""]));
		assert_eq!(decode_body(b"\n"), Ok(vec![""]));
		assert_eq!(decode_body(b""), Ok(Vec::<&str>::new()));
		assert_eq!(decode_body(b"1\na\rb\n"), Ok(vec!["1", "a\rb"]));
		assert_eq!(decode_body(b"1\nhello\r\r\n"), Ok(vec!["1", "hello\r"]));

		let missing_terminator = decode_request("POST", POST_TWEET_ROUTE, b"1\nhello").unwrap_err();
		assert_eq!(missing_terminator, MalformedRequest::InvalidFraming);
		assert_malformed_contract(missing_terminator);

		let trailing_cr = decode_request("POST", POST_TWEET_ROUTE, b"1\nhello\r").unwrap_err();
		assert_eq!(trailing_cr, MalformedRequest::InvalidFraming);
		assert_malformed_contract(trailing_cr);

		let invalid_utf8 = decode_request("POST", POST_TWEET_ROUTE, b"1\n\xFF\n").unwrap_err();
		assert_eq!(invalid_utf8, MalformedRequest::InvalidUtf8);
		assert_malformed_contract(invalid_utf8);

		assert_eq!(
			decode_body(b"1\n\xFF\n").unwrap_err(),
			MalformedRequest::InvalidUtf8
		);
	}

	#[test]
	fn unsupported_methods_and_routes_are_malformed() {
		for method in ["GET", "PUT", "DELETE", "PATCH", "get", "post", ""] {
			let error = decode_request(method, POST_TWEET_ROUTE, b"1\nhello\n").unwrap_err();
			assert_eq!(error, MalformedRequest::UnsupportedMethodOrRoute);
			assert_malformed_contract(error);
		}

		let bad_paths = [
			"/api/unknown",
			"/api/post-tweet/",
			"/api/Post-Tweet",
			"/api/post-tweet?x=1",
			"/api//post-tweet",
			"api/post-tweet",
			"/",
			"",
		];
		for path in bad_paths {
			let error = decode_request("POST", path, b"1\nhello\n").unwrap_err();
			assert_eq!(error, MalformedRequest::UnsupportedMethodOrRoute);
			assert_malformed_contract(error);
		}

		for case in valid_cases() {
			let error = decode_request("GET", case.path, case.body.as_bytes()).unwrap_err();
			assert_eq!(error, MalformedRequest::UnsupportedMethodOrRoute);
			assert_malformed_contract(error);

			let uppercase_path = case.path.to_uppercase();
			let trailing_slash = format!("{}/", case.path);
			for bad_path in [uppercase_path.as_str(), trailing_slash.as_str()] {
				let error = decode_request("POST", bad_path, case.body.as_bytes()).unwrap_err();
				assert_eq!(error, MalformedRequest::UnsupportedMethodOrRoute);
				assert_malformed_contract(error);
			}
		}
	}

	// Mirrors ImplProofs.empty-body-rejected-with-exact-line-count.
	#[test]
	fn empty_body_is_zero_lines_and_rejected_by_every_endpoint() {
		assert_eq!(decode_body(b""), Ok(Vec::<&str>::new()));

		for endpoint in ALL_ENDPOINTS {
			let expected = match endpoint.line_rule() {
				LineRule::Fixed(expected) => MalformedRequest::WrongLineCount {
					expected,
					actual: 0,
				},
				LineRule::OneOrTwo => MalformedRequest::WrongLineCount {
					expected: 1,
					actual: 0,
				},
			};
			assert_eq!(
				expected_invalid_line_count(endpoint, 0),
				Some(expected.clone())
			);
			let error = decode_request(API_METHOD, endpoint.path(), b"").unwrap_err();
			assert_eq!(error, expected, "{}", endpoint.path());
			assert_malformed_contract(error);
		}

		// An empty token line is one decoded line, distinct from an empty body
		// and never treated as anonymous access.
		assert_eq!(decode_body(b"\n"), Ok(vec![""]));
		let empty_token = decode_request(API_METHOD, LOGOUT_ROUTE, b"\n").unwrap_err();
		assert_eq!(empty_token, MalformedRequest::InvalidToken);
		assert_ne!(
			empty_token,
			MalformedRequest::WrongLineCount {
				expected: 1,
				actual: 0,
			}
		);
		assert_malformed_contract(empty_token);

		let anonymous_line = decode_request(API_METHOD, GET_TWEET_ROUTE, b"\n").unwrap_err();
		assert_eq!(anonymous_line, MalformedRequest::InvalidTweetId);
		assert_malformed_contract(anonymous_line);
	}

	// Mirrors ImplProofs.request-body-line-count-matches-rule.
	#[test]
	fn line_count_rules_cover_every_endpoint() {
		for endpoint in ALL_ENDPOINTS {
			for actual in 0usize..=5 {
				let body = "1\n".repeat(actual);
				let fields = vec!["1"; actual];
				assert_eq!(decode_body(body.as_bytes()), Ok(fields));
				let result = decode_request(API_METHOD, endpoint.path(), body.as_bytes());
				match expected_invalid_line_count(endpoint, actual) {
					Some(expected) => {
						let error = result.expect_err("wrong line count must be malformed");
						assert_eq!(error, expected, "{} with {actual} lines", endpoint.path());
						assert_malformed_contract(error);
					}
					None => {
						assert!(
							result.is_ok(),
							"{} with {actual} lines should be accepted: {result:?}",
							endpoint.path()
						);
					}
				}
			}

			match endpoint.line_rule() {
				LineRule::Fixed(expected) => {
					let valid_body = "1\n".repeat(expected);
					assert_eq!(decode_body(valid_body.as_bytes()).unwrap().len(), expected);
					assert!(
						decode_request(API_METHOD, endpoint.path(), valid_body.as_bytes()).is_ok(),
						"{} should accept exactly {expected} lines",
						endpoint.path()
					);

					for actual in [expected - 1, expected + 1] {
						let body = "1\n".repeat(actual);
						let error = decode_request(API_METHOD, endpoint.path(), body.as_bytes())
							.unwrap_err();
						assert_eq!(
							error,
							MalformedRequest::WrongLineCount { expected, actual },
							"{} boundary {actual}",
							endpoint.path()
						);
						assert_malformed_contract(error);
					}

					let extra_terminator = format!("{valid_body}\n");
					assert_eq!(
						decode_body(extra_terminator.as_bytes()).unwrap().len(),
						expected + 1
					);
					let error =
						decode_request(API_METHOD, endpoint.path(), extra_terminator.as_bytes())
							.unwrap_err();
					assert_eq!(
						error,
						MalformedRequest::WrongLineCount {
							expected,
							actual: expected + 1,
						},
						"{} extra terminator",
						endpoint.path()
					);
					assert_malformed_contract(error);
				}
				LineRule::OneOrTwo => {
					for actual in [1usize, 2] {
						let body = "1\n".repeat(actual);
						assert_eq!(decode_body(body.as_bytes()).unwrap().len(), actual);
						assert!(
							decode_request(API_METHOD, endpoint.path(), body.as_bytes()).is_ok(),
							"{} should accept {actual} lines",
							endpoint.path()
						);
					}

					let zero = decode_request(API_METHOD, endpoint.path(), b"").unwrap_err();
					assert_eq!(
						zero,
						MalformedRequest::WrongLineCount {
							expected: 1,
							actual: 0,
						}
					);
					assert_malformed_contract(zero);

					for actual in [3usize, 4] {
						let body = "1\n".repeat(actual);
						let error = decode_request(API_METHOD, endpoint.path(), body.as_bytes())
							.unwrap_err();
						assert_eq!(
							error,
							MalformedRequest::WrongLineCount {
								expected: 2,
								actual,
							}
						);
						assert_malformed_contract(error);
					}

					let valid_two = "1\n1\n";
					let extra_terminator = format!("{valid_two}\n");
					assert_eq!(
						decode_body(extra_terminator.as_bytes()).unwrap(),
						vec!["1", "1", ""]
					);
					let error =
						decode_request(API_METHOD, endpoint.path(), extra_terminator.as_bytes())
							.unwrap_err();
					assert_eq!(
						error,
						MalformedRequest::WrongLineCount {
							expected: 2,
							actual: 3,
						}
					);
					assert_malformed_contract(error);

					assert_eq!(decode_body(b"1\n\n").unwrap(), vec!["1", ""]);
				}
			}
		}

		let two_empty_login =
			decode_request(API_METHOD, LOGIN_ROUTE, b"\n\n").expect("two empty login lines");
		assert_eq!(
			two_empty_login,
			Request::Login(LoginRequest {
				username: String::new(),
				password: String::new(),
			})
		);

		let one_line_logout = decode_request(API_METHOD, LOGOUT_ROUTE, b"\n").unwrap_err();
		assert_eq!(one_line_logout, MalformedRequest::InvalidToken);
		assert_malformed_contract(one_line_logout);

		let extra_separator =
			decode_request("POST", POST_TWEET_ROUTE, b"1\nhello\n\n").unwrap_err();
		assert_eq!(
			extra_separator,
			MalformedRequest::WrongLineCount {
				expected: 2,
				actual: 3,
			}
		);
		assert_malformed_contract(extra_separator);
	}

	#[test]
	fn numeric_fields_validate_boundaries_and_collapse() {
		let id_invalid = invalid_numeric_values((u128::from(u64::MAX) + 1).to_string());
		let mut limit_invalid = invalid_numeric_values((usize::MAX as u128 + 1).to_string());
		limit_invalid.extend(invalid_numeric_values(
			(MAX_TIMELINE_LIMIT as u128 + 1).to_string(),
		));
		limit_invalid.sort();
		limit_invalid.dedup();

		let token_cases: Vec<(&str, BodyBuilder)> = vec![
			(POST_TWEET_ROUTE, |v| format!("{v}\nhello\n")),
			(POST_REPLY_ROUTE, |v| format!("{v}\ntext\n2\n")),
			(DELETE_TWEET_ROUTE, |v| format!("{v}\n2\n")),
			(LIKE_TWEET_ROUTE, |v| format!("{v}\n2\n")),
			(UNLIKE_TWEET_ROUTE, |v| format!("{v}\n2\n")),
			(FOLLOW_USER_ROUTE, |v| format!("{v}\nbob\n")),
			(UNFOLLOW_USER_ROUTE, |v| format!("{v}\nbob\n")),
			(GET_TWEET_ROUTE, |v| format!("{v}\n7\n")),
			(GLOBAL_TIMELINE_ROUTE, |v| format!("{v}\n10\n")),
			(PRIVATE_TIMELINE_ROUTE, |v| format!("{v}\n10\n")),
			(LOGOUT_ROUTE, |v| format!("{v}\n")),
		];
		for (path, make_body) in token_cases {
			for value in &id_invalid {
				let body = make_body(value);
				let error = decode_request("POST", path, body.as_bytes()).unwrap_err();
				assert_eq!(
					error,
					MalformedRequest::InvalidToken,
					"{path} should reject token {value:?}"
				);
				assert_malformed_contract(error);
			}
		}

		let tweet_id_cases: Vec<(&str, BodyBuilder)> = vec![
			(GET_TWEET_ROUTE, |v| format!("{v}\n")),
			(GET_TWEET_ROUTE, |v| format!("1\n{v}\n")),
			(DELETE_TWEET_ROUTE, |v| format!("1\n{v}\n")),
			(LIKE_TWEET_ROUTE, |v| format!("1\n{v}\n")),
			(UNLIKE_TWEET_ROUTE, |v| format!("1\n{v}\n")),
			(POST_REPLY_ROUTE, |v| format!("1\ntext\n{v}\n")),
		];
		for (path, make_body) in tweet_id_cases {
			for value in &id_invalid {
				let body = make_body(value);
				let error = decode_request("POST", path, body.as_bytes()).unwrap_err();
				assert_eq!(
					error,
					MalformedRequest::InvalidTweetId,
					"{path} should reject tweet ID {value:?}"
				);
				assert_malformed_contract(error);
			}
		}

		let limit_cases: Vec<(&str, BodyBuilder)> = vec![
			(GLOBAL_TIMELINE_ROUTE, |v| format!("{v}\n")),
			(GLOBAL_TIMELINE_ROUTE, |v| format!("1\n{v}\n")),
			(PRIVATE_TIMELINE_ROUTE, |v| format!("1\n{v}\n")),
		];
		for (path, make_body) in limit_cases {
			for value in &limit_invalid {
				let body = make_body(value);
				let error = decode_request("POST", path, body.as_bytes()).unwrap_err();
				assert_eq!(
					error,
					MalformedRequest::InvalidLimit,
					"{path} should reject limit {value:?}"
				);
				assert_malformed_contract(error);
			}
		}

		assert_eq!(
			decode_request("POST", POST_TWEET_ROUTE, b"0007\nhello\n").unwrap(),
			Request::Post(PostTweet {
				token: SessionId::new(7),
				text: "hello".to_owned(),
			})
		);
		let long_zero = "0".repeat(1000);
		let body = format!("{long_zero}\nhello\n");
		assert_eq!(
			decode_request("POST", POST_TWEET_ROUTE, body.as_bytes()).unwrap(),
			Request::Post(PostTweet {
				token: SessionId::new(0),
				text: "hello".to_owned(),
			})
		);
		let max_token = u64::MAX.to_string();
		let body = format!("{max_token}\nhello\n");
		assert_eq!(
			decode_request("POST", POST_TWEET_ROUTE, body.as_bytes()).unwrap(),
			Request::Post(PostTweet {
				token: SessionId::new(u64::MAX),
				text: "hello".to_owned(),
			})
		);
		assert_eq!(
			decode_request("POST", LOGOUT_ROUTE, b"0000\n").unwrap(),
			Request::Logout(LogoutRequest {
				token: SessionId::new(0),
			})
		);

		assert_eq!(
			decode_request("POST", GET_TWEET_ROUTE, b"0007\n").unwrap(),
			Request::GetTweet(ReadTweet {
				token: None,
				tweet_id: TweetId::new(7),
			})
		);
		let max_id = u64::MAX.to_string();
		let body = format!("1\ntext\n{max_id}\n");
		assert_eq!(
			decode_request("POST", POST_REPLY_ROUTE, body.as_bytes()).unwrap(),
			Request::Reply(PostReply {
				token: SessionId::new(1),
				text: "text".to_owned(),
				parent: TweetId::new(u64::MAX),
			})
		);

		assert_eq!(
			decode_request("POST", GLOBAL_TIMELINE_ROUTE, b"0010\n").unwrap(),
			Request::GlobalTimeline(TimelineRequest::public(10))
		);
		let max_limit = MAX_TIMELINE_LIMIT.to_string();
		let body = format!("1\n{max_limit}\n");
		assert_eq!(
			decode_request("POST", PRIVATE_TIMELINE_ROUTE, body.as_bytes()).unwrap(),
			Request::PrivateTimeline(TimelineRequest::personal(
				SessionId::new(1),
				MAX_TIMELINE_LIMIT
			))
		);
		let above_cap = (MAX_TIMELINE_LIMIT + 1).to_string();
		let body = format!("1\n{above_cap}\n");
		let error = decode_request("POST", PRIVATE_TIMELINE_ROUTE, body.as_bytes()).unwrap_err();
		assert_eq!(error, MalformedRequest::InvalidLimit);
		assert_malformed_contract(error);
	}

	#[test]
	fn limit_bounds_cover_all_timeline_forms_and_leading_zeros() {
		let accepted = [0usize, 1, MAX_TIMELINE_LIMIT];
		let rejected = [
			MAX_TIMELINE_LIMIT
				.checked_add(1)
				.expect("test cap must leave room for an above-cap boundary"),
			usize::MAX,
		];

		for limit in accepted {
			assert_eq!(validate_limit_bounds(limit), Ok(()));
			let canonical = timeline_wire_forms(limit, &limit.to_string());
			let leading_zero = timeline_wire_forms(limit, &format!("000{limit}"));
			for (path, body, expected) in canonical.into_iter().chain(leading_zero) {
				assert_eq!(
					decode_request(API_METHOD, path, body.as_bytes()).unwrap(),
					expected
				);
				assert_eq!(validate_request_shape(&expected), Ok(()));
				let encoded = encode_request(&expected).expect("accepted limit should encode");
				assert_eq!(encoded.path, path);
				assert_eq!(
					decode_request(encoded.method, encoded.path, encoded.body.as_bytes()),
					Ok(expected)
				);
			}
		}

		for limit in rejected {
			let bounds_error = validate_limit_bounds(limit).unwrap_err();
			assert_eq!(bounds_error, MalformedRequest::InvalidLimit);
			assert_malformed_contract(bounds_error);

			let canonical = timeline_wire_forms(limit, &limit.to_string());
			let leading_zero = timeline_wire_forms(limit, &format!("000{limit}"));
			for (path, body, expected) in canonical.into_iter().chain(leading_zero) {
				let decode_error = decode_request(API_METHOD, path, body.as_bytes()).unwrap_err();
				assert_eq!(decode_error, MalformedRequest::InvalidLimit);
				assert_malformed_contract(decode_error);

				let shape_error = validate_request_shape(&expected).unwrap_err();
				assert_eq!(shape_error, MalformedRequest::InvalidLimit);
				assert_malformed_contract(shape_error);

				let encode_error = encode_request(&expected).unwrap_err();
				assert_eq!(encode_error, MalformedRequest::InvalidLimit);
				assert_malformed_contract(encode_error);
			}
		}
	}

	// Mirrors ImplProofs.tweet-id-parsing-boundaries.
	#[test]
	fn tweet_id_parsing_accepts_valid_values_and_leading_zeros() {
		let accepted = [
			("0", 0u64),
			("00", 0),
			("1", 1),
			("42", 42),
			(&(u64::MAX - 1).to_string(), u64::MAX - 1),
			(&u64::MAX.to_string(), u64::MAX),
		];
		for (field, value) in accepted {
			assert_eq!(
				parse_tweet_id(field),
				Ok(TweetId::new(value)),
				"parse_tweet_id({field:?})"
			);
		}

		let long_zero = "0".repeat(1000);
		let long_zero_prefix = format!("{long_zero}42");
		let leading_zero_cases = [
			("0007".to_owned(), 7u64),
			("0000".to_owned(), 0),
			(format!("000{}", u64::MAX), u64::MAX),
			(long_zero_prefix.clone(), 42),
		];
		for (field, value) in leading_zero_cases {
			assert_eq!(
				parse_tweet_id(&field),
				Ok(TweetId::new(value)),
				"parse_tweet_id({field:?})"
			);
		}

		let mut wire_cases: Vec<(u64, String)> = Vec::new();
		for value in [0u64, 1, 42, u64::MAX - 1, u64::MAX] {
			wire_cases.push((value, value.to_string()));
			wire_cases.push((value, format!("000{value}")));
		}
		wire_cases.push((42, long_zero_prefix));
		for (value, field) in wire_cases {
			for (path, body, expected) in tweet_id_wire_forms(value, &field) {
				assert_eq!(
					decode_request(API_METHOD, path, body.as_bytes()),
					Ok(expected),
					"{path} with tweet ID {body:?}"
				);
			}
		}
	}

	// Mirrors ImplProofs.tweet-id-parsing-boundaries.
	#[test]
	fn tweet_id_parsing_rejects_overflow_and_invalid_syntax() {
		let overflow = (u128::from(u64::MAX) + 1).to_string();
		assert_eq!(overflow, "18446744073709551616");
		let long_overflow = "9".repeat(1000);
		let mut invalid = vec![
			overflow.clone(),
			format!("000{overflow}"),
			u128::MAX.to_string(),
			long_overflow.clone(),
			format!("000{long_overflow}"),
		];
		for field in [
			"-1", "-0", "+1", "", " ", " 1", "1 ", "1.0", "abc", "１", "١",
		] {
			invalid.push(field.to_owned());
			if !field.is_empty() {
				invalid.push(format!("000{field}"));
			}
		}

		for field in &invalid {
			let error = parse_tweet_id(field).unwrap_err();
			assert_eq!(
				error,
				MalformedRequest::InvalidTweetId,
				"parse_tweet_id({field:?})"
			);
			assert_malformed_contract(error);

			for (path, body, _) in tweet_id_wire_forms(0, field) {
				let error = decode_request(API_METHOD, path, body.as_bytes()).unwrap_err();
				assert_eq!(
					error,
					MalformedRequest::InvalidTweetId,
					"{path} should reject tweet ID {field:?}"
				);
				assert_malformed_contract(error);
			}
		}
	}

	// Mirrors ImplProofs.token-parsing-boundaries.
	#[test]
	fn token_parsing_accepts_valid_values_and_leading_zeros() {
		let accepted = [
			("0", 0u64),
			("00", 0),
			("1", 1),
			("42", 42),
			(&(u64::MAX - 1).to_string(), u64::MAX - 1),
			(&u64::MAX.to_string(), u64::MAX),
		];
		for (field, value) in accepted {
			assert_eq!(
				parse_token(field),
				Ok(SessionId::new(value)),
				"parse_token({field:?})"
			);
		}

		let long_zero = "0".repeat(1000);
		let long_zero_prefix = format!("{long_zero}42");
		let leading_zero_cases = [
			("0007".to_owned(), 7u64),
			("0000".to_owned(), 0),
			(format!("000{}", u64::MAX), u64::MAX),
			(long_zero_prefix.clone(), 42),
		];
		for (field, value) in leading_zero_cases {
			assert_eq!(
				parse_token(&field),
				Ok(SessionId::new(value)),
				"parse_token({field:?})"
			);
		}

		let mut wire_cases: Vec<(u64, String)> = Vec::new();
		for value in [0u64, 1, 42, u64::MAX - 1, u64::MAX] {
			wire_cases.push((value, value.to_string()));
			wire_cases.push((value, format!("000{value}")));
		}
		wire_cases.push((42, long_zero_prefix));
		for (value, field) in wire_cases {
			for (path, body, expected) in token_wire_forms(value, &field) {
				assert_eq!(
					decode_request(API_METHOD, path, body.as_bytes()),
					Ok(expected),
					"{path} with token {body:?}"
				);
			}
		}
	}

	// Mirrors ImplProofs.token-parsing-boundaries.
	#[test]
	fn token_parsing_rejects_overflow_and_invalid_syntax() {
		let overflow = (u128::from(u64::MAX) + 1).to_string();
		assert_eq!(overflow, "18446744073709551616");
		let long_overflow = "9".repeat(1000);
		let mut invalid = vec![
			overflow.clone(),
			format!("000{overflow}"),
			u128::MAX.to_string(),
			long_overflow.clone(),
			format!("000{long_overflow}"),
		];
		for field in [
			"-1", "-0", "+1", "", " ", " 1", "1 ", "1.0", "abc", "１", "١",
		] {
			invalid.push(field.to_owned());
			if !field.is_empty() {
				invalid.push(format!("000{field}"));
			}
		}

		for field in &invalid {
			let error = parse_token(field).unwrap_err();
			assert_eq!(
				error,
				MalformedRequest::InvalidToken,
				"parse_token({field:?})"
			);
			assert_malformed_contract(error);

			for (path, body, _) in token_wire_forms(0, field) {
				let error = decode_request(API_METHOD, path, body.as_bytes()).unwrap_err();
				assert_eq!(
					error,
					MalformedRequest::InvalidToken,
					"{path} should reject token {field:?}"
				);
				assert_malformed_contract(error);
			}
		}
	}

	// Mirrors ImplProofs.token-parsing-boundaries.
	#[test]
	fn empty_token_line_is_never_anonymous() {
		let cases: [(&str, &str); 11] = [
			(POST_TWEET_ROUTE, "\nhello\n"),
			(POST_REPLY_ROUTE, "\ntext\n2\n"),
			(DELETE_TWEET_ROUTE, "\n2\n"),
			(LIKE_TWEET_ROUTE, "\n2\n"),
			(UNLIKE_TWEET_ROUTE, "\n2\n"),
			(FOLLOW_USER_ROUTE, "\nbob\n"),
			(UNFOLLOW_USER_ROUTE, "\nbob\n"),
			(GET_TWEET_ROUTE, "\n7\n"),
			(GLOBAL_TIMELINE_ROUTE, "\n10\n"),
			(PRIVATE_TIMELINE_ROUTE, "\n10\n"),
			(LOGOUT_ROUTE, "\n"),
		];
		for (path, body) in cases {
			let error = decode_request("POST", path, body.as_bytes()).unwrap_err();
			assert_eq!(error, MalformedRequest::InvalidToken, "{path}");
			assert_malformed_contract(error);
		}

		assert_eq!(
			decode_request("POST", GET_TWEET_ROUTE, b"7\n").unwrap(),
			Request::GetTweet(ReadTweet {
				token: None,
				tweet_id: TweetId::new(7),
			})
		);
		assert_eq!(
			decode_request("POST", GLOBAL_TIMELINE_ROUTE, b"10\n").unwrap(),
			Request::GlobalTimeline(TimelineRequest::public(10))
		);
	}

	#[test]
	fn free_text_and_credential_fields_accept_any_single_line_utf8() {
		let values = vec![
			String::new(),
			" ".to_owned(),
			" leading and trailing ".to_owned(),
			"héllo 😀 こんにちは".to_owned(),
			"nul \u{0000} tab \t end".to_owned(),
			"x".repeat(100_000),
		];

		for value in &values {
			let body = format!("1\n{value}\n");
			assert_eq!(
				decode_request("POST", POST_TWEET_ROUTE, body.as_bytes()).unwrap(),
				Request::Post(PostTweet {
					token: SessionId::new(1),
					text: value.clone(),
				})
			);

			let body = format!("1\n{value}\n2\n");
			assert_eq!(
				decode_request("POST", POST_REPLY_ROUTE, body.as_bytes()).unwrap(),
				Request::Reply(PostReply {
					token: SessionId::new(1),
					text: value.clone(),
					parent: TweetId::new(2),
				})
			);

			let body = format!("1\n{value}\n");
			assert_eq!(
				decode_request("POST", FOLLOW_USER_ROUTE, body.as_bytes()).unwrap(),
				Request::Follow(FollowUser {
					token: SessionId::new(1),
					followee: value.clone(),
				})
			);
			assert_eq!(
				decode_request("POST", UNFOLLOW_USER_ROUTE, body.as_bytes()).unwrap(),
				Request::Unfollow(UnfollowUser {
					token: SessionId::new(1),
					followee: value.clone(),
				})
			);

			let body = format!("{value}\n{value}\n");
			assert_eq!(
				decode_request("POST", LOGIN_ROUTE, body.as_bytes()).unwrap(),
				Request::Login(LoginRequest {
					username: value.clone(),
					password: value.clone(),
				})
			);
			assert_eq!(
				decode_request("POST", SIGNUP_ROUTE, body.as_bytes()).unwrap(),
				Request::Signup(SignupRequest {
					username: value.clone(),
					password: value.clone(),
				})
			);
		}

		assert_eq!(
			decode_request("POST", LOGIN_ROUTE, b"alice\n\n").unwrap(),
			Request::Login(LoginRequest {
				username: "alice".to_owned(),
				password: String::new(),
			})
		);
		assert_eq!(
			decode_request("POST", SIGNUP_ROUTE, b"\nsecret\n").unwrap(),
			Request::Signup(SignupRequest {
				username: String::new(),
				password: "secret".to_owned(),
			})
		);

		let split_line =
			decode_request("POST", POST_TWEET_ROUTE, b"1\nline one\nline two\n").unwrap_err();
		assert_eq!(
			split_line,
			MalformedRequest::WrongLineCount {
				expected: 2,
				actual: 3,
			}
		);
		assert_malformed_contract(split_line);
	}

	#[test]
	fn contradictory_typed_requests_are_malformed() {
		let sid = SessionId::new(1);
		let contradictory = vec![
			Request::GlobalTimeline(TimelineRequest {
				selection: TimelineSelection::Public,
				token: Some(sid),
				limit: 0,
			}),
			Request::GlobalTimeline(TimelineRequest {
				selection: TimelineSelection::AuthenticatedGlobal,
				token: None,
				limit: 10,
			}),
			Request::GlobalTimeline(TimelineRequest {
				selection: TimelineSelection::Personal,
				token: Some(sid),
				limit: 10,
			}),
			Request::GlobalTimeline(TimelineRequest {
				selection: TimelineSelection::Personal,
				token: None,
				limit: 10,
			}),
			Request::PrivateTimeline(TimelineRequest {
				selection: TimelineSelection::Personal,
				token: None,
				limit: 10,
			}),
			Request::PrivateTimeline(TimelineRequest {
				selection: TimelineSelection::Public,
				token: None,
				limit: 10,
			}),
			Request::PrivateTimeline(TimelineRequest {
				selection: TimelineSelection::Public,
				token: Some(sid),
				limit: 10,
			}),
			Request::PrivateTimeline(TimelineRequest {
				selection: TimelineSelection::AuthenticatedGlobal,
				token: Some(sid),
				limit: 10,
			}),
			Request::PrivateTimeline(TimelineRequest {
				selection: TimelineSelection::AuthenticatedGlobal,
				token: None,
				limit: 10,
			}),
		];

		for request in contradictory {
			let error = validate_request_shape(&request).unwrap_err();
			assert!(
				matches!(
					error,
					MalformedRequest::ContradictorySession | MalformedRequest::InvalidSelection
				),
				"unexpected structural error {error:?}"
			);
			assert_malformed_contract(error);

			let encode_error = encode_request(&request).unwrap_err();
			assert!(
				matches!(
					encode_error,
					MalformedRequest::ContradictorySession | MalformedRequest::InvalidSelection
				),
				"unexpected encoder error {encode_error:?}"
			);
			assert_malformed_contract(encode_error);
		}
	}

	#[test]
	fn encode_request_rejects_multiline_text_fields() {
		let sid = SessionId::new(1);
		let requests = [
			Request::Post(PostTweet {
				token: sid,
				text: "line one\nline two".to_owned(),
			}),
			Request::Reply(PostReply {
				token: sid,
				text: "line one\nline two".to_owned(),
				parent: TweetId::new(2),
			}),
			Request::Follow(FollowUser {
				token: sid,
				followee: "line one\nline two".to_owned(),
			}),
			Request::Unfollow(UnfollowUser {
				token: sid,
				followee: "line one\nline two".to_owned(),
			}),
			Request::Login(LoginRequest {
				username: "line one\nline two".to_owned(),
				password: "secret".to_owned(),
			}),
			Request::Login(LoginRequest {
				username: "alice".to_owned(),
				password: "line one\nline two".to_owned(),
			}),
			Request::Signup(SignupRequest {
				username: "line one\nline two".to_owned(),
				password: "secret".to_owned(),
			}),
			Request::Signup(SignupRequest {
				username: "alice".to_owned(),
				password: "line one\nline two".to_owned(),
			}),
		];

		for request in requests {
			let shape = validate_request_shape(&request).unwrap_err();
			assert_eq!(shape, MalformedRequest::InvalidFraming);
			assert_malformed_contract(shape);

			let encode = encode_request(&request).unwrap_err();
			assert_eq!(encode, MalformedRequest::InvalidFraming);
			assert_malformed_contract(encode);
		}
	}

	#[test]
	fn all_malformed_causes_collapse_to_one_response() {
		let causes = vec![
			MalformedRequest::UnsupportedMethodOrRoute,
			MalformedRequest::WrongLineCount {
				expected: 1,
				actual: 0,
			},
			MalformedRequest::WrongLineCount {
				expected: 2,
				actual: 7,
			},
			MalformedRequest::InvalidUtf8,
			MalformedRequest::InvalidFraming,
			MalformedRequest::InvalidToken,
			MalformedRequest::InvalidTweetId,
			MalformedRequest::InvalidLimit,
			MalformedRequest::InvalidSelection,
			MalformedRequest::ContradictorySession,
		];

		for cause in causes {
			let error = ValidationError::Malformed(cause);
			assert_eq!(error.wire_error(), WireError::Malformed);
			let response = error.response();
			assert_eq!(response, MALFORMED_RESPONSE);
			assert_ne!(response.status, 200);
			assert_ne!(response.status, 401);
			assert_ne!(response.status, 403);
		}
	}

	#[test]
	fn failure_classes_map_to_exact_status_and_body() {
		let mappings = [
			(
				WireError::Malformed,
				400u16,
				"{\"error\": \"malformed_request\"}",
			),
			(
				WireError::SignupFailed,
				400,
				"{\"error\": \"signup_failed\"}",
			),
			(WireError::LoginFailed, 401, "{\"error\": \"login_failed\"}"),
			(
				WireError::SessionExpired,
				401,
				"{\"error\": \"session_expired\"}",
			),
			(
				WireError::AccessDenied,
				403,
				"{\"error\": \"access_denied\"}",
			),
		];

		for (failure, status, body) in mappings {
			let response = failure.response();
			assert_eq!(
				response,
				ErrorResponse {
					status,
					content_type: JSON_CONTENT_TYPE,
					body,
				}
			);
			assert_eq!(response.content_type, "application/json");
			assert_ne!(response.status, 200);
			assert!(response.body.starts_with("{\"error\": \""));
			assert!(response.body.ends_with("\"}"));
		}
	}

	struct PanicWorld;

	impl SessionLookup for PanicWorld {
		type Account = ();

		fn session_status(&self, _sid: SessionId) -> SessionStatus {
			panic!("malformed request must not inspect session state")
		}

		fn account_at(&self, _username: &str) -> Option<()> {
			panic!("malformed request must not inspect accounts")
		}
	}

	impl TimelineReadWorld for PanicWorld {
		fn post_at(&self, _id: TweetId) -> Option<PostView<'_>> {
			panic!("malformed request must not inspect posts")
		}

		fn follows(&self, _follower: &str, _followee: &str) -> bool {
			panic!("malformed request must not inspect follows")
		}
	}

	#[derive(Debug, Clone, Copy)]
	enum MalformedShape {
		WrongLineCount,
		InvalidToken,
		InvalidTweetId,
		InvalidFraming,
		InvalidUtf8,
		UnsupportedMethod,
		UnsupportedRoute,
	}

	impl MalformedShape {
		fn input(self) -> (&'static str, &'static str, &'static [u8], MalformedRequest) {
			match self {
				Self::WrongLineCount => (
					API_METHOD,
					POST_REPLY_ROUTE,
					b"1\nhello\n",
					MalformedRequest::WrongLineCount {
						expected: 3,
						actual: 2,
					},
				),
				Self::InvalidToken => (
					API_METHOD,
					POST_REPLY_ROUTE,
					b"abc\nhello\n1\n",
					MalformedRequest::InvalidToken,
				),
				Self::InvalidTweetId => (
					API_METHOD,
					POST_REPLY_ROUTE,
					b"1\nhello\nabc\n",
					MalformedRequest::InvalidTweetId,
				),
				Self::InvalidFraming => (
					API_METHOD,
					POST_REPLY_ROUTE,
					b"1\nhello\n1",
					MalformedRequest::InvalidFraming,
				),
				Self::InvalidUtf8 => (
					API_METHOD,
					POST_REPLY_ROUTE,
					b"1\n\xFF\n1\n",
					MalformedRequest::InvalidUtf8,
				),
				Self::UnsupportedMethod => (
					"GET",
					POST_REPLY_ROUTE,
					b"1\nhello\n1\n",
					MalformedRequest::UnsupportedMethodOrRoute,
				),
				Self::UnsupportedRoute => (
					API_METHOD,
					"/api/unknown",
					b"1\nhello\n1\n",
					MalformedRequest::UnsupportedMethodOrRoute,
				),
			}
		}
	}

	impl Arbitrary for MalformedShape {
		fn arbitrary(g: &mut Gen) -> Self {
			match *g
				.choose(&[0u8, 1, 2, 3, 4, 5, 6])
				.expect("malformed shape table is non-empty")
			{
				0 => Self::WrongLineCount,
				1 => Self::InvalidToken,
				2 => Self::InvalidTweetId,
				3 => Self::InvalidFraming,
				4 => Self::InvalidUtf8,
				5 => Self::UnsupportedMethod,
				_ => Self::UnsupportedRoute,
			}
		}

		fn shrink(&self) -> Box<dyn Iterator<Item = Self>> {
			empty_shrinker()
		}
	}

	#[test]
	fn malformed_requests_never_reach_the_world_or_mutate_it() {
		let world = PanicWorld;
		for shape in [
			MalformedShape::WrongLineCount,
			MalformedShape::InvalidToken,
			MalformedShape::InvalidTweetId,
			MalformedShape::InvalidFraming,
			MalformedShape::InvalidUtf8,
			MalformedShape::UnsupportedMethod,
			MalformedShape::UnsupportedRoute,
		] {
			let (method, path, body, cause) = shape.input();
			let result: Result<(), ValidationError> =
				run_validation(method, path, body, &world, |_, _| {
					panic!("malformed request must not reach semantic validation")
				});
			let error = result.unwrap_err();
			assert_eq!(error, ValidationError::Malformed(cause));
			assert_eq!(error.response(), MALFORMED_RESPONSE);
		}
	}

	#[test]
	fn above_cap_limit_is_malformed_before_session_lookup() {
		let world = PanicWorld;
		let sid = SessionId::new(1);
		let limit = MAX_TIMELINE_LIMIT + 1;
		let forms = timeline_wire_forms(limit, &limit.to_string());
		for (path, body, _) in forms {
			let calls = Cell::new(0usize);
			let result: Result<(), ValidationError> =
				run_validation(API_METHOD, path, body.as_bytes(), &world, |world, _| {
					calls.set(calls.get() + 1);
					let _ = world.session_status(sid);
					Ok(())
				});
			assert_eq!(calls.get(), 0);
			let error = result.unwrap_err();
			assert_eq!(
				error,
				ValidationError::Malformed(MalformedRequest::InvalidLimit)
			);
			assert_eq!(error.response(), MALFORMED_RESPONSE);
		}
	}

	#[test]
	fn semantic_failures_map_through_the_shared_contract() {
		let world = PanicWorld;
		let cases = [
			(SemanticError::Expired, SESSION_EXPIRED_RESPONSE),
			(
				SemanticError::Denied(DenialReason::ParentUnreadable),
				ACCESS_DENIED_RESPONSE,
			),
			(
				SemanticError::Denied(DenialReason::TargetUnreadable),
				ACCESS_DENIED_RESPONSE,
			),
			(SemanticError::LoginFailed, LOGIN_FAILED_RESPONSE),
			(SemanticError::SignupFailed, SIGNUP_FAILED_RESPONSE),
		];

		for (error, expected) in cases {
			let result: Result<(), ValidationError> = run_validation(
				API_METHOD,
				POST_TWEET_ROUTE,
				b"1\nhello\n",
				&world,
				|_, _| Err(error),
			);
			assert_eq!(result.unwrap_err().response(), expected);
		}
	}

	#[derive(Debug, Clone, PartialEq, Eq)]
	struct RecordedPost {
		author: String,
		visibility: Visibility,
		status: PostStatus,
	}

	#[derive(Debug, Clone, PartialEq, Eq)]
	struct WorldSnapshot {
		status: SessionStatus,
		account_present: bool,
		post: Option<RecordedPost>,
		follow_result: bool,
	}

	struct RecordingWorld {
		status: SessionStatus,
		account_present: bool,
		post: Option<RecordedPost>,
		follow_result: bool,
		reads: Cell<usize>,
		mutations: Cell<usize>,
	}

	impl RecordingWorld {
		fn new(
			status: SessionStatus,
			account_present: bool,
			post: Option<RecordedPost>,
			follow_result: bool,
		) -> Self {
			Self {
				status,
				account_present,
				post,
				follow_result,
				reads: Cell::new(0),
				mutations: Cell::new(0),
			}
		}

		fn snapshot(&self) -> WorldSnapshot {
			WorldSnapshot {
				status: self.status.clone(),
				account_present: self.account_present,
				post: self.post.clone(),
				follow_result: self.follow_result,
			}
		}

		fn accepting() -> Self {
			Self::new(
				SessionStatus::Active("alice".to_owned()),
				true,
				Some(RecordedPost {
					author: "alice".to_owned(),
					visibility: Visibility::Everyone,
					status: PostStatus::Live,
				}),
				true,
			)
		}

		fn denying() -> Self {
			Self::new(SessionStatus::Active("alice".to_owned()), true, None, false)
		}

		fn expiring() -> Self {
			Self::new(SessionStatus::Unused, false, None, false)
		}
	}

	impl SessionLookup for RecordingWorld {
		type Account = u8;

		fn session_status(&self, _sid: SessionId) -> SessionStatus {
			self.reads.set(self.reads.get() + 1);
			self.status.clone()
		}

		fn account_at(&self, _username: &str) -> Option<u8> {
			self.reads.set(self.reads.get() + 1);
			self.account_present.then_some(0)
		}
	}

	impl TimelineReadWorld for RecordingWorld {
		fn post_at(&self, _id: TweetId) -> Option<PostView<'_>> {
			self.reads.set(self.reads.get() + 1);
			self.post.as_ref().map(|post| PostView {
				author: &post.author,
				visibility: post.visibility,
				status: post.status,
			})
		}

		fn follows(&self, _follower: &str, _followee: &str) -> bool {
			self.reads.set(self.reads.get() + 1);
			self.follow_result
		}
	}

	fn run_semantic_validation(
		world: &RecordingWorld,
		request: &Request,
	) -> Result<(), SemanticError> {
		match request {
			Request::Post(request) => validate_post(world, request).map(|_| ()),
			Request::Reply(request) => validate_reply(world, request).map(|_| ()),
			Request::Delete(request) => validate_delete(world, request).map(|_| ()),
			Request::Like(request) => validate_like(world, request).map(|_| ()),
			Request::Unlike(request) => validate_unlike(world, request).map(|_| ()),
			Request::Follow(request) => validate_follow(world, request).map(|_| ()),
			Request::Unfollow(request) => validate_unfollow(world, request).map(|_| ()),
			Request::GetTweet(request) => validate_read_tweet(world, request).map(|_| ()),
			Request::GlobalTimeline(request) | Request::PrivateTimeline(request) => {
				validate_timeline(world, request).map(|_| ())
			}
			Request::Login(_) | Request::Signup(_) | Request::Logout(_) => Ok(()),
		}
	}

	#[derive(Debug, Clone, Copy)]
	struct ReplyPost {
		visibility: Visibility,
		status: PostStatus,
	}

	#[derive(Debug, Clone)]
	struct ReplyWorld {
		status: SessionStatus,
		account_present: bool,
		post: Option<ReplyPost>,
		follow_result: bool,
	}

	impl ReplyWorld {
		fn session_valid(&self) -> bool {
			matches!(&self.status, SessionStatus::Active(user) if user == "alice")
				&& self.account_present
		}

		fn parent_readable(&self) -> bool {
			matches!(
				self.post,
				Some(post)
					if post.status == PostStatus::Live
						&& (post.visibility == Visibility::Everyone || self.follow_result)
			)
		}

		fn expected_reply_semantic(&self) -> Result<(), SemanticError> {
			if !self.session_valid() {
				Err(SemanticError::Expired)
			} else if !self.parent_readable() {
				Err(SemanticError::Denied(DenialReason::ParentUnreadable))
			} else {
				Ok(())
			}
		}
	}

	impl SessionLookup for ReplyWorld {
		type Account = u8;

		fn session_status(&self, sid: SessionId) -> SessionStatus {
			if sid == SessionId::new(1) {
				self.status.clone()
			} else {
				SessionStatus::Unused
			}
		}

		fn account_at(&self, username: &str) -> Option<u8> {
			if username == "alice" && self.account_present {
				Some(0)
			} else {
				None
			}
		}
	}

	impl TimelineReadWorld for ReplyWorld {
		fn post_at(&self, id: TweetId) -> Option<PostView<'_>> {
			if id == TweetId::new(1) {
				self.post.map(|post| PostView {
					author: "bob",
					visibility: post.visibility,
					status: post.status,
				})
			} else {
				None
			}
		}

		fn follows(&self, follower: &str, followee: &str) -> bool {
			self.follow_result && follower == "alice" && followee == "bob"
		}
	}

	impl Arbitrary for ReplyWorld {
		fn arbitrary(g: &mut Gen) -> Self {
			let status = match *g
				.choose(&[0u8, 1, 2, 3])
				.expect("reply session status table is non-empty")
			{
				0 => SessionStatus::Unused,
				1 => SessionStatus::Revoked,
				2 => SessionStatus::Active("alice".to_owned()),
				_ => SessionStatus::Active("bob".to_owned()),
			};
			let post = match *g
				.choose(&[0u8, 1, 2, 3, 4])
				.expect("reply post table is non-empty")
			{
				0 => None,
				1 => Some(ReplyPost {
					visibility: Visibility::Everyone,
					status: PostStatus::Live,
				}),
				2 => Some(ReplyPost {
					visibility: Visibility::FollowersOnly,
					status: PostStatus::Live,
				}),
				3 => Some(ReplyPost {
					visibility: Visibility::Everyone,
					status: PostStatus::Deleted,
				}),
				_ => Some(ReplyPost {
					visibility: Visibility::FollowersOnly,
					status: PostStatus::Deleted,
				}),
			};
			Self {
				status,
				account_present: bool::arbitrary(g),
				post,
				follow_result: bool::arbitrary(g),
			}
		}

		fn shrink(&self) -> Box<dyn Iterator<Item = Self>> {
			empty_shrinker()
		}
	}

	fn run_reply_pipeline(
		world: &ReplyWorld,
		method: &str,
		path: &str,
		body: &[u8],
	) -> Result<(), ValidationError> {
		run_validation(
			method,
			path,
			body,
			world,
			|world: &ReplyWorld, request: &Request| match request {
				Request::Reply(request) => validate_reply(world, request).map(|_| ()),
				_ => panic!("reply route must decode to a reply request"),
			},
		)
	}

	impl Arbitrary for DenialReason {
		fn arbitrary(g: &mut Gen) -> Self {
			match *g
				.choose(&[0u8, 1, 2, 3])
				.expect("denial reason table is non-empty")
			{
				0 => DenialReason::ParentUnreadable,
				1 => DenialReason::PostMissing,
				2 => DenialReason::NotAuthor,
				_ => DenialReason::TargetUnreadable,
			}
		}

		fn shrink(&self) -> Box<dyn Iterator<Item = Self>> {
			empty_shrinker()
		}
	}

	impl Arbitrary for SemanticError {
		fn arbitrary(g: &mut Gen) -> Self {
			match *g
				.choose(&[0u8, 1, 2, 3])
				.expect("spec failure table is non-empty")
			{
				0 => SemanticError::Expired,
				1 => SemanticError::Denied(DenialReason::arbitrary(g)),
				2 => SemanticError::LoginFailed,
				_ => SemanticError::SignupFailed,
			}
		}

		fn shrink(&self) -> Box<dyn Iterator<Item = Self>> {
			empty_shrinker()
		}
	}

	impl Arbitrary for MalformedRequest {
		fn arbitrary(g: &mut Gen) -> Self {
			match *g
				.choose(&[0u8, 1, 2, 3, 4, 5, 6, 7, 8])
				.expect("malformed cause table is non-empty")
			{
				0 => MalformedRequest::UnsupportedMethodOrRoute,
				1 => MalformedRequest::WrongLineCount {
					expected: usize::arbitrary(g),
					actual: usize::arbitrary(g),
				},
				2 => MalformedRequest::InvalidUtf8,
				3 => MalformedRequest::InvalidFraming,
				4 => MalformedRequest::InvalidToken,
				5 => MalformedRequest::InvalidTweetId,
				6 => MalformedRequest::InvalidLimit,
				7 => MalformedRequest::InvalidSelection,
				_ => MalformedRequest::ContradictorySession,
			}
		}

		fn shrink(&self) -> Box<dyn Iterator<Item = Self>> {
			empty_shrinker()
		}
	}

	impl Arbitrary for ValidationError {
		fn arbitrary(g: &mut Gen) -> Self {
			match *g
				.choose(&[0u8, 1])
				.expect("validation error table is non-empty")
			{
				0 => ValidationError::Malformed(MalformedRequest::arbitrary(g)),
				_ => ValidationError::Semantic(SemanticError::arbitrary(g)),
			}
		}

		fn shrink(&self) -> Box<dyn Iterator<Item = Self>> {
			empty_shrinker()
		}
	}

	impl Arbitrary for WireError {
		fn arbitrary(g: &mut Gen) -> Self {
			match *g
				.choose(&[0u8, 1, 2, 3, 4])
				.expect("wire error table is non-empty")
			{
				0 => WireError::Malformed,
				1 => WireError::SignupFailed,
				2 => WireError::LoginFailed,
				3 => WireError::SessionExpired,
				_ => WireError::AccessDenied,
			}
		}

		fn shrink(&self) -> Box<dyn Iterator<Item = Self>> {
			empty_shrinker()
		}
	}

	fn expected_spec_failure_response(error: SemanticError) -> ErrorResponse {
		match error {
			SemanticError::Expired => SESSION_EXPIRED_RESPONSE,
			SemanticError::Denied(_) => ACCESS_DENIED_RESPONSE,
			SemanticError::LoginFailed => LOGIN_FAILED_RESPONSE,
			SemanticError::SignupFailed => SIGNUP_FAILED_RESPONSE,
		}
	}

	fn expected_spec_failure_wire(error: SemanticError) -> WireError {
		match error {
			SemanticError::Expired => WireError::SessionExpired,
			SemanticError::Denied(_) => WireError::AccessDenied,
			SemanticError::LoginFailed => WireError::LoginFailed,
			SemanticError::SignupFailed => WireError::SignupFailed,
		}
	}

	fn expected_wire_response(wire: WireError) -> ErrorResponse {
		match wire {
			WireError::Malformed => MALFORMED_RESPONSE,
			WireError::SignupFailed => SIGNUP_FAILED_RESPONSE,
			WireError::LoginFailed => LOGIN_FAILED_RESPONSE,
			WireError::SessionExpired => SESSION_EXPIRED_RESPONSE,
			WireError::AccessDenied => ACCESS_DENIED_RESPONSE,
		}
	}

	fn expected_validation_wire(error: &ValidationError) -> WireError {
		match error {
			ValidationError::Malformed(_) => WireError::Malformed,
			ValidationError::Semantic(error) => expected_spec_failure_wire(*error),
		}
	}

	// Mirrors ImplProofs.spec-failure-wire-mapping, including the wire class.
	// The Denied branch quantifies every DenialReason, so denial-reason
	// collapse has no separate property.
	#[quickcheck]
	fn prop_spec_failure_response_mapping(error: SemanticError) -> bool {
		let validation = ValidationError::Semantic(error);
		let wire = validation.wire_error();
		let response = validation.response();
		let expected_wire = expected_spec_failure_wire(error);
		let expected = expected_spec_failure_response(error);

		wire == expected_wire
			&& response == expected
			&& response.content_type == JSON_CONTENT_TYPE
			&& response.status != 200
	}

	// Implementation-level extension: malformed requests are not spec
	// outcomes, so no ImplProofs theorem mirrors this property.
	#[quickcheck]
	fn prop_all_malformed_causes_collapse(cause: MalformedRequest) -> bool {
		let validation = ValidationError::Malformed(cause.clone());
		let response = validation.response();

		validation.wire_error() == WireError::Malformed
			&& cause.wire_error() == WireError::Malformed
			&& response == MALFORMED_RESPONSE
			&& response.status == 400
			&& response.content_type == JSON_CONTENT_TYPE
			&& response.body == "{\"error\": \"malformed_request\"}"
			&& !matches!(response.status, 401 | 403)
	}

	// Implementation-level extension for malformed_error and spec-derived
	// classes together: every failure class maps to its exact response.
	#[quickcheck]
	fn prop_every_failure_class_maps_to_exact_response(error: ValidationError) -> bool {
		let wire = error.wire_error();
		let response = error.response();
		let expected_wire = expected_validation_wire(&error);
		let expected = expected_wire_response(expected_wire);

		wire == expected_wire
			&& wire.response() == response
			&& response == expected
			&& response.content_type == JSON_CONTENT_TYPE
	}

	// Exact wire-class response table including malformed_request.
	#[quickcheck]
	fn prop_wire_error_response_mapping(wire: WireError) -> bool {
		let response = wire.response();
		let expected = expected_wire_response(wire);

		response == expected
			&& response.content_type == JSON_CONTENT_TYPE
			&& response.status != 200
			&& response.body.starts_with("{\"error\": \"")
			&& response.body.ends_with("\"}")
	}

	// No failure class may produce an error body with a success status.
	#[quickcheck]
	fn prop_failures_never_use_success_status(error: ValidationError) -> bool {
		let response = error.response();
		!(200..300).contains(&response.status)
			&& matches!(response.status, 400 | 401 | 403)
			&& response.content_type == JSON_CONTENT_TYPE
			&& response.body.starts_with("{\"error\": \"")
			&& response.body.ends_with("\"}")
	}

	// Implementation-level round-trip contract for the shared encoder and
	// decoder; the spec only fixes request line shapes, not malformed wire
	// handling, so no ImplProofs theorem mirrors this property.
	#[quickcheck]
	fn prop_valid_request_roundtrip(request: Request) -> bool {
		let Ok(encoded) = encode_request(&request) else {
			return false;
		};
		let decoded = decode_request(encoded.method, encoded.path, encoded.body.as_bytes());
		let canonical_shape = validate_request_shape(&request) == Ok(());

		encoded.method == API_METHOD
			&& encoded.path == expected_route(&request)
			&& encoded.body.ends_with("\r\n")
			&& has_crlf_line_endings(&encoded.body)
			&& decoded == Ok(request)
			&& canonical_shape
	}

	// Mirrors ImplProofs.empty-body-rejected-with-exact-line-count.
	#[quickcheck]
	fn prop_empty_body_is_rejected_with_exact_line_count(endpoint: Endpoint) -> bool {
		let expected =
			expected_invalid_line_count(endpoint, 0).expect("no endpoint accepts a zero-line body");
		let decoded = decode_body(b"");
		let result = decode_request(API_METHOD, endpoint.path(), b"");
		let response = ValidationError::Malformed(expected.clone()).response();

		decoded == Ok(Vec::<&str>::new())
			&& result == Err(expected)
			&& response == MALFORMED_RESPONSE
			&& response.status == 400
			&& response.content_type == JSON_CONTENT_TYPE
			&& response.body == "{\"error\": \"malformed_request\"}"
	}

	// Mirrors ImplProofs.request-body-line-count-matches-rule.
	#[quickcheck]
	fn prop_line_count_rules(endpoint: Endpoint, SmallLineCount(actual): SmallLineCount) -> bool {
		let expected_fields = vec!["1"; actual];
		let expected_error = expected_invalid_line_count(endpoint, actual);

		["\n", "\r\n"].into_iter().all(|terminator| {
			let body = format!("1{terminator}").repeat(actual);
			let decoded = decode_body(body.as_bytes());
			let result = decode_request(API_METHOD, endpoint.path(), body.as_bytes());
			match &expected_error {
				Some(cause) => {
					decoded == Ok(expected_fields.clone()) && result == Err(cause.clone())
				}
				None => decoded == Ok(expected_fields.clone()) && result.is_ok(),
			}
		})
	}

	// Implementation-level decimal boundary contract for the shared decoder.
	#[quickcheck]
	fn prop_decimal_boundary_rules(kind: DecimalFieldKind, value: u64) -> bool {
		let expected_invalid = match kind {
			DecimalFieldKind::Token => MalformedRequest::InvalidToken,
			DecimalFieldKind::TweetId => MalformedRequest::InvalidTweetId,
			DecimalFieldKind::Limit => MalformedRequest::InvalidLimit,
		};
		let canonical = match kind {
			DecimalFieldKind::Limit => (value % (MAX_TIMELINE_LIMIT as u64 + 1)).to_string(),
			_ => value.to_string(),
		};
		let max = match kind {
			DecimalFieldKind::Limit => MAX_TIMELINE_LIMIT.to_string(),
			_ => u64::MAX.to_string(),
		};
		let overflow = match kind {
			DecimalFieldKind::Limit => (MAX_TIMELINE_LIMIT as u128 + 1).to_string(),
			_ => (u128::from(u64::MAX) + 1).to_string(),
		};
		let leading_zero = format!("000{canonical}");
		let invalid_values = [
			String::new(),
			" ".to_owned(),
			"\t".to_owned(),
			"\u{00A0}".to_owned(),
			" 1".to_owned(),
			"1 ".to_owned(),
			"+1".to_owned(),
			"-1".to_owned(),
			"1.0".to_owned(),
			"abc".to_owned(),
			"１".to_owned(),
			"١".to_owned(),
			"²".to_owned(),
			"1\u{200B}".to_owned(),
		];

		let accepted = numeric_bodies(kind, &canonical)
			.into_iter()
			.chain(numeric_bodies(kind, &leading_zero))
			.chain(numeric_bodies(kind, &max))
			.all(|(path, body)| decode_request(API_METHOD, path, body.as_bytes()).is_ok());
		if !accepted {
			return false;
		}

		let overflow_rejected = numeric_bodies(kind, &overflow).iter().all(|(path, body)| {
			decode_request(API_METHOD, path, body.as_bytes()).unwrap_err() == expected_invalid
		});
		if !overflow_rejected {
			return false;
		}

		invalid_values.iter().all(|invalid| {
			numeric_bodies(kind, invalid).iter().all(|(path, body)| {
				decode_request(API_METHOD, path, body.as_bytes()).unwrap_err() == expected_invalid
			})
		})
	}

	// Mirrors ImplProofs.tweet-id-parsing-boundaries.
	#[quickcheck]
	fn prop_tweet_id_parse_boundaries(value: u64, zero_count: u8) -> bool {
		let zeros = "0".repeat(zero_count as usize);
		let canonical = value.to_string();
		let leading_zero = format!("{zeros}{canonical}");
		let max = u64::MAX.to_string();
		let max_leading_zero = format!("{zeros}{max}");
		let overflow = (u128::from(u64::MAX) + 1).to_string();
		let overflow_with_zeros = format!("{zeros}{overflow}");
		let invalid_syntax = [
			"-1", "-0", "+1", "", " ", " 1", "1 ", "1.0", "abc", "１", "١",
		];
		let invalid: Vec<String> = invalid_syntax
			.iter()
			.flat_map(|field| {
				let prefixed = (!field.is_empty()).then(|| format!("{zeros}{field}"));
				std::iter::once((*field).to_owned()).chain(prefixed)
			})
			.collect();

		let direct = parse_tweet_id(&canonical) == Ok(TweetId::new(value))
			&& parse_tweet_id(&leading_zero) == Ok(TweetId::new(value))
			&& parse_tweet_id(&max) == Ok(TweetId::new(u64::MAX))
			&& parse_tweet_id(&max_leading_zero) == Ok(TweetId::new(u64::MAX))
			&& parse_tweet_id(&overflow) == Err(MalformedRequest::InvalidTweetId)
			&& parse_tweet_id(&overflow_with_zeros) == Err(MalformedRequest::InvalidTweetId)
			&& invalid
				.iter()
				.all(|field| parse_tweet_id(field) == Err(MalformedRequest::InvalidTweetId));
		if !direct {
			return false;
		}

		let accepted = [canonical.as_str(), leading_zero.as_str()]
			.into_iter()
			.all(|field| {
				tweet_id_wire_forms(value, field)
					.into_iter()
					.all(|(path, body, expected)| {
						decode_request(API_METHOD, path, body.as_bytes()) == Ok(expected)
					})
			}) && [max.as_str(), max_leading_zero.as_str()]
			.into_iter()
			.all(|field| {
				tweet_id_wire_forms(u64::MAX, field)
					.into_iter()
					.all(|(path, body, expected)| {
						decode_request(API_METHOD, path, body.as_bytes()) == Ok(expected)
					})
			});
		if !accepted {
			return false;
		}

		let malformed_response =
			ValidationError::Malformed(MalformedRequest::InvalidTweetId).response();
		malformed_response == MALFORMED_RESPONSE
			&& [overflow.as_str(), overflow_with_zeros.as_str()]
				.into_iter()
				.chain(invalid.iter().map(String::as_str))
				.all(|field| {
					tweet_id_wire_forms(value, field)
						.into_iter()
						.all(|(path, body, _)| {
							let error =
								decode_request(API_METHOD, path, body.as_bytes()).unwrap_err();
							error == MalformedRequest::InvalidTweetId
								&& ValidationError::Malformed(error).response()
									== MALFORMED_RESPONSE
						})
				})
	}

	// Mirrors ImplProofs.token-parsing-boundaries.
	#[quickcheck]
	fn prop_token_parse_boundaries(value: u64, zero_count: u8) -> bool {
		let zeros = "0".repeat(zero_count as usize);
		let canonical = value.to_string();
		let leading_zero = format!("{zeros}{canonical}");
		let max = u64::MAX.to_string();
		let max_leading_zero = format!("{zeros}{max}");
		let overflow = (u128::from(u64::MAX) + 1).to_string();
		let overflow_with_zeros = format!("{zeros}{overflow}");
		let invalid_syntax = [
			"-1", "-0", "+1", "", " ", " 1", "1 ", "1.0", "abc", "１", "١",
		];
		let invalid: Vec<String> = invalid_syntax
			.iter()
			.flat_map(|field| {
				let prefixed = (!field.is_empty()).then(|| format!("{zeros}{field}"));
				std::iter::once((*field).to_owned()).chain(prefixed)
			})
			.collect();

		let direct = parse_token(&canonical) == Ok(SessionId::new(value))
			&& parse_token(&leading_zero) == Ok(SessionId::new(value))
			&& parse_token(&max) == Ok(SessionId::new(u64::MAX))
			&& parse_token(&max_leading_zero) == Ok(SessionId::new(u64::MAX))
			&& parse_token(&overflow) == Err(MalformedRequest::InvalidToken)
			&& parse_token(&overflow_with_zeros) == Err(MalformedRequest::InvalidToken)
			&& parse_token("") == Err(MalformedRequest::InvalidToken)
			&& invalid
				.iter()
				.all(|field| parse_token(field) == Err(MalformedRequest::InvalidToken));
		if !direct {
			return false;
		}

		let accepted = [canonical.as_str(), leading_zero.as_str()]
			.into_iter()
			.all(|field| {
				token_wire_forms(value, field)
					.into_iter()
					.all(|(path, body, expected)| {
						decode_request(API_METHOD, path, body.as_bytes()) == Ok(expected)
					})
			}) && [max.as_str(), max_leading_zero.as_str()]
			.into_iter()
			.all(|field| {
				token_wire_forms(u64::MAX, field)
					.into_iter()
					.all(|(path, body, expected)| {
						decode_request(API_METHOD, path, body.as_bytes()) == Ok(expected)
					})
			});
		if !accepted {
			return false;
		}

		let malformed_response =
			ValidationError::Malformed(MalformedRequest::InvalidToken).response();
		malformed_response == MALFORMED_RESPONSE
			&& [overflow.as_str(), overflow_with_zeros.as_str()]
				.into_iter()
				.chain(invalid.iter().map(String::as_str))
				.all(|field| {
					token_wire_forms(0, field)
						.into_iter()
						.all(|(path, body, _)| {
							let error =
								decode_request(API_METHOD, path, body.as_bytes()).unwrap_err();
							error == MalformedRequest::InvalidToken
								&& ValidationError::Malformed(error).response()
									== MALFORMED_RESPONSE
						})
				}) && decode_request(API_METHOD, GET_TWEET_ROUTE, b"7\n")
			== Ok(Request::GetTweet(ReadTweet {
				token: None,
				tweet_id: TweetId::new(7),
			})) && decode_request(API_METHOD, GLOBAL_TIMELINE_ROUTE, b"10\n")
			== Ok(Request::GlobalTimeline(TimelineRequest::public(10)))
	}

	// Implementation-level extension: timeline limit bounds are not spec
	// outcomes, so no ImplProofs theorem mirrors this property. Narrowing the
	// accepted limits does not change the spec's selection guarantee, which is
	// already proved by selection-bounded-subsequence.
	#[quickcheck]
	fn prop_timeline_limit_bounds_cover_every_form(limit: usize) -> bool {
		let accepted = limit <= MAX_TIMELINE_LIMIT;
		let expected_bounds = if accepted {
			Ok(())
		} else {
			Err(MalformedRequest::InvalidLimit)
		};
		if validate_limit_bounds(limit) != expected_bounds {
			return false;
		}

		timeline_wire_forms(limit, &limit.to_string())
			.into_iter()
			.all(|(path, body, expected)| {
				let decoded = decode_request(API_METHOD, path, body.as_bytes());
				let shape = validate_request_shape(&expected);
				let encoded = encode_request(&expected);
				if accepted {
					let Ok(encoded) = encoded else {
						return false;
					};
					decoded == Ok(expected.clone())
						&& shape == Ok(()) && encoded.method == API_METHOD
						&& encoded.path == path
						&& decode_request(encoded.method, encoded.path, encoded.body.as_bytes())
							== Ok(expected)
				} else {
					decoded == Err(MalformedRequest::InvalidLimit)
						&& shape == Err(MalformedRequest::InvalidLimit)
						&& encoded == Err(MalformedRequest::InvalidLimit)
						&& ValidationError::Malformed(MalformedRequest::InvalidLimit).response()
							== MALFORMED_RESPONSE
				}
			})
	}

	// Implementation-level malformed-over-semantic precedence contract.
	#[quickcheck]
	fn prop_malformed_precedes_semantic_failures(shape: MalformedShape) -> bool {
		let world = ReplyWorld {
			status: SessionStatus::Unused,
			account_present: false,
			post: None,
			follow_result: false,
		};
		let (method, path, body, cause) = shape.input();

		[
			SemanticError::Expired,
			SemanticError::Denied(DenialReason::ParentUnreadable),
		]
		.into_iter()
		.all(|semantic| {
			let calls = Cell::new(0usize);
			let result: Result<(), ValidationError> =
				run_validation(method, path, body, &world, |_, _| {
					calls.set(calls.get() + 1);
					Err(semantic)
				});
			let expected = ValidationError::Malformed(cause.clone());
			match result {
				Err(error) => {
					let response = error.response();
					calls.get() == 0
						&& error == expected
						&& response == MALFORMED_RESPONSE
						&& response.status != 401
						&& response.status != 403
				}
				Ok(()) => false,
			}
		})
	}

	// Mirrors ImplProofs.expired-dominates-denied (reply decision) through
	// the shared validation pipeline.
	#[quickcheck]
	fn prop_expired_dominates_denied_in_shared_pipeline(world: ReplyWorld) -> bool {
		let result = run_reply_pipeline(&world, API_METHOD, POST_REPLY_ROUTE, b"1\nhello\n1\n");
		let expected = world.expected_reply_semantic();
		let actual_semantic = match &result {
			Ok(()) => Ok(()),
			Err(ValidationError::Malformed(cause)) => {
				panic!("valid reply body must decode structurally: {cause:?}")
			}
			Err(ValidationError::Semantic(error)) => Err(*error),
		};
		let precedence = if world.session_valid() {
			true
		} else {
			matches!(
				result,
				Err(ValidationError::Semantic(SemanticError::Expired))
			)
		};
		let response_matches = match (&result, expected) {
			(Ok(()), Ok(())) => true,
			(
				Err(ValidationError::Semantic(SemanticError::Expired)),
				Err(SemanticError::Expired),
			) => result.as_ref().unwrap_err().response() == SESSION_EXPIRED_RESPONSE,
			(
				Err(ValidationError::Semantic(SemanticError::Denied(_))),
				Err(SemanticError::Denied(_)),
			) => result.as_ref().unwrap_err().response() == ACCESS_DENIED_RESPONSE,
			_ => false,
		};

		actual_semantic == expected && precedence && response_matches
	}

	// Mirrors ImplProofs.validation-leaves-world-unchanged across every
	// semantic validator and all three outcome classes (accepted, expired,
	// denied); structural login/signup/logout have no semantic validator.
	#[quickcheck]
	fn prop_validation_leaves_world_unchanged(request: Request) -> bool {
		let worlds = [
			RecordingWorld::accepting(),
			RecordingWorld::denying(),
			RecordingWorld::expiring(),
		];
		worlds.iter().all(|world| {
			let before = world.snapshot();
			let _ = run_semantic_validation(world, &request);
			let after = world.snapshot();
			before == after && world.mutations.get() == 0
		})
	}
}
