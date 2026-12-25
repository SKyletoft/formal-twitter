//! HTTP boundary for validation failures.
//!
//! `ValidationError` in [`crate::request_validation`] remains the single
//! source of truth for status, content type, and body. This module only adapts
//! that contract to Rocket's `Responder`:
//!
//! - every malformed cause collapses to `400 {"error": "malformed_request"}`;
//! - spec-derived failures keep the exact responses from `Interface.agda`'s
//!   `to-output` / `to-response` (`signup_failed`, `login_failed`,
//!   `session_expired`, `access_denied`);
//! - internal causes (`MalformedRequest`, `DenialReason`) are never serialized;
//! - server/storage failures use [`InternalError`], which renders a generic 500
//!   and is never converted into a validation response.
//!
//! [`register_api_catchers`] installs low-priority error catchers for API paths
//! so unmatched methods/routes and Rocket's own framing/guard failures become
//! `malformed_request` responses instead of default 400/404/405/413/415/422
//! pages. Non-API paths retain their normal status codes.
//!
//! The `malformed_request` response is an implementation-level extension, not
//! a spec outcome; it therefore has no matching theorem in `ImplProofs.agda`.

use std::io::Cursor;

use rocket::http::{ContentType, Status};
use rocket::request::Request;
use rocket::response::{Responder, Response};

use crate::request_validation::{
	MalformedRequest, Request as ValidatedRequest, SemanticError, ValidationError, run_validation,
};

/// Generic body for unexpected server/storage failures.
///
/// Internal details are never serialized; this is an implementation-level
/// response, not a spec outcome.
pub const INTERNAL_ERROR_BODY: &str = "{\"error\": \"internal_error\"}";

/// Boundary response type returned by API handlers on validation failure.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HttpValidationError {
	error: ValidationError,
}

impl HttpValidationError {
	/// Wraps a validation failure for the HTTP boundary.
	pub fn new(error: ValidationError) -> Self {
		Self { error }
	}

	/// Returns the underlying validation failure.
	pub fn error(&self) -> &ValidationError {
		&self.error
	}
}

/// Maps a handler validation result across the HTTP boundary.
pub fn map_validation_error<T>(
	result: Result<T, ValidationError>,
) -> Result<T, HttpValidationError> {
	result.map_err(HttpValidationError::new)
}

/// Validates a raw HTTP request and converts failures into boundary responses.
///
/// Handlers must pass the actual method, path, and raw body bytes so malformed
/// framing, invalid UTF-8, and unsupported methods/routes reach the adapter
/// instead of Rocket's default guard errors.
pub fn validate_http_request<W, T>(
	method: &str,
	path: &str,
	body: &[u8],
	world: &W,
	validate: impl FnOnce(&W, &ValidatedRequest) -> Result<T, SemanticError>,
) -> Result<T, HttpValidationError> {
	map_validation_error(run_validation(method, path, body, world, validate))
}

/// Validates first, then dispatches the accepted request.
///
/// Mutation dispatch runs only after structural and semantic validation have
/// succeeded, preserving the contract's precedence. Storage/server failures
/// from dispatch map to [`InternalError`], never to a validation response.
pub fn validate_and_dispatch<W, T, U>(
	method: &str,
	path: &str,
	body: &[u8],
	world: &W,
	validate: impl FnOnce(&W, &ValidatedRequest) -> Result<T, SemanticError>,
	dispatch: impl FnOnce(T) -> Result<U, InternalError>,
) -> Result<U, HttpError> {
	let accepted = validate_http_request(method, path, body, world, validate)?;
	dispatch(accepted).map_err(HttpError::from)
}

/// Generic boundary for unexpected server/storage failures.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct InternalError;

impl InternalError {
	/// Constructs a generic internal failure without carrying wire details.
	pub const fn new() -> Self {
		Self
	}
}

/// Combined handler-boundary error that keeps validation and internal failures
/// distinct.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum HttpError {
	Validation(HttpValidationError),
	Internal(InternalError),
}

impl From<HttpValidationError> for HttpError {
	fn from(error: HttpValidationError) -> Self {
		Self::Validation(error)
	}
}

impl From<InternalError> for HttpError {
	fn from(error: InternalError) -> Self {
		Self::Internal(error)
	}
}

fn body_response(
	status: Status,
	content_type: ContentType,
	body: &'static str,
) -> rocket::response::Result<'static> {
	Response::build()
		.status(status)
		.header(content_type)
		.sized_body(body.len(), Cursor::new(body.as_bytes()))
		.ok()
}

impl<'r> Responder<'r, 'static> for HttpValidationError {
	fn respond_to(self, _request: &'r Request<'_>) -> rocket::response::Result<'static> {
		let response = self.error.response();
		let status = Status::from_code(response.status).ok_or(Status::InternalServerError)?;
		let content_type: ContentType = response
			.content_type
			.parse()
			.map_err(|_| Status::InternalServerError)?;
		body_response(status, content_type, response.body)
	}
}

impl<'r> Responder<'r, 'static> for InternalError {
	fn respond_to(self, _request: &'r Request<'_>) -> rocket::response::Result<'static> {
		body_response(
			Status::InternalServerError,
			ContentType::JSON,
			INTERNAL_ERROR_BODY,
		)
	}
}

impl<'r> Responder<'r, 'static> for HttpError {
	fn respond_to(self, request: &'r Request<'_>) -> rocket::response::Result<'static> {
		match self {
			Self::Validation(error) => error.respond_to(request),
			Self::Internal(error) => error.respond_to(request),
		}
	}
}

fn is_api_path(path: &str) -> bool {
	path == "/api" || path.starts_with("/api/")
}

fn is_malformed_fallback_status(status: Status) -> bool {
	matches!(status.code, 400 | 404 | 405 | 413 | 415 | 422)
}

/// Responder used by API error catchers.
///
/// Only API paths are rewritten to `malformed_request`; other paths keep their
/// original status so static/frontend requests retain normal 404 behavior.
#[derive(Debug, Clone, Copy)]
pub struct ApiFallback {
	status: Status,
}

impl ApiFallback {
	fn new(status: Status) -> Self {
		Self { status }
	}
}

impl<'r> Responder<'r, 'static> for ApiFallback {
	fn respond_to(self, request: &'r Request<'_>) -> rocket::response::Result<'static> {
		if is_api_path(request.uri().path().as_str()) && is_malformed_fallback_status(self.status) {
			HttpValidationError::new(ValidationError::Malformed(
				MalformedRequest::UnsupportedMethodOrRoute,
			))
			.respond_to(request)
		} else {
			Ok(Response::build().status(self.status).finalize())
		}
	}
}

#[rocket::catch(400)]
fn api_bad_request() -> ApiFallback {
	ApiFallback::new(Status::BadRequest)
}

#[rocket::catch(404)]
fn api_not_found() -> ApiFallback {
	ApiFallback::new(Status::NotFound)
}

#[rocket::catch(405)]
fn api_method_not_allowed() -> ApiFallback {
	ApiFallback::new(Status::MethodNotAllowed)
}

#[rocket::catch(413)]
fn api_payload_too_large() -> ApiFallback {
	ApiFallback::new(Status::PayloadTooLarge)
}

#[rocket::catch(415)]
fn api_unsupported_media_type() -> ApiFallback {
	ApiFallback::new(Status::UnsupportedMediaType)
}

#[rocket::catch(422)]
fn api_unprocessable_entity() -> ApiFallback {
	ApiFallback::new(Status::UnprocessableEntity)
}

/// Registers the API error catchers on a Rocket instance.
pub fn register_api_catchers(
	rocket: rocket::Rocket<rocket::Build>,
) -> rocket::Rocket<rocket::Build> {
	rocket.register(
		"/",
		rocket::catchers![
			api_bad_request,
			api_not_found,
			api_method_not_allowed,
			api_payload_too_large,
			api_unsupported_media_type,
			api_unprocessable_entity,
		],
	)
}

#[cfg(test)]
mod tests {
	use quickcheck_macros::quickcheck;
	use rocket::State;
	use rocket::http::{ContentType, Status};
	use rocket::local::blocking::Client;

	use super::{
		HttpError, HttpValidationError, INTERNAL_ERROR_BODY, InternalError, map_validation_error,
		register_api_catchers, validate_and_dispatch,
	};
	use crate::request_validation::{
		API_METHOD, DenialReason, ErrorResponse, LOGIN_ROUTE, MalformedRequest, POST_TWEET_ROUTE,
		SemanticError, ValidationError, WireError,
	};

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

	#[derive(Clone)]
	struct ProbeError {
		error: HttpValidationError,
	}

	#[rocket::get("/probe")]
	fn probe_error(state: &State<ProbeError>) -> HttpValidationError {
		state.error.clone()
	}

	#[rocket::get("/internal")]
	fn probe_internal() -> HttpError {
		HttpError::Internal(InternalError::new())
	}

	#[rocket::post("/api/login")]
	fn probe_login() -> &'static str {
		"ok"
	}

	struct ResponseParts {
		status: Status,
		content_type: Option<ContentType>,
		body: String,
	}

	fn dispatch_boundary(error: HttpValidationError) -> ResponseParts {
		let rocket = rocket::build()
			.manage(ProbeError { error })
			.mount("/", rocket::routes![probe_error]);
		let client = Client::tracked(rocket).expect("valid test rocket");
		let response = client.get("/probe").dispatch();
		collect_response(response)
	}

	fn collect_response(response: rocket::local::blocking::LocalResponse<'_>) -> ResponseParts {
		let status = response.status();
		let content_type = response.content_type();
		let body = response.into_string().unwrap_or_default();
		ResponseParts {
			status,
			content_type,
			body,
		}
	}

	fn dispatch_validation_error(error: ValidationError) -> ResponseParts {
		let boundary = map_validation_error::<()>(Err(error))
			.expect_err("a validation error must be mapped to the HTTP boundary");
		dispatch_boundary(boundary)
	}

	fn assert_exact_response(parts: &ResponseParts, expected: ErrorResponse) {
		assert_eq!(parts.status.code, expected.status);
		assert_eq!(parts.content_type, Some(ContentType::JSON));
		assert_eq!(
			parts
				.content_type
				.as_ref()
				.map(ToString::to_string)
				.as_deref(),
			Some(expected.content_type)
		);
		assert_eq!(parts.body.len(), expected.body.len());
		assert_eq!(parts.body, expected.body);
	}

	fn sample_malformed_causes() -> Vec<MalformedRequest> {
		vec![
			MalformedRequest::UnsupportedMethodOrRoute,
			MalformedRequest::WrongLineCount {
				expected: 2,
				actual: 3,
			},
			MalformedRequest::InvalidUtf8,
			MalformedRequest::InvalidFraming,
			MalformedRequest::InvalidToken,
			MalformedRequest::InvalidTweetId,
			MalformedRequest::InvalidLimit,
			MalformedRequest::InvalidSelection,
			MalformedRequest::ContradictorySession,
		]
	}

	fn sample_denial_reasons() -> Vec<DenialReason> {
		vec![
			DenialReason::ParentUnreadable,
			DenialReason::PostMissing,
			DenialReason::NotAuthor,
			DenialReason::TargetUnreadable,
		]
	}

	fn expected_semantic_wire(error: SemanticError) -> WireError {
		match error {
			SemanticError::Expired => WireError::SessionExpired,
			SemanticError::Denied(_) => WireError::AccessDenied,
			SemanticError::LoginFailed => WireError::LoginFailed,
			SemanticError::SignupFailed => WireError::SignupFailed,
		}
	}

	fn expected_semantic_status(error: SemanticError) -> Status {
		match error {
			SemanticError::Expired => Status::Unauthorized,
			SemanticError::Denied(_) => Status::Forbidden,
			SemanticError::LoginFailed => Status::Unauthorized,
			SemanticError::SignupFailed => Status::BadRequest,
		}
	}

	fn expected_semantic_response(error: SemanticError) -> ErrorResponse {
		match error {
			SemanticError::Expired => SESSION_EXPIRED_RESPONSE,
			SemanticError::Denied(_) => ACCESS_DENIED_RESPONSE,
			SemanticError::LoginFailed => LOGIN_FAILED_RESPONSE,
			SemanticError::SignupFailed => SIGNUP_FAILED_RESPONSE,
		}
	}

	#[test]
	fn malformed_causes_map_to_exact_bad_request_response() {
		for cause in sample_malformed_causes() {
			let internal_debug = format!("{cause:?}");
			let parts = dispatch_validation_error(ValidationError::Malformed(cause));

			assert_eq!(parts.status, Status::BadRequest);
			assert_exact_response(&parts, MALFORMED_RESPONSE);
			assert!(!parts.body.contains(&internal_debug));
			assert!(!matches!(parts.status.code, 401 | 403));
		}
	}

	#[test]
	fn signup_failure_maps_to_exact_bad_request_response() {
		let parts =
			dispatch_validation_error(ValidationError::Semantic(SemanticError::SignupFailed));

		assert_eq!(parts.status, Status::BadRequest);
		assert_exact_response(&parts, SIGNUP_FAILED_RESPONSE);
		assert!(!parts.body.contains("SignupFailed"));
	}

	#[test]
	fn login_failure_maps_to_exact_unauthorized_response() {
		let parts =
			dispatch_validation_error(ValidationError::Semantic(SemanticError::LoginFailed));

		assert_eq!(parts.status, Status::Unauthorized);
		assert_exact_response(&parts, LOGIN_FAILED_RESPONSE);
		assert!(!parts.body.contains("LoginFailed"));
	}

	#[test]
	fn expired_session_maps_to_exact_unauthorized_response() {
		let parts = dispatch_validation_error(ValidationError::Semantic(SemanticError::Expired));

		assert_eq!(parts.status, Status::Unauthorized);
		assert_exact_response(&parts, SESSION_EXPIRED_RESPONSE);
		assert!(!parts.body.contains("Expired"));
	}

	#[test]
	fn denied_failures_map_to_exact_forbidden_response() {
		for reason in sample_denial_reasons() {
			let internal_debug = format!("{reason:?}");
			let parts =
				dispatch_validation_error(ValidationError::Semantic(SemanticError::Denied(reason)));

			assert_eq!(parts.status, Status::Forbidden);
			assert_exact_response(&parts, ACCESS_DENIED_RESPONSE);
			assert!(!parts.body.contains(&internal_debug));
			assert!(!parts.body.contains("DenialReason"));
		}
	}

	#[test]
	fn internal_failure_maps_to_generic_500_response() {
		let rocket = rocket::build().mount("/", rocket::routes![probe_internal]);
		let client = Client::tracked(rocket).expect("valid test rocket");
		let parts = collect_response(client.get("/internal").dispatch());

		assert_eq!(parts.status, Status::InternalServerError);
		assert_eq!(parts.content_type, Some(ContentType::JSON));
		assert_eq!(parts.body, INTERNAL_ERROR_BODY);
		assert!(!parts.body.contains("malformed_request"));
		assert!(!parts.body.contains("session_expired"));
		assert!(!parts.body.contains("access_denied"));
	}

	#[test]
	fn raw_validation_helper_uses_actual_method_path_and_body() {
		let world = ();
		let validate =
			|_: &(), _: &crate::request_validation::Request| Ok::<_, SemanticError>("accepted");

		let accepted = validate_and_dispatch(
			API_METHOD,
			POST_TWEET_ROUTE,
			b"1\nhello\n",
			&world,
			validate,
			|request| {
				assert_eq!(request, "accepted");
				Ok::<_, InternalError>(())
			},
		);
		assert_eq!(accepted, Ok(()));

		for (method, path, body) in [
			("GET", POST_TWEET_ROUTE, b"1\nhello\n".as_slice()),
			(API_METHOD, "/api/unknown", b"1\nhello\n".as_slice()),
			(API_METHOD, POST_TWEET_ROUTE, b"\xff\xff\n".as_slice()),
			(API_METHOD, POST_TWEET_ROUTE, b"1\nhello".as_slice()),
		] {
			let mut dispatched = false;
			let result = validate_and_dispatch(
				method,
				path,
				body,
				&world,
				|_, _| Ok::<_, SemanticError>(()),
				|_| {
					dispatched = true;
					Ok::<_, InternalError>(())
				},
			);
			assert!(!dispatched);
			assert!(
				matches!(
					result,
					Err(HttpError::Validation(error))
						if matches!(error.error(), ValidationError::Malformed(_))
				),
				"expected malformed validation failure for {method} {path}"
			);
		}

		let mut dispatched = false;
		let result = validate_and_dispatch(
			API_METHOD,
			LOGIN_ROUTE,
			b"alice\nsecret\n",
			&world,
			|_, _| Err::<&'static str, _>(SemanticError::LoginFailed),
			|_| {
				dispatched = true;
				Ok::<_, InternalError>(())
			},
		);
		assert!(!dispatched);
		assert!(matches!(result, Err(HttpError::Validation(_))));

		let internal: Result<(), HttpError> = validate_and_dispatch(
			API_METHOD,
			POST_TWEET_ROUTE,
			b"1\nhello\n",
			&world,
			|_, _| Ok::<_, SemanticError>("accepted"),
			|_| Err(InternalError::new()),
		);
		assert_eq!(internal, Err(HttpError::Internal(InternalError::new())));
	}

	#[test]
	fn api_fallbacks_rewrite_only_api_paths() {
		let rocket =
			register_api_catchers(rocket::build().mount("/", rocket::routes![probe_login]));
		let client = Client::tracked(rocket).expect("valid test rocket");

		for response in [
			client.get("/api/login").dispatch(),
			client.post("/api/unknown").dispatch(),
			client.get("/api").dispatch(),
		] {
			let parts = collect_response(response);
			assert_eq!(parts.status, Status::BadRequest);
			assert_exact_response(&parts, MALFORMED_RESPONSE);
		}

		for path in ["/index.html", "/apix", "/apiary"] {
			let parts = collect_response(client.get(path).dispatch());
			assert_eq!(parts.status, Status::NotFound);
			assert_ne!(parts.body, MALFORMED_RESPONSE.body);
		}
	}

	// Mirrors ImplProofs.spec-failure-wire-mapping (the existing spec theorem):
	// the wire class, HTTP status code, content type, and exact JSON body all
	// follow Interface.agda's `to-output` / `to-response`. The Denied branch
	// covers every DenialReason, so internal denial causes collapse to the one
	// access_denied response.
	#[quickcheck]
	fn prop_semantic_failures_map_to_spec_http_response(error: SemanticError) -> bool {
		let internal_debug = format!("{error:?}");
		let validation = ValidationError::Semantic(error);
		let wire = validation.wire_error();
		let response = validation.response();
		let parts = dispatch_validation_error(validation);
		let expected_wire = expected_semantic_wire(error);
		let expected_status = expected_semantic_status(error);
		let expected = expected_semantic_response(error);

		wire == expected_wire
			&& parts.status == expected_status
			&& parts.status.code == expected.status
			&& parts.status.code == response.status
			&& parts.content_type == Some(ContentType::JSON)
			&& parts.body == expected.body
			&& response == expected
			&& response.content_type == JSON_CONTENT_TYPE
			&& !parts.body.contains(&internal_debug)
			&& matches!(parts.status.code, 400 | 401 | 403)
	}

	// Implementation-level extension: malformed_request is not a spec
	// outcome, so ImplProofs.agda deliberately has no matching theorem.
	#[quickcheck]
	fn prop_all_malformed_causes_collapse_to_exact_http_response(cause: MalformedRequest) -> bool {
		let internal_debug = format!("{cause:?}");
		let validation = ValidationError::Malformed(cause);
		let wire = validation.wire_error();
		let response = validation.response();
		let parts = dispatch_validation_error(validation);

		wire == WireError::Malformed
			&& parts.status == Status::BadRequest
			&& parts.status.code == 400
			&& parts.status.code == response.status
			&& parts.content_type == Some(ContentType::JSON)
			&& parts.body == MALFORMED_RESPONSE.body
			&& response == MALFORMED_RESPONSE
			&& response.content_type == JSON_CONTENT_TYPE
			&& !parts.body.contains(&internal_debug)
			&& !matches!(parts.status.code, 401 | 403)
	}
}
