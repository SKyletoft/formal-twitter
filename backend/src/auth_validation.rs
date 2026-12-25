//! Validation rules and error contract for signup, login, and logout requests.
//!
//! This module is the canonical pure-domain contract for the three auth
//! requests. It reuses the structural types and wire mapping from
//! `crate::request_validation` and derives its semantic rules from
//! `spec/Interface.agda` and `spec/Twitter.agda`. Request decoding, dispatch,
//! persistence, and session allocation are separate layers.
//!
//! # Spec-derived request mapping
//!
//! | Request | Action (`Interface.agda:45-47`) | Command (`Interface.agda:348-355`) | Body lines (`Interface.agda:172-200`) | Route |
//! |---|---|---|---|---|
//! | Signup | `signup username passwd` | `register username passwd` | username, password | `POST /api/signup` |
//! | Login | `login username passwd` | `authenticate username passwd` | username, password | `POST /api/login` |
//! | Logout | `logout token` | `revoke-token sid` | token | `POST /api/logout` |
//!
//! # Endpoint-specific structural rules
//!
//! These rules are owned by the shared structural layer in
//! `crate::request_validation` and run before any world or session lookup.
//! Every structural failure maps to `400 {"error": "malformed_request"}` and
//! never to a spec failure such as `401` or `403`.
//!
//! - The exact method is `POST`. Routes are matched exactly with no
//!   normalization: `/api/signup`, `/api/login`, `/api/logout`.
//! - Signup and login require exactly two body lines, username then password.
//!   Logout requires exactly one body line, the token.
//! - Usernames and passwords are arbitrary single-line UTF-8 strings, including
//!   empty strings. There is no trimming, normalization, case folding, length
//!   cap, character restriction, or password policy. Comparisons are exact.
//! - A logout token must be ASCII decimal digits fitting `u64`. Leading zeros
//!   are accepted. Empty, signed, whitespace-padded, non-ASCII, non-decimal, or
//!   overflowing tokens are malformed.
//! - Malformed requests are rejected before account or session inspection and
//!   never produce a semantic error.
//!
//! # Semantic validation and precedence
//!
//! The validators are read-only, borrow the request, and perform only the
//! minimal lookup required by their endpoint. They reuse [`SignupRequest`],
//! [`LoginRequest`], and [`LogoutRequest`] as accepted outcomes rather than
//! defining parallel request types.
//!
//! ## Signup
//!
//! Accept exactly when no account exists under the exact username; otherwise
//! reject with [`SemanticError::SignupFailed`], matching `create-account` and
//! `failed-create-account` (`Twitter.agda:468-486`). On acceptance, dispatch
//! registers the account with the exact submitted password and `everyone`
//! default visibility. Signup allocates no session.
//!
//! ## Login
//!
//! Accept exactly when the exact account exists and its stored password equals
//! the exact submitted password. A missing account and a password mismatch both
//! return [`SemanticError::LoginFailed`] without revealing which condition
//! failed, matching `failed-login-1` and `failed-login-2`
//! (`Twitter.agda:505-514`). On acceptance, dispatch allocates and activates the
//! session, producing `login` (`Twitter.agda:488-503`). Validation performs no
//! session allocation.
//!
//! ## Logout
//!
//! Accept exactly when the supplied session is `active`, matching the `logout`
//! transition (`Twitter.agda:675-687`). Dispatch revokes the token. An inactive
//! session (`unused`, including unknown and missing, or already `revoked`)
//! admits no `ValidSession`, because `ValidSession.session-unchanged` requires
//! `session-at sid ≡ active username`. The generic `failed-access` rule
//! (`Twitter.agda:462-466`) therefore derives
//! `Step before (revoke-token sid) before expired`, which `to-output` maps to
//! `outdated-login-token` (`Interface.agda:332`) and [`SemanticError::Expired`]
//! carries on the wire. Logout validation requires only session status and
//! does not require the active session's account to exist.
//!
//! # Error precedence and atomicity
//!
//! 1. Structural failure -> `malformed_request` before any world lookup.
//! 2. Signup duplicate -> `signup_failed` (`400`).
//! 3. Login missing account or password mismatch -> `login_failed` (`401`).
//! 4. Logout inactive session -> `expired` via `failed-access` ->
//!    `session_expired` (`401`).
//! 5. Accepted requests proceed to dispatch mutation.
//!
//! Validation never mutates the world. Dispatch must re-run the precondition
//! inside the mutation transaction so duplicate signup, credential changes,
//! and concurrent logout cannot race between validation and persistence.
//!
//! # Domain errors and wire outcome mapping
//!
//! Failures use the shared [`SemanticError`] wire mapping from
//! `crate::request_validation`.
//!
//! | Validation outcome | Spec `Result` | `Response` (`Interface.agda:203-309`) | HTTP |
//! |---|---|---|---|
//! | Signup accepted | `success` | `ok` | 200 empty body |
//! | `SignupFailed` | `signup-failed` | `signup-error` | 400 `{"error": "signup_failed"}` |
//! | Login accepted | `issued-session sid` (dispatch allocates `sid`) | `session-token` | 200 `{"session_token":"<sid>"}` |
//! | `LoginFailed` | `login-failed` | `login-error` | 401 `{"error": "login_failed"}` |
//! | Logout accepted | `success` | `ok` | 200 empty body |
//! | Inactive logout | `expired` (`failed-access`) | `outdated-login-token` | 401 `{"error": "session_expired"}` |
//! | `Malformed` | not in spec (implementation contract) | `crate::request_validation` | 400 `{"error": "malformed_request"}` |

use crate::request_validation::{LoginRequest, LogoutRequest, SemanticError, SignupRequest};
use crate::session::{SessionId, SessionStatus};

/// Minimal account lookup needed by signup validation.
pub trait SignupLookup {
	/// Returns whether an account exists under the exact username.
	fn account_exists(&self, username: &str) -> bool;
}

/// Minimal credential lookup needed by login validation.
pub trait LoginLookup {
	/// Returns the stored password for the exact username, or `None` when the
	/// account is absent.
	fn password_for(&self, username: &str) -> Option<&str>;
}

/// Minimal session lookup needed by logout validation.
pub trait LogoutLookup {
	/// Returns the status of the supplied session token. Unknown sessions are
	/// [`SessionStatus::Unused`], matching the total `World.session-at` in
	/// `spec/Twitter.agda`.
	fn session_status(&self, token: SessionId) -> SessionStatus;
}

/// Validates a signup request after structural decoding.
///
/// Accepts exactly when no account exists under the exact username; otherwise
/// returns [`SemanticError::SignupFailed`]. The accepted request carries the
/// exact credentials dispatch must persist.
pub fn validate_signup<'a, W: SignupLookup>(
	world: &W,
	request: &'a SignupRequest,
) -> Result<&'a SignupRequest, SemanticError> {
	if world.account_exists(&request.username) {
		Err(SemanticError::SignupFailed)
	} else {
		Ok(request)
	}
}

/// Validates a login request after structural decoding.
///
/// Accepts exactly when the exact account exists and its stored password equals
/// the exact submitted password. Both absence and mismatch collapse to
/// [`SemanticError::LoginFailed`]. Session allocation belongs to dispatch.
pub fn validate_login<'a, W: LoginLookup>(
	world: &W,
	request: &'a LoginRequest,
) -> Result<&'a LoginRequest, SemanticError> {
	match world.password_for(&request.username) {
		Some(stored) if stored == request.password => Ok(request),
		_ => Err(SemanticError::LoginFailed),
	}
}

/// Validates a logout request after structural decoding.
///
/// Accepts exactly when the supplied session is [`SessionStatus::Active`].
/// Otherwise the session admits no `ValidSession`, so the spec's
/// `failed-access` rule derives `Step before (revoke-token sid) before expired`
/// and this returns [`SemanticError::Expired`].
pub fn validate_logout<'a, W: LogoutLookup>(
	world: &W,
	request: &'a LogoutRequest,
) -> Result<&'a LogoutRequest, SemanticError> {
	match world.session_status(request.token) {
		SessionStatus::Active(_) => Ok(request),
		SessionStatus::Unused | SessionStatus::Revoked => Err(SemanticError::Expired),
	}
}

#[cfg(test)]
mod tests {
	use std::cell::Cell;
	use std::collections::HashMap;

	use quickcheck::{Arbitrary, Gen, empty_shrinker};
	use quickcheck_macros::quickcheck;

	use super::{
		LoginLookup, LogoutLookup, SignupLookup, validate_login, validate_logout, validate_signup,
	};
	use crate::request_validation::{
		API_METHOD, ErrorResponse, LOGIN_ROUTE, LOGOUT_ROUTE, LoginRequest, LogoutRequest,
		MalformedRequest, Request, SIGNUP_ROUTE, SemanticError, SignupRequest, ValidationError,
		decode_request, run_validation, validate_request_shape,
	};
	use crate::session::{SessionId, SessionStatus};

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

	#[derive(Debug, Clone, PartialEq, Eq)]
	struct TestWorld {
		accounts: HashMap<String, String>,
		sessions: HashMap<SessionId, SessionStatus>,
		query_username: String,
		query_password: String,
		query_session: SessionId,
	}

	impl TestWorld {
		fn empty() -> Self {
			Self {
				accounts: HashMap::new(),
				sessions: HashMap::new(),
				query_username: String::new(),
				query_password: String::new(),
				query_session: SessionId::new(0),
			}
		}
	}

	impl SignupLookup for TestWorld {
		fn account_exists(&self, username: &str) -> bool {
			self.accounts.contains_key(username)
		}
	}

	impl LoginLookup for TestWorld {
		fn password_for(&self, username: &str) -> Option<&str> {
			self.accounts.get(username).map(String::as_str)
		}
	}

	impl LogoutLookup for TestWorld {
		fn session_status(&self, token: SessionId) -> SessionStatus {
			self.sessions
				.get(&token)
				.cloned()
				.unwrap_or(SessionStatus::Unused)
		}
	}

	fn generated_session_status(g: &mut Gen) -> SessionStatus {
		match *g
			.choose(&[0u8, 1, 2, 3])
			.expect("auth session status table is non-empty")
		{
			0 => SessionStatus::Unused,
			1 => SessionStatus::Revoked,
			2 => SessionStatus::Active(String::arbitrary(g)),
			_ => SessionStatus::Active(String::new()),
		}
	}

	impl Arbitrary for TestWorld {
		fn arbitrary(g: &mut Gen) -> Self {
			let query_username = String::arbitrary(g);
			let query_password = String::arbitrary(g);
			let mut accounts = HashMap::new();

			if bool::arbitrary(g) {
				let decoy_username = String::arbitrary(g);
				if decoy_username != query_username {
					accounts.insert(decoy_username, String::arbitrary(g));
				}
			}
			if bool::arbitrary(g) {
				let stored_password = if bool::arbitrary(g) {
					query_password.clone()
				} else {
					String::arbitrary(g)
				};
				accounts.insert(query_username.clone(), stored_password);
			}

			let query_session = SessionId::new(u64::arbitrary(g));
			let mut sessions = HashMap::new();
			if bool::arbitrary(g) {
				let decoy_session = SessionId::new(query_session.value().wrapping_add(1));
				sessions.insert(decoy_session, generated_session_status(g));
			}
			if bool::arbitrary(g) {
				sessions.insert(query_session, generated_session_status(g));
			}

			Self {
				accounts,
				sessions,
				query_username,
				query_password,
				query_session,
			}
		}

		fn shrink(&self) -> Box<dyn Iterator<Item = Self>> {
			empty_shrinker()
		}
	}

	struct PanicWorld;

	impl SignupLookup for PanicWorld {
		fn account_exists(&self, _username: &str) -> bool {
			panic!("malformed request must not inspect accounts")
		}
	}

	impl LoginLookup for PanicWorld {
		fn password_for(&self, _username: &str) -> Option<&str> {
			panic!("malformed request must not inspect credentials")
		}
	}

	impl LogoutLookup for PanicWorld {
		fn session_status(&self, _token: SessionId) -> SessionStatus {
			panic!("malformed request must not inspect sessions")
		}
	}

	#[derive(Default)]
	struct RecordingWorld {
		exists_calls: Cell<usize>,
		password_calls: Cell<usize>,
		session_calls: Cell<usize>,
	}

	impl SignupLookup for RecordingWorld {
		fn account_exists(&self, _username: &str) -> bool {
			self.exists_calls.set(self.exists_calls.get() + 1);
			false
		}
	}

	impl LoginLookup for RecordingWorld {
		fn password_for(&self, _username: &str) -> Option<&str> {
			self.password_calls.set(self.password_calls.get() + 1);
			Some("secret")
		}
	}

	impl LogoutLookup for RecordingWorld {
		fn session_status(&self, _token: SessionId) -> SessionStatus {
			self.session_calls.set(self.session_calls.get() + 1);
			SessionStatus::Active("alice".to_owned())
		}
	}

	fn assert_malformed(method: &str, path: &str, body: &[u8], expected: MalformedRequest) {
		let result: Result<(), ValidationError> =
			run_validation(method, path, body, &PanicWorld, |_, _| {
				panic!("malformed auth request must not reach semantic validation")
			});
		let error = result.expect_err("malformed auth request must be rejected");
		assert_eq!(error, ValidationError::Malformed(expected));
		let response = error.response();
		assert_eq!(response, MALFORMED_RESPONSE);
		assert_ne!(response.status, 401);
		assert_ne!(response.status, 403);
	}

	#[test]
	fn malformed_auth_requests_never_reach_semantic_validation() {
		for method in ["GET", "PUT", "DELETE", "PATCH", "get", "post", ""] {
			assert_malformed(
				method,
				SIGNUP_ROUTE,
				b"alice\nsecret\n",
				MalformedRequest::UnsupportedMethodOrRoute,
			);
		}
		for path in [
			"/api/signup/",
			"/api/Signup",
			"/api/signup?x=1",
			"/api/login/",
			"/api/Login",
			"/api/login/extra",
			"/api/logout/",
			"/api/Logout",
			"/api/logout?x=1",
			"/api/unknown",
			"api/signup",
			"",
		] {
			assert_malformed(
				API_METHOD,
				path,
				b"alice\nsecret\n",
				MalformedRequest::UnsupportedMethodOrRoute,
			);
		}

		for path in [SIGNUP_ROUTE, LOGIN_ROUTE] {
			assert_malformed(
				API_METHOD,
				path,
				b"",
				MalformedRequest::WrongLineCount {
					expected: 2,
					actual: 0,
				},
			);
			assert_malformed(
				API_METHOD,
				path,
				b"alice\n",
				MalformedRequest::WrongLineCount {
					expected: 2,
					actual: 1,
				},
			);
			assert_malformed(
				API_METHOD,
				path,
				b"a\nb\nc\n",
				MalformedRequest::WrongLineCount {
					expected: 2,
					actual: 3,
				},
			);
			assert_malformed(
				API_METHOD,
				path,
				b"alice\nsecret",
				MalformedRequest::InvalidFraming,
			);
			assert_malformed(
				API_METHOD,
				path,
				b"alice\n\xFF\n",
				MalformedRequest::InvalidUtf8,
			);
		}
		assert_malformed(
			API_METHOD,
			LOGOUT_ROUTE,
			b"",
			MalformedRequest::WrongLineCount {
				expected: 1,
				actual: 0,
			},
		);
		assert_malformed(
			API_METHOD,
			LOGOUT_ROUTE,
			b"1\n2\n",
			MalformedRequest::WrongLineCount {
				expected: 1,
				actual: 2,
			},
		);
		assert_malformed(
			API_METHOD,
			LOGOUT_ROUTE,
			b"1",
			MalformedRequest::InvalidFraming,
		);
		assert_malformed(
			API_METHOD,
			LOGOUT_ROUTE,
			b"\xFF\n",
			MalformedRequest::InvalidUtf8,
		);

		let mut invalid_tokens = vec![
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
			"1\r\r".to_owned(),
			"１".to_owned(),
			"١".to_owned(),
			"²".to_owned(),
			"1\u{200B}".to_owned(),
		];
		invalid_tokens.push((u128::from(u64::MAX) + 1).to_string());
		for token in invalid_tokens {
			let body = format!("{token}\n");
			assert_malformed(
				API_METHOD,
				LOGOUT_ROUTE,
				body.as_bytes(),
				MalformedRequest::InvalidToken,
			);
		}
	}

	#[test]
	fn auth_credentials_accept_any_single_line_utf8_without_transformation() {
		let values = vec![
			String::new(),
			" ".to_owned(),
			" leading and trailing ".to_owned(),
			"héllo 😀 こんにちは".to_owned(),
			"nul \u{0000} tab \t end".to_owned(),
			"x".repeat(10_000),
		];

		for value in &values {
			let body = format!("{value}\n{value}\n");

			let signup = decode_request(API_METHOD, SIGNUP_ROUTE, body.as_bytes())
				.expect("signup credentials are arbitrary single-line UTF-8");
			assert_eq!(
				signup,
				Request::Signup(SignupRequest {
					username: value.clone(),
					password: value.clone(),
				})
			);
			assert_eq!(validate_request_shape(&signup), Ok(()));

			let login = decode_request(API_METHOD, LOGIN_ROUTE, body.as_bytes())
				.expect("login credentials are arbitrary single-line UTF-8");
			assert_eq!(
				login,
				Request::Login(LoginRequest {
					username: value.clone(),
					password: value.clone(),
				})
			);
			assert_eq!(validate_request_shape(&login), Ok(()));
		}

		assert_eq!(
			decode_request(API_METHOD, LOGIN_ROUTE, b"alice\n\n").unwrap(),
			Request::Login(LoginRequest {
				username: "alice".to_owned(),
				password: String::new(),
			})
		);
		assert_eq!(
			decode_request(API_METHOD, SIGNUP_ROUTE, b"\nsecret\n").unwrap(),
			Request::Signup(SignupRequest {
				username: String::new(),
				password: "secret".to_owned(),
			})
		);
	}

	#[test]
	fn logout_token_accepts_only_unsigned_decimal_u64() {
		for (body, expected) in [
			("0000\n", 0u64),
			("0007\n", 7),
			("18446744073709551615\n", u64::MAX),
		] {
			let decoded = decode_request(API_METHOD, LOGOUT_ROUTE, body.as_bytes())
				.expect("valid logout token");
			assert_eq!(
				decoded,
				Request::Logout(LogoutRequest {
					token: SessionId::new(expected),
				})
			);
			assert_eq!(validate_request_shape(&decoded), Ok(()));
		}

		let long_zero = "0".repeat(1000);
		let body = format!("{long_zero}\n");
		assert_eq!(
			decode_request(API_METHOD, LOGOUT_ROUTE, body.as_bytes()).unwrap(),
			Request::Logout(LogoutRequest {
				token: SessionId::new(0),
			})
		);

		let overflow = (u128::from(u64::MAX) + 1).to_string();
		let body = format!("{overflow}\n");
		let error = decode_request(API_METHOD, LOGOUT_ROUTE, body.as_bytes()).unwrap_err();
		assert_eq!(error, MalformedRequest::InvalidToken);
		assert_eq!(
			ValidationError::Malformed(error).response(),
			MALFORMED_RESPONSE
		);
	}

	#[test]
	fn signup_accepts_absent_username_and_rejects_duplicates() {
		let mut world = TestWorld::empty();
		let request = SignupRequest {
			username: "alice".to_owned(),
			password: "secret".to_owned(),
		};

		assert_eq!(validate_signup(&world, &request), Ok(&request));

		world
			.accounts
			.insert("alice".to_owned(), "other".to_owned());
		assert_eq!(
			validate_signup(&world, &request),
			Err(SemanticError::SignupFailed)
		);
		assert_eq!(
			ValidationError::Semantic(SemanticError::SignupFailed).response(),
			SIGNUP_FAILED_RESPONSE
		);
	}

	#[test]
	fn signup_compares_usernames_exactly_and_preserves_credentials() {
		let mut world = TestWorld::empty();
		world
			.accounts
			.insert("Alice".to_owned(), "stored".to_owned());
		world.accounts.insert("é".to_owned(), "stored".to_owned());
		world.accounts.insert(String::new(), "stored".to_owned());

		let cases = [
			("alice", "new-secret", true),
			("Alice", "new-secret", false),
			(" Alice ", "new-secret", true),
			("e\u{301}", "café", true),
			("é", "café", false),
			("", "", false),
			("new-user", "päss 😀", true),
		];

		for (username, password, accepted) in cases {
			let request = SignupRequest {
				username: username.to_owned(),
				password: password.to_owned(),
			};
			let result = validate_signup(&world, &request);
			if accepted {
				assert_eq!(result, Ok(&request), "{username:?}");
			} else {
				assert_eq!(result, Err(SemanticError::SignupFailed), "{username:?}");
			}
		}

		world.accounts.remove("");
		let empty = SignupRequest {
			username: String::new(),
			password: "empty-password-allowed".to_owned(),
		};
		assert_eq!(validate_signup(&world, &empty), Ok(&empty));
	}

	#[test]
	fn login_accepts_only_exact_matching_credentials() {
		let mut world = TestWorld::empty();
		world
			.accounts
			.insert("alice".to_owned(), "secret".to_owned());
		world.accounts.insert("é".to_owned(), "café".to_owned());
		world.accounts.insert(String::new(), String::new());

		let cases = [
			("alice", "secret", true),
			("Alice", "secret", false),
			(" alice ", "secret", false),
			("alice", "Secret", false),
			("alice", " secret", false),
			("alice", "secret ", false),
			("é", "café", true),
			("e\u{301}", "café", false),
			("é", "cafe\u{301}", false),
			("", "", true),
			("", "secret", false),
		];

		for (username, password, accepted) in cases {
			let request = LoginRequest {
				username: username.to_owned(),
				password: password.to_owned(),
			};
			let result = validate_login(&world, &request);
			if accepted {
				assert_eq!(result, Ok(&request), "{username:?}");
			} else {
				assert_eq!(result, Err(SemanticError::LoginFailed), "{username:?}");
			}
		}
	}

	#[test]
	fn login_hides_missing_account_versus_wrong_password() {
		let mut world = TestWorld::empty();
		world
			.accounts
			.insert("alice".to_owned(), "secret".to_owned());

		let missing = LoginRequest {
			username: "nobody".to_owned(),
			password: "secret".to_owned(),
		};
		let wrong = LoginRequest {
			username: "alice".to_owned(),
			password: "wrong".to_owned(),
		};
		let missing_result = validate_login(&world, &missing);
		let wrong_result = validate_login(&world, &wrong);

		assert_eq!(missing_result, Err(SemanticError::LoginFailed));
		assert_eq!(wrong_result, Err(SemanticError::LoginFailed));
		assert_eq!(missing_result, wrong_result);
		assert_eq!(
			ValidationError::Semantic(SemanticError::LoginFailed).response(),
			LOGIN_FAILED_RESPONSE
		);
	}

	#[test]
	fn logout_accepts_active_sessions_and_rejects_inactive_sessions() {
		let sid = SessionId::new(7);
		let request = LogoutRequest { token: sid };

		for status in [
			SessionStatus::Active("alice".to_owned()),
			SessionStatus::Active("account-missing".to_owned()),
			SessionStatus::Unused,
			SessionStatus::Revoked,
		] {
			let mut world = TestWorld::empty();
			world.sessions.insert(sid, status.clone());
			let result = validate_logout(&world, &request);
			if matches!(status, SessionStatus::Active(_)) {
				assert_eq!(result, Ok(&request), "{status:?}");
			} else {
				assert_eq!(result, Err(SemanticError::Expired), "{status:?}");
				assert_eq!(
					ValidationError::Semantic(SemanticError::Expired).response(),
					SESSION_EXPIRED_RESPONSE
				);
			}
		}

		let missing_world = TestWorld::empty();
		assert_eq!(
			validate_logout(&missing_world, &request),
			Err(SemanticError::Expired)
		);

		let mut active_world = TestWorld::empty();
		active_world
			.sessions
			.insert(sid, SessionStatus::Active("alice".to_owned()));
		let unknown = LogoutRequest {
			token: SessionId::new(8),
		};
		assert_eq!(
			validate_logout(&active_world, &unknown),
			Err(SemanticError::Expired)
		);
	}

	// Mirrors ImplProofs.auth-validation-uses-only-required-lookups and
	// ImplProofs.auth-validation-leaves-world-unchanged.
	#[test]
	fn auth_validation_uses_only_required_lookups_and_never_mutates() {
		let world = RecordingWorld::default();

		let signup = SignupRequest {
			username: "new-user".to_owned(),
			password: "new-password".to_owned(),
		};
		assert_eq!(validate_signup(&world, &signup), Ok(&signup));
		assert_eq!(world.exists_calls.get(), 1);
		assert_eq!(world.password_calls.get(), 0);
		assert_eq!(world.session_calls.get(), 0);

		let login = LoginRequest {
			username: "alice".to_owned(),
			password: "secret".to_owned(),
		};
		assert_eq!(validate_login(&world, &login), Ok(&login));
		assert_eq!(world.exists_calls.get(), 1);
		assert_eq!(world.password_calls.get(), 1);
		assert_eq!(world.session_calls.get(), 0);

		let logout = LogoutRequest {
			token: SessionId::new(9),
		};
		assert_eq!(validate_logout(&world, &logout), Ok(&logout));
		assert_eq!(world.exists_calls.get(), 1);
		assert_eq!(world.password_calls.get(), 1);
		assert_eq!(world.session_calls.get(), 1);
	}

	// Mirrors ImplProofs.spec-failure-wire-mapping for the auth outcomes.
	#[test]
	fn auth_failure_responses_use_the_shared_wire_contract() {
		for (error, expected) in [
			(SemanticError::SignupFailed, SIGNUP_FAILED_RESPONSE),
			(SemanticError::LoginFailed, LOGIN_FAILED_RESPONSE),
			(SemanticError::Expired, SESSION_EXPIRED_RESPONSE),
		] {
			let validation = ValidationError::Semantic(error);
			assert_eq!(validation.response(), expected);
			assert_eq!(validation.response().content_type, JSON_CONTENT_TYPE);
			assert_ne!(validation.response().status, 200);
		}
	}

	// Mirrors ImplProofs.signup-decision-matches-spec.
	#[quickcheck]
	fn prop_signup_decision_matches_spec(world: TestWorld) -> bool {
		let request = SignupRequest {
			username: world.query_username.clone(),
			password: world.query_password.clone(),
		};
		let exists = world.account_exists(&world.query_username);

		match validate_signup(&world, &request) {
			Ok(accepted) => !exists && accepted == &request,
			Err(SemanticError::SignupFailed) => exists,
			Err(_) => false,
		}
	}

	// Mirrors ImplProofs.login-decision-matches-spec.
	#[quickcheck]
	fn prop_login_decision_matches_spec(world: TestWorld) -> bool {
		let request = LoginRequest {
			username: world.query_username.clone(),
			password: world.query_password.clone(),
		};
		let expected = world
			.password_for(&world.query_username)
			.is_some_and(|stored| stored == world.query_password.as_str());

		match validate_login(&world, &request) {
			Ok(accepted) => expected && accepted == &request,
			Err(SemanticError::LoginFailed) => !expected,
			Err(_) => false,
		}
	}

	// Mirrors ImplProofs.logout-decision-matches-spec.
	#[quickcheck]
	fn prop_logout_decision_matches_spec(world: TestWorld) -> bool {
		let request = LogoutRequest {
			token: world.query_session,
		};
		let active = matches!(
			world.session_status(world.query_session),
			SessionStatus::Active(_)
		);

		match validate_logout(&world, &request) {
			Ok(accepted) => active && accepted == &request,
			Err(SemanticError::Expired) => !active,
			Err(_) => false,
		}
	}

	// Mirrors ImplProofs.auth-validation-leaves-world-unchanged.
	#[quickcheck]
	fn prop_auth_validation_leaves_world_unchanged(world: TestWorld) -> bool {
		let before = world.clone();
		let signup = SignupRequest {
			username: world.query_username.clone(),
			password: world.query_password.clone(),
		};
		let _ = validate_signup(&world, &signup);
		let login = LoginRequest {
			username: world.query_username.clone(),
			password: world.query_password.clone(),
		};
		let _ = validate_login(&world, &login);
		let logout = LogoutRequest {
			token: world.query_session,
		};
		let _ = validate_logout(&world, &logout);

		world == before
	}
}
