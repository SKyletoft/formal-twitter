//! Unit tests for the HTTP dispatch layer (`server.rs`): [`server::rebuild`],
//! the wired route/method matching, the 404 catcher, and the pass-through of
//! [`formal_twitter::request::parse_action`]'s decisions.
//!
//! `rebuild` reconstructs the raw request text from the parts Rocket hands the
//! handler — the request line, every header verbatim, the blank line, then the
//! body — and `dispatch` parses it with `parse_action` and answers with the
//! command `from-input` (`Interface.agda:346`) assigns to the parsed action.
//! These tests pin `rebuild`'s output shape and the dispatch contract that
//! `tests/server.rs` checks end to end: the thirteen wired routes answer their
//! command, a wrong method or an unknown path lands in the 404 catcher with
//! the same JSON the parser gives for `BadRoute`, and a field-level rejection
//! passes through as `parse_error_response`'s 400.
//!
//! The wire mirror lives here exactly as in `tests/server.rs` and
//! `tests/request_parsing.rs` (each test crate is separate): `to_request` of
//! `Interface.agda:52` — the request line, the four fixed headers, a blank
//! line, then the body lines joined by `unlines-crlf`. The local client sets
//! no `Content-Length` of its own, so the tests set it to the body's byte
//! length (the same contract `tests/server.rs` relies on).
//!
//! Every QuickCheck property names the proof in `backend/ImplProofs.agda`
//! section 10.2 that checks the same thing; the `rebuild` shape lemmas and the
//! dispatch composition lemmas live there too. The transport-level rejections
//! (`MissingContentLength`, `BadContentLength`, `TruncatedBody`) are unreachable
//! over the wire — Rocket's own HTTP parsing rejects those requests before the
//! handler runs — so they stay pinned at the function level by
//! `parse_error_response_maps_every_variant` in `tests/response_serialization.rs`
//! and are not re-tested here.

use std::sync::OnceLock;

use quickcheck::Arbitrary;
use quickcheck::Gen;
use quickcheck::quickcheck;

use formal_twitter::request::HOST;
use formal_twitter::request::parse_action;
use formal_twitter::request::{Action, LoginToken, ParseError, TweetId};
use formal_twitter::server;
use formal_twitter::step::Command;
use rocket::http::{Header, HeaderMap, Method, Status};
use rocket::local::asynchronous::{Client, LocalRequest};
use rocket::serde::json::{Value, serde_json};
use rocket::tokio::sync::OnceCell;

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
/// `Interface.agda:52` joins (the mirror in `tests/request_parsing.rs`).
fn body_lines(a: &Action) -> (&'static str, Vec<String>) {
	let n = |x: i32| x.to_string();
	match a {
		Action::PostTweet(tk, txt) => ("post-tweet", vec![n(tk.0), txt.clone()]),
		Action::PostReply(tk, txt, twt) => ("post-reply", vec![n(tk.0), txt.clone(), n(twt.0)]),
		Action::DeleteTweet(tk, twt) => ("delete-tweet", vec![n(tk.0), n(twt.0)]),
		Action::Like(tk, twt) => ("like-tweet", vec![n(tk.0), n(twt.0)]),
		Action::Unlike(tk, twt) => ("unlike-tweet", vec![n(tk.0), n(twt.0)]),
		Action::Follow(tk, u) => ("follow-user", vec![n(tk.0), u.clone()]),
		Action::Unfollow(tk, u) => ("unfollow-user", vec![n(tk.0), u.clone()]),
		Action::GetTweet(Some(tk), twt) => ("get-tweet", vec![n(tk.0), n(twt.0)]),
		Action::GetTweet(None, twt) => ("get-tweet", vec![n(twt.0)]),
		Action::GlobalTimeline(Some(tk), len) => ("global-timeline", vec![n(tk.0), n(*len as i32)]),
		Action::GlobalTimeline(None, len) => ("global-timeline", vec![n(*len as i32)]),
		Action::PrivateTimeline(tk, len) => ("private-timeline", vec![n(tk.0), n(*len as i32)]),
		Action::Login(u, p) => ("login", vec![u.clone(), p.clone()]),
		Action::Logout(tk) => ("logout", vec![n(tk.0)]),
		Action::Signup(u, p) => ("signup", vec![u.clone(), p.clone()]),
	}
}

/// The spec's `to-request`: the request line, the four fixed headers with
/// `Content-Length` = the octet length of the body, a blank line, then the
/// body lines (the mirror in `tests/request_parsing.rs`).
fn to_request(a: &Action) -> String {
	let (route, lines) = body_lines(a);
	let body = unlines_crlf(&lines);
	let mut all = vec![
		format!("POST /api/{route} HTTP/1.1"),
		format!("Host: {HOST}"),
		"Accept: application/json".to_string(),
		"Content-Type: text/plain; charset=utf-8".to_string(),
		format!("Content-Length: {}", body.len()),
		String::new(),
	];
	all.extend(lines);
	unlines_crlf(&all)
}

/// The spec's four fixed headers (`Interface.agda:55-58`) as the `HeaderMap`
/// the handler rebuilds carries them, in the spec's order, with the given
/// `Content-Length`.
fn spec_headers(content_length: usize) -> HeaderMap<'static> {
	let mut headers = HeaderMap::new();
	headers.add(Header::new("Host", HOST));
	headers.add(Header::new("Accept", "application/json"));
	headers.add(Header::new("Content-Type", "text/plain; charset=utf-8"));
	headers.add(Header::new("Content-Length", content_length.to_string()));
	headers
}

// ---------------------------------------------------------------------------
// Generators (the mirror of `tests/server.rs`)
// ---------------------------------------------------------------------------

/// An in-range `i32` (the spec's `Nat` narrowed, as the backend does).
#[derive(Clone, Debug)]
struct InRange(i32);

impl Arbitrary for InRange {
	fn arbitrary(g: &mut Gen) -> Self {
		InRange(i32::arbitrary(g).rem_euclid(i32::MAX))
	}
}

/// A character pool that stresses the CRLF remainder logic: letters, digits,
/// spaces, and — when `crlf` is set — CR and LF. Usernames are generated
/// without CR/LF (a username is a single wire line); tweet text and passwords
/// are generated with them (the remainder logic must recover them).
fn gen_text(g: &mut Gen, crlf: bool) -> String {
	let mut pool: Vec<char> = "abcXYZ019 \t!#%".chars().collect();
	if crlf {
		pool.push('\r');
		pool.push('\n');
	}
	let len = usize::arbitrary(g) % 8;
	(0..len)
		.map(|_| pool[usize::arbitrary(g) % pool.len()])
		.collect()
}

/// The generated actions, boxed in a local type: the orphan rule forbids
/// implementing `Arbitrary` for the crate's `Action` in a test crate.
#[derive(Clone, Debug)]
struct GenAction(Action);

impl Arbitrary for GenAction {
	fn arbitrary(g: &mut Gen) -> Self {
		let tok = LoginToken(InRange::arbitrary(g).0);
		let twt = TweetId(InRange::arbitrary(g).0);
		let txt = gen_text(g, true);
		let user = gen_text(g, false);
		let len = usize::arbitrary(g) % 16;
		GenAction(match usize::arbitrary(g) % 13 {
			0 => Action::PostTweet(tok, txt),
			1 => Action::PostReply(tok, txt, twt),
			2 => Action::DeleteTweet(tok, twt),
			3 => Action::Like(tok, twt),
			4 => Action::Unlike(tok, twt),
			5 => Action::Follow(tok, user),
			6 => Action::Unfollow(tok, user),
			7 => Action::GetTweet(Some(tok), twt),
			8 => Action::GetTweet(None, twt),
			9 => Action::GlobalTimeline(Some(tok), len),
			10 => Action::GlobalTimeline(None, len),
			11 => Action::PrivateTimeline(tok, len),
			_ => match usize::arbitrary(g) % 3 {
				0 => Action::Login(user, txt),
				1 => Action::Signup(user, txt),
				_ => Action::Logout(tok),
			},
		})
	}
}

// ---------------------------------------------------------------------------
// The local client (the mirror of `tests/server.rs`)
// ---------------------------------------------------------------------------

/// The wired server under test, launched once for the whole file: the
/// dispatch is stateless (routes return parsed commands only), so one client
/// serves every request.
static CLIENT: OnceLock<OnceCell<Client>> = OnceLock::new();

async fn client() -> &'static Client {
	CLIENT
		.get_or_init(OnceCell::new)
		.get_or_init(|| async {
			Client::tracked(server::rocket())
				.await
				.expect("the local client cannot launch the wired server")
		})
		.await
}

/// The local client does not synthesize `Content-Length`; a real client always
/// sends it, so the tests set it to the body's byte length.
fn with_content_length<'a>(request: LocalRequest<'a>, body: &str) -> LocalRequest<'a> {
	let mut request = request;
	request.add_header(Header::new("Content-Length", body.len().to_string()));
	request
}

/// POST `body` to `/api/<route>` and answer with the status and the JSON body
/// (if any).
async fn post(route: &str, body: &str) -> (Status, Option<Value>) {
	let request = with_content_length(client().await.post(format!("/api/{route}")), body);
	let request = request.body(body);
	let response = request.dispatch().await;
	(response.status(), response.into_json::<Value>().await)
}

/// Run a future on a dedicated runtime: the QuickCheck harness is synchronous,
/// and the local client needs an async context.
fn dispatch_sync<F: std::future::Future>(f: F) -> F::Output {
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

/// The JSON body of a successful dispatch: the command `from-input`
/// (`Interface.agda:346`) assigns to `a`, serialized exactly as the handler
/// serializes it.
fn expected(a: &Action) -> Value {
	serde_json::to_value(Command::from(a.clone())).unwrap()
}

// ---------------------------------------------------------------------------
// Unit tests: `rebuild` (the pure request-reconstruction function)
// ---------------------------------------------------------------------------

#[test]
fn rebuild_matches_the_spec_request_line() {
	// Proof: `rb-request-line`, `rb-block-shape`, `rb-body-verbatim` in
	// ImplProofs.agda section 10.2.
	let a = Action::PostTweet(LoginToken(7), "hi".to_string());
	let (route, lines) = body_lines(&a);
	let body = unlines_crlf(&lines);
	let rebuilt = server::rebuild(
		Method::Post,
		&format!("/api/{route}"),
		&spec_headers(body.len()),
		&body,
	);
	// Byte for byte the spec's `to_request`: the request line, the four fixed
	// headers, a blank line, then the body.
	assert_eq!(rebuilt, to_request(&a));
	assert!(rebuilt.starts_with("POST /api/post-tweet HTTP/1.1\r\n"));
	assert!(rebuilt.ends_with("\r\n\r\n7\r\nhi\r\n"));
}

#[test]
fn rebuild_headers_verbatim() {
	// Proof: `rb-block-shape`, `rb-hdr-line` in ImplProofs.agda section 10.2.
	// Several headers are emitted in iteration order (Rocket 0.5's `HeaderMap`
	// is an insertion-ordered `IndexMap`), with their values untouched — spaces,
	// `;`, and case survive — and `Content-Length` as sent.
	let mut headers = HeaderMap::new();
	headers.add(Header::new("X-Custom", "value_1"));
	headers.add(Header::new("X-Other", "other"));
	headers.add(Header::new("Content-Length", "3"));
	let rebuilt = server::rebuild(Method::Post, "/api/logout", &headers, "7\r\n");
	assert_eq!(
		rebuilt,
		"POST /api/logout HTTP/1.1\r\nX-Custom: value_1\r\nX-Other: other\r\nContent-Length: 3\r\n\r\n7\r\n"
	);
}

#[test]
fn rebuild_no_headers() {
	// Proof: `rb-no-headers` in ImplProofs.agda section 10.2.
	// An empty `HeaderMap` yields just the request line, the blank line, and
	// the body.
	let rebuilt = server::rebuild(Method::Post, "/api/logout", &HeaderMap::new(), "7\r\n");
	assert_eq!(rebuilt, "POST /api/logout HTTP/1.1\r\n\r\n7\r\n");
}

#[test]
fn rebuild_empty_body() {
	// Proof: `rb-body-verbatim` in ImplProofs.agda section 10.2.
	// An empty body ends the output right after the blank line.
	let rebuilt = server::rebuild(Method::Post, "/api/logout", &spec_headers(0), "");
	assert_eq!(
		rebuilt,
		"POST /api/logout HTTP/1.1\r\nHost: api.example.com\r\nAccept: application/json\r\nContent-Type: text/plain; charset=utf-8\r\nContent-Length: 0\r\n\r\n"
	);
	assert!(rebuilt.ends_with("\r\n\r\n"));
}

#[test]
fn rebuild_target_verbatim() {
	// Proof: `rb-request-line` in ImplProofs.agda section 10.2.
	// The target is embedded unaltered — `rebuild` does no encoding — so a
	// target with a query string appears verbatim in the request line.
	let rebuilt = server::rebuild(
		Method::Post,
		"/api/get-tweet?x=1&y=2",
		&HeaderMap::new(),
		"",
	);
	assert_eq!(rebuilt, "POST /api/get-tweet?x=1&y=2 HTTP/1.1\r\n\r\n");
}

// ---------------------------------------------------------------------------
// Property (has a matching proof in ImplProofs.agda section 10.2)
// ---------------------------------------------------------------------------

quickcheck! {
	/// `rebuild` feeds `parse_action`: rebuilding a generated `Action`'s
	/// request from its parts (route, the four fixed headers with the body's
	/// byte length, the wire body) and parsing it recovers the action — for
	/// every one of the thirteen constructors, including free text that itself
	/// contains CRLF. Proofs: `rb-body-verbatim` and `rb-wireLines` composed
	/// with the `rt-*` round trips of ImplProofs.agda section 9.3 (the
	/// dispatch identity through `rebuild`).
	fn prop_rebuild_feeds_parse_action(a: GenAction) -> bool {
		let a = a.0;
		let (route, lines) = body_lines(&a);
		let body = unlines_crlf(&lines);
		let rebuilt = server::rebuild(
			Method::Post,
			&format!("/api/{route}"),
			&spec_headers(body.len()),
			&body,
		);
		parse_action(&rebuilt) == Ok(a)
	}
}

// ---------------------------------------------------------------------------
// Unit tests: route/method matching over the wire
// ---------------------------------------------------------------------------

#[rocket::async_test]
async fn all_thirteen_routes_dispatch_their_command() {
	// One concrete value per `Action` constructor, posted over the wire: the
	// 13 routes of `server.rs` answer the 13 `from-input` equations, and the
	// route names are exactly the parser's table (a 14th name 404s). Proofs:
	// the `wd-*` lemmas of ImplProofs.agda section 10 instantiated at these
	// values, and `route?-known`/`route?-unknown-rejected` of section 9.5.
	let cases: Vec<(Action, &str)> = vec![
		(
			Action::PostTweet(LoginToken(7), "hi".to_string()),
			"post-tweet",
		),
		(
			Action::PostReply(LoginToken(7), "re".to_string(), TweetId(3)),
			"post-reply",
		),
		(
			Action::DeleteTweet(LoginToken(7), TweetId(3)),
			"delete-tweet",
		),
		(Action::Like(LoginToken(7), TweetId(3)), "like-tweet"),
		(Action::Unlike(LoginToken(7), TweetId(3)), "unlike-tweet"),
		(
			Action::Follow(LoginToken(7), "bob".to_string()),
			"follow-user",
		),
		(
			Action::Unfollow(LoginToken(7), "bob".to_string()),
			"unfollow-user",
		),
		(
			Action::GetTweet(Some(LoginToken(7)), TweetId(3)),
			"get-tweet",
		),
		(Action::GetTweet(None, TweetId(3)), "get-tweet"),
		(
			Action::GlobalTimeline(Some(LoginToken(7)), 2),
			"global-timeline",
		),
		(Action::GlobalTimeline(None, 2), "global-timeline"),
		(
			Action::PrivateTimeline(LoginToken(7), 2),
			"private-timeline",
		),
		(
			Action::Login("alice".to_string(), "pw".to_string()),
			"login",
		),
		(Action::Logout(LoginToken(7)), "logout"),
		(
			Action::Signup("alice".to_string(), "pw".to_string()),
			"signup",
		),
	];
	assert_eq!(cases.len(), 15);
	for (a, route) in cases {
		let (route_of_a, lines) = body_lines(&a);
		assert_eq!(route_of_a, route);
		let body = unlines_crlf(&lines);
		let (status, json) = post(route, &body).await;
		assert_eq!(status, Status::Ok, "{a:?}");
		assert_eq!(json, Some(expected(&a)), "{a:?}");
	}
	// The 14th name is not one of the thirteen: the catcher answers 404.
	let (status, _) = post("delete-account", "7\r\n").await;
	assert_eq!(status, Status::NotFound);
}

#[rocket::async_test]
async fn wrong_methods_are_404() {
	// A known route with a wrong method: Rocket's router matches the method
	// too, so the request matches no route and the catcher answers 404 with
	// the `BadRoute` JSON — the handler never runs. Proofs:
	// `route?-method-rejected` of ImplProofs.agda section 9.5 and
	// `catcher-≡-er-bad-route` of section 10.2.
	for route in [
		"post-tweet",
		"post-reply",
		"delete-tweet",
		"like-tweet",
		"unlike-tweet",
		"follow-user",
		"unfollow-user",
		"get-tweet",
		"global-timeline",
		"private-timeline",
		"login",
		"logout",
		"signup",
	] {
		let get = client().await.get(format!("/api/{route}")).dispatch().await;
		assert_eq!(get.status(), Status::NotFound, "GET {route}");
		let put = client()
			.await
			.put(format!("/api/{route}"))
			.body("7\r\n")
			.dispatch()
			.await;
		assert_eq!(put.status(), Status::NotFound, "PUT {route}");
		let delete = client()
			.await
			.delete(format!("/api/{route}"))
			.dispatch()
			.await;
		assert_eq!(delete.status(), Status::NotFound, "DELETE {route}");
	}
}

#[rocket::async_test]
async fn near_miss_routes_are_404() {
	// The router matches the path exactly: a trailing slash, an uppercase
	// name, a wrong prefix, or the bare `/api/` matches no route, so the
	// catcher answers 404 with the `BadRoute` JSON. Proofs:
	// `near-miss-trailing-slash`, `near-miss-uppercase`, `near-miss-bare-api`,
	// and `route?-path-rejected` (a wrong prefix is not under `/api/`) of
	// ImplProofs.agda, and `catcher-≡-er-bad-route` of section 10.2.
	for path in ["/api/login/", "/api/LOGIN", "/apix/logout", "/api/"] {
		let response = with_content_length(client().await.post(path), "7\r\n")
			.body("7\r\n")
			.dispatch()
			.await;
		assert_eq!(response.status(), Status::NotFound, "{path}");
		assert_eq!(
			response
				.into_json::<Value>()
				.await
				.map(|v| v["error"].clone()),
			Some(serde_json::json!("BadRoute")),
			"{path}"
		);
	}
}

// ---------------------------------------------------------------------------
// Unit tests: the 404 catcher and the parse_action pass-through
// ---------------------------------------------------------------------------

#[rocket::async_test]
async fn catcher_json_is_bad_route_response() {
	// The catcher's status and JSON deep-equal `parse_error_response`'s for
	// `BadRoute` — the module-doc claim that an unmatched route gets "the same
	// 404 JSON the parser gives for `BadRoute`". Proof:
	// `catcher-≡-er-bad-route` in ImplProofs.agda section 10.2.
	let (expected_status, expected_body) = server::parse_error_response(ParseError::BadRoute);
	let response = with_content_length(client().await.post("/api/delete-account"), "7\r\n")
		.body("7\r\n")
		.dispatch()
		.await;
	assert_eq!(response.status(), expected_status);
	assert_eq!(
		response.into_json::<Value>().await,
		Some(serde_json::to_value(&expected_body.0).unwrap())
	);
}

#[rocket::async_test]
async fn dispatch_passes_wrong_field_count() {
	// A field-level rejection passes through as `parse_error_response`: logout
	// with two lines is `WrongFieldCount`, answered with the 400 the function
	// maps it to. Proof: `disp-err-wrong-field-count` in ImplProofs.agda
	// section 10.2.
	let (expected_status, expected_body) =
		server::parse_error_response(ParseError::WrongFieldCount);
	let (status, json) = post("logout", "7\r\n8\r\n").await;
	assert_eq!(status, expected_status);
	assert_eq!(json, Some(serde_json::to_value(&expected_body.0).unwrap()));
}

#[rocket::async_test]
async fn dispatch_passes_bad_number() {
	// A non-canonical token passes through as `BadNumber`. Proof:
	// `disp-err-bad-number` in ImplProofs.agda section 10.2.
	let (expected_status, expected_body) = server::parse_error_response(ParseError::BadNumber);
	let (status, json) = post("logout", "+7\r\n").await;
	assert_eq!(status, expected_status);
	assert_eq!(json, Some(serde_json::to_value(&expected_body.0).unwrap()));
}

// ---------------------------------------------------------------------------
// Property (has a matching proof in ImplProofs.agda section 10.2)
// ---------------------------------------------------------------------------

quickcheck! {
	/// The dispatch identity composed through the full pipeline: the wire
	/// response to a generated `Action`'s `to_request` body equals the command
	/// `from-input` assigns to the action parsed from the spec text locally —
	/// the handler's `rebuild` + `parse_action` pipeline agrees with parsing the
	/// spec request. Distinct from `prop_dispatch_roundtrip` (which checks the
	/// `Command::from(a)` identity directly): this routes the expectation
	/// through `parse_action`. Proofs: `disp-ok` composed with the `fi-*` and
	/// `js-*` lemmas of ImplProofs.agda sections 9.4 and 10.1.
	fn prop_dispatch_matches_locally_parsed_spec_request(a: GenAction) -> bool {
		let a = a.0;
		let (route, lines) = body_lines(&a);
		let body = unlines_crlf(&lines);
		let (status, json) = dispatch_sync(post(route, &body));
		let parsed = parse_action(&to_request(&a)).expect("the spec request parses");
		let want = serde_json::to_value(Command::from(parsed)).unwrap();
		status == Status::Ok && json == Some(want)
	}
}
