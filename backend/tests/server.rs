//! Network integration tests for the wired Rocket routes (`server.rs`):
//! every request is dispatched over the local Rocket client, and the
//! response body must be the parsed [`Command`] the spec's `from-input`
//! (`Interface.agda:346`) assigns to the action.
//!
//! The wire mirror lives here exactly as in `tests/request_parsing.rs` (a
//! separate crate): `to_request` of `Interface.agda:52` — the request line,
//! the fixed headers, a blank line, then the body lines joined by
//! `unlines-crlf`. The local client sets `Content-Length` itself, so the
//! body is what varies; the rebuilt request the handler parses carries the
//! route, the headers and the body verbatim.
//!
//! Every QuickCheck property names the proof in `backend/ImplProofs.agda`
//! section 10 that checks the same thing. The error-class unit tests are
//! transport-contract checks of what is reachable over the wire: Rocket's
//! own HTTP parsing enforces `Content-Length` and rejects malformed request
//! lines before the handler runs, so `MissingContentLength`, `TruncatedBody`
//! and `BadContentLength` are unreachable here and stay unit-tested at the
//! parser level (`tests/request_parsing.rs`); the route/method mismatches
//! surface as 404s — Rocket's router matches the method too, and the catcher
//! answers with the same JSON shape the parser's `BadRoute` maps to.

use std::sync::OnceLock;

use quickcheck::Arbitrary;
use quickcheck::Gen;
use quickcheck::quickcheck;

use formal_twitter::request::{Action, LoginToken, TweetId};
use formal_twitter::server;
use formal_twitter::step::Command;
use rocket::http::{Header, Status};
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

// ---------------------------------------------------------------------------
// Generators (the mirror of `tests/request_parsing.rs`)
// ---------------------------------------------------------------------------

/// An in-range `i32` (the spec's `Nat` narrowed, as the backend does).
#[derive(Clone, Debug)]
struct InRange(i32);

impl Arbitrary for InRange {
	fn arbitrary(g: &mut Gen) -> Self {
		InRange(i32::arbitrary(g).rem_euclid(i32::MAX))
	}
}

/// A character pool that stresses the CRLF remainder logic: letters,
/// digits, spaces, and — when `crlf` is set — CR and LF. Usernames are
/// generated without CR/LF (a username is a single wire line); tweet text
/// and passwords are generated with them (the remainder logic must
/// recover them).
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
// The local client
// ---------------------------------------------------------------------------

/// The wired server under test, launched once for the whole file: the
/// dispatch is stateless (routes return parsed commands only), so one
/// client serves every request. The cell is tokio's: the client is created
/// on whichever runtime first asks for it, and every dispatch runs inline
/// on the caller's runtime.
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

/// POST `body` to `/api/<route>` and answer with the status and the JSON
/// body (if any).
/// The local client does not synthesize `Content-Length`; a real client
/// always sends it, so the tests set it to the body's byte length.
fn with_content_length<'a>(request: LocalRequest<'a>, body: &str) -> LocalRequest<'a> {
	let mut request = request;
	request.add_header(Header::new("Content-Length", body.len().to_string()));
	request
}

/// POST `body` to `/api/<route>` and answer with the status and the JSON
/// body (if any).
async fn post(route: &str, body: &str) -> (Status, Option<Value>) {
	let request = with_content_length(client().await.post(format!("/api/{route}")), body);
	let request = request.body(body);
	let response = request.dispatch().await;
	(response.status(), response.into_json::<Value>().await)
}

/// Run a future on a dedicated runtime: the QuickCheck harness is
/// synchronous, and the local client needs an async context.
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
// Property (has a matching proof in ImplProofs.agda section 10)
// ---------------------------------------------------------------------------

quickcheck! {
	/// The dispatch identity over the wire: POSTing the spec's `to-request`
	/// body of a generated `Action` answers 200 with the JSON of
	/// `Command::from(a)` — the command `from-input` assigns to it — for
	/// every one of the thirteen constructors, including free text that
	/// itself contains CRLF (the remainder logic) and both anonymous and
	/// logged-in shapes of `get-tweet`/`global-timeline`. Proofs:
	/// `wd-post-tweet`, `wd-post-reply`, `wd-delete-tweet`, `wd-like`,
	/// `wd-unlike`, `wd-follow`, `wd-unfollow`, `wd-get-tweet-auth`,
	/// `wd-get-tweet-anon`, `wd-global-timeline-auth`,
	/// `wd-global-timeline-anon`, `wd-private-timeline`, `wd-login`,
	/// `wd-logout`, `wd-signup` in ImplProofs.agda section 10.
	fn prop_dispatch_roundtrip(a: GenAction) -> bool {
		let a = a.0;
		let (route, lines) = body_lines(&a);
		let body = unlines_crlf(&lines);
		let (status, json) = dispatch_sync(post(route, &body));
		status == Status::Ok && json == Some(expected(&a))
	}
}

// ---------------------------------------------------------------------------
// Unit tests: the reachable response classes (transport contracts)
// ---------------------------------------------------------------------------

#[rocket::async_test]
async fn all_thirteen_routes_answer_their_command() {
	// One concrete value per `Action` constructor, posted over the wire:
	// the 13 routes of `server.rs` answer the 13 `from-input` equations.
	// Proofs: the `wd-*` lemmas of ImplProofs.agda section 10 instantiated
	// at these values.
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
}

#[rocket::async_test]
async fn unknown_route_is_404_bad_route() {
	// The catcher answers with the same JSON the parser's `BadRoute` maps
	// to. Transport contract: the spec emits no unknown route.
	let response = with_content_length(client().await.post("/api/delete-account"), "7\r\n")
		.body("7\r\n")
		.dispatch()
		.await;
	assert_eq!(response.status(), Status::NotFound);
	assert_eq!(
		response.into_json::<Value>().await,
		Some(serde_json::json!({
			"error": "BadRoute",
			"message": "the route or method is not one of the thirteen API endpoints",
		}))
	);
	// A path outside `/api` is the same 404.
	let response = with_content_length(client().await.post("/nope"), "7\r\n")
		.body("7\r\n")
		.dispatch()
		.await;
	assert_eq!(response.status(), Status::NotFound);
}

#[rocket::async_test]
async fn wrong_method_is_404_bad_route() {
	// A known route with a wrong method: Rocket's router matches the method
	// too, so the request matches no route and the catcher answers 404 —
	// the same JSON the parser's `BadRoute` maps to. Transport contract
	// (Rocket 0.5 emits no 405 of its own).
	let response = client().await.get("/api/logout").dispatch().await;
	assert_eq!(response.status(), Status::NotFound);
	assert_eq!(
		response
			.into_json::<Value>()
			.await
			.map(|v| v["error"].clone()),
		Some(serde_json::json!("BadRoute"))
	);
}

#[rocket::async_test]
async fn empty_body_for_required_fields_is_400_wrong_field_count() {
	// Reachable over the wire: the client sends `Content-Length: 0`, the
	// handler parses, and the endpoint's field count rejects the empty body.
	// Proofs: `parseNum1-empty-nothing`, `parseTokTextNum-empty-nothing`,
	// `parseNum2-empty-nothing` in ImplProofs.agda (the parser-level side).
	let (status, json) = post("logout", "").await;
	assert_eq!(status, Status::BadRequest);
	assert_eq!(
		json,
		Some(serde_json::json!({
			"error": "WrongFieldCount",
			"message": "the body does not have the field count the endpoint expects",
		}))
	);
	let (status, _) = post("post-reply", "7\r\n").await;
	assert_eq!(status, Status::BadRequest);
	let (status, _) = post("delete-tweet", "").await;
	assert_eq!(status, Status::BadRequest);
}

#[rocket::async_test]
async fn wrong_field_count_over_the_wire_is_400() {
	// logout with two lines: exactly one is expected. Proof:
	// `parseNum1-wrong-count` in ImplProofs.agda.
	let (status, json) = post("logout", "7\r\n8\r\n").await;
	assert_eq!(status, Status::BadRequest);
	assert_eq!(
		json.map(|v| v["error"].clone()),
		Some(serde_json::json!("WrongFieldCount"))
	);
	// delete-tweet with three lines. Proof: `parseNum2-wrong-count`.
	let (status, _) = post("delete-tweet", "1\r\n2\r\n3\r\n").await;
	assert_eq!(status, Status::BadRequest);
	// get-tweet with three lines. Proof: `parseOptTok-wrong-count`.
	let (status, _) = post("get-tweet", "1\r\n2\r\n3\r\n").await;
	assert_eq!(status, Status::BadRequest);
}

#[rocket::async_test]
async fn bad_number_over_the_wire_is_400() {
	// A non-canonical token: sign, space and letter are all non-digits.
	// Proof: `decode-rejects-non-digit` in ImplProofs.agda.
	for bad in ["+7", "-7", " 7", "7x", "x7", "7.0"] {
		let (status, json) = post("logout", &format!("{bad}\r\n")).await;
		assert_eq!(status, Status::BadRequest, "{bad}");
		assert_eq!(
			json.map(|v| v["error"].clone()),
			Some(serde_json::json!("BadNumber")),
			"{bad}"
		);
	}
	// A decimal at or above 2^31 (the `i32` narrowing): rejected too.
	// Proof: `decode≤-overflow` in ImplProofs.agda.
	let (status, _) = post("logout", "99999999999999999999\r\n").await;
	assert_eq!(status, Status::BadRequest);
}

#[rocket::async_test]
async fn invalid_utf8_body_is_400() {
	// The spec's wire format is text; a non-UTF-8 body has no `ParseError`
	// counterpart and the handler rejects it before parsing. Transport
	// contract.
	let raw = vec![0xff, 0xfe, 0x0d, 0x0a];
	let mut request = client().await.post("/api/logout");
	request.add_header(Header::new("Content-Length", raw.len().to_string()));
	let response = request.body(raw).dispatch().await;
	assert_eq!(response.status(), Status::BadRequest);
	assert_eq!(
		response
			.into_json::<Value>()
			.await
			.map(|v| v["error"].clone()),
		Some(serde_json::json!("InvalidBody"))
	);
}

#[rocket::async_test]
async fn oversize_body_is_413() {
	// The dispatch limit guards memory; the spec bounds no body. Transport
	// contract.
	let body = "7\r\n".to_string().repeat(400_000);
	assert!(body.len() > 1024 * 1024);
	let response = with_content_length(client().await.post("/api/post-tweet"), &body)
		.body(body)
		.dispatch()
		.await;
	assert_eq!(response.status(), Status::PayloadTooLarge);
	assert_eq!(
		response
			.into_json::<Value>()
			.await
			.map(|v| v["error"].clone()),
		Some(serde_json::json!("BodyTooLarge"))
	);
}
