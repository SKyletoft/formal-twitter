//! Network integration tests: the backend binary runs as a subprocess
//! against a temporary SQLite database (see `tests/harness`), and requests
//! go over real TCP. The harness is reusable — future integration test files
//! reuse it the same way (`mod harness;`).
//!
//! The smoke tests ([`index_serves_modern_frontend_html`],
//! [`app_js_serves_modern_frontend_script`],
//! [`style_css_serves_modern_frontend_stylesheet`], [`post_tweet_over_http`],
//! [`expired_session_over_http`], [`data_survives_restart`]) validate the
//! harness end-to-end. [`index_serves_modern_frontend_html`] pins `GET /`
//! serving the modern frontend HTML (`frontend/modern/index.html`) exactly:
//! HTTP 200, `text/html`, a body equal to the file, and references to both
//! `style.css` and `app.js`. [`app_js_serves_modern_frontend_script`] pins
//! `GET /app.js` serving `frontend/modern/app.js` as JavaScript, and
//! [`style_css_serves_modern_frontend_stylesheet`] pins `GET /style.css`
//! serving `frontend/modern/style.css` as CSS; serving static files adds no spec
//! functionality, so none of them has a matching property or `ImplProofs`
//! theorem.
//!
//! The login tests ([`login_over_http_issues_session_token`],
//! [`login_over_http_wrong_password_is_login_failed`]) are deliberately RED:
//! they pin `POST /api/login` (`Interface.agda:181-190`, the `Step.login` /
//! `Step.failed-login-2` outcomes, proved by
//! `ImplProofs.login-issued-session-maps-to-session-token` and
//! `ImplProofs.login-failed-maps-to-login-error`) against the not-yet-mounted
//! route, so they fail (404) until the implementation phase lands the route.
//!
//! Spec content: no new proofs are needed for the harness or the smoke tests —
//! they add no spec functionality, and the outcomes exercised are already
//! proved: `ImplProofs.post-tweet-created-maps-to-tweet-id` (valid session ⇒
//! `{"tweet_id": …}`), `ImplProofs.post-tweet-expired-maps-to-session-expired`
//! (no valid session ⇒ 401, writes nothing),
//! `ImplProofs.private-timeline-valid-session-result-is-pipeline` (a valid
//! session ⇒ the `get-personal-timeline` pipeline),
//! `ImplProofs.private-timeline-returned-maps-to-timeline` (⇒
//! `{"timeline": …}`),
//! `ImplProofs.private-timeline-expired-maps-to-session-expired` (⇒ 401), and
//! `ImplProofs.published-post-survives-restart` (a reentrant startup on the
//! same database preserves the stored `World`). The matching QuickCheck
//! properties are in `tests/properties.rs`.
//!
//! The malformed-body test ([`malformed_post_tweet_body_over_http`]) pins the
//! route's implementation-boundary 400 `{"error": "bad_request"}`: a body
//! that is not a well-formed `show tk ∷ txt ∷ []` pair has no spec outcome
//! (the API is "entirely unvalidated on purpose", `Interface.agda:33`), so
//! like the static-asset tests it needs no proof.

mod harness;

use std::path::Path;

use diesel::prelude::*;
use formal_twitter::db::establish;
use formal_twitter::schema::{follows, posts, sessions};
use formal_twitter::sessions::{SessionOutcome, resolve_session};
use formal_twitter::users::{Account, Visibility};
use harness::{Server, seed_session};

/// The spec's request content type (`Interface.agda:57`:
/// `Content-Type: text/plain; charset=utf-8`), shared by every `to-request`
/// body, `private-timeline` included (`Interface.agda:166`).
const POST_TWEET_CONTENT_TYPE: &str = "text/plain; charset=utf-8";

/// Counts the posts in the database at `db_path` directly via `establish` — the
/// persistence observable now that `GET /` serves the frontend HTML rather than
/// the post count. A read `COUNT` is safe while the server holds its connection
/// (SQLite WAL allows concurrent readers).
fn post_count(db_path: &Path) -> i64 {
	let mut conn = establish(db_path).expect("establish the database to count posts");
	posts::table
		.count()
		.get_result(&mut conn)
		.expect("count posts")
}

/// `GET /` serves the modern frontend's `index.html` — the file
/// `frontend/modern/index.html` — with HTTP 200 and a `text/html` content
/// type: the body is exactly the file's contents, and it references both
/// `style.css` and `app.js` (the page's stylesheet and script).
///
/// Serving a static file is not spec functionality (`spec/Interface.agda`
/// defines only POST actions with `text/plain` request bodies and JSON/empty
/// responses — no `GET /`, no HTML `Response` constructor), so there is no
/// matching QuickCheck property or `ImplProofs` theorem; like the harness smoke
/// tests, it needs no proof.
#[test]
fn index_serves_modern_frontend_html() {
	let server = Server::start();
	let resp = server.get("/");
	assert_eq!(resp.status_code(), 200, "the frontend route answers");
	assert!(
		resp.header("content-type")
			.map(|ct| ct.starts_with("text/html"))
			.unwrap_or(false),
		"the response is HTML"
	);
	assert_eq!(
		resp.body_str(),
		include_str!("../../frontend/modern/index.html"),
		"the body is exactly the modern frontend's index.html"
	);
	assert!(
		resp.body_str().contains("href=\"style.css\""),
		"the page references style.css"
	);
	assert!(
		resp.body_str().contains("src=\"app.js\""),
		"the page references app.js"
	);
}

/// `GET /app.js` serves the modern frontend's `app.js` — the file
/// `frontend/modern/app.js` — with a JavaScript content type and a body equal
/// to the file contents.
///
/// Serving a static file is not spec functionality (`spec/Interface.agda`
/// defines only POST actions with `text/plain` request bodies and JSON/empty
/// responses — no `GET /app.js`, no JavaScript `Response` constructor), so
/// there is no matching QuickCheck property or `ImplProofs` theorem; like the
/// harness smoke tests and the `GET /` route test, it needs no proof.
#[test]
fn app_js_serves_modern_frontend_script() {
	let server = Server::start();
	let resp = server.get("/app.js");
	assert_eq!(resp.status_code(), 200, "the app.js route answers");
	assert_eq!(
		resp.header("content-type"),
		Some("text/javascript"),
		"the response is JavaScript"
	);
	assert_eq!(
		resp.body_str(),
		include_str!("../../frontend/modern/app.js"),
		"the body is the modern frontend's app.js"
	);
}

/// `GET /style.css` serves the modern frontend's `style.css` — the file
/// `frontend/modern/style.css` — with a CSS content type and a body equal to
/// the file contents.
///
/// Serving a static file is not spec functionality (`spec/Interface.agda`
/// defines only POST actions with `text/plain` request bodies and JSON/empty
/// responses — no `GET /style.css`, no CSS `Response` constructor), so there is
/// no matching QuickCheck property or `ImplProofs` theorem; like the
/// harness smoke tests and the other static-asset route tests, it needs no
/// proof.
#[test]
fn style_css_serves_modern_frontend_stylesheet() {
	let server = Server::start();
	let resp = server.get("/style.css");
	assert_eq!(resp.status_code(), 200, "the style.css route answers");
	assert_eq!(
		resp.header("content-type"),
		Some("text/css; charset=utf-8"),
		"the response is CSS"
	);
	assert_eq!(
		resp.body_str(),
		include_str!("../../frontend/modern/style.css"),
		"the body is the modern frontend's style.css"
	);
}

/// `POST /api/post-tweet` over the network with a seeded active session:
/// 200 `{"tweet_id": "1"}` (`ImplProofs.post-tweet-created-maps-to-tweet-id`),
/// and the post is persisted before serving — the direct database count that
/// follows confirms it (`Interface.agda:337,249-257`; persist-before-serving).
#[test]
fn post_tweet_over_http() {
	let server = Server::start();
	seed_session(server.db_path(), "alice", 1, true);

	let resp = server.post("/api/post-tweet", POST_TWEET_CONTENT_TYPE, "1\nhello\n");
	assert_eq!(resp.status_code(), 200, "a valid session creates the post");
	assert_eq!(resp.header("content-type"), Some("application/json"));
	assert_eq!(
		resp.body_str(),
		"{\"tweet_id\": \"1\"}",
		"the created post's id is reported (fresh db ⇒ pid 1)"
	);

	assert_eq!(
		post_count(server.db_path()),
		1,
		"the post is persisted before serving"
	);
}

/// An expired (revoked) session over the network: 401
/// `{"error": "session_expired"}` and nothing written
/// (`ImplProofs.post-tweet-expired-maps-to-session-expired`;
/// `Step.failed-access`).
#[test]
fn expired_session_over_http() {
	let server = Server::start();
	seed_session(server.db_path(), "alice", 1, false);

	let resp = server.post("/api/post-tweet", POST_TWEET_CONTENT_TYPE, "1\nnope\n");
	assert_eq!(resp.status_code(), 401, "a revoked session has no access");
	assert_eq!(resp.header("content-type"), Some("application/json"));
	assert_eq!(
		resp.body_str(),
		"{\"error\": \"session_expired\"}",
		"the expired-session response"
	);

	assert_eq!(
		post_count(server.db_path()),
		0,
		"the expired path writes nothing"
	);
}

/// `POST /api/post-reply` over the network with a session token that was never
/// issued: HTTP 401 `{"error": "session_expired"}` and nothing written. The
/// request is the spec's `to-request (post-reply (token tk) txt (tweet-id twt))`
/// (`spec/Interface.agda:63-73`): `Content-Type: text/plain; charset=utf-8` and
/// the well-formed 3-line body `unlines-crlf $ show tk ∷ txt ∷ show twt ∷ []` —
/// the session-token line, the text line, and the parent tweet-id line — whose
/// command is `publish tk txt (just twt)` (`Interface.agda:342`). A token that
/// was never seeded has no `ValidSession` witness, so the step is
/// `Step.failed-access` (`spec/Twitter.agda:462-466`; `extract-sid (publish sid
/// _ _) ≡ just sid`, line 192, so the reply command extracts the sid and, with
/// no valid session, steps `before → before` with result `expired`).
/// `to-output expired = outdated-login-token` (`Interface.agda:332`) renders as
/// 401, `application/json`, `{"error": "session_expired"}`
/// (`to-response outdated-login-token`, `Interface.agda:240-248`).
///
/// Deliberately RED: the route is not mounted — `src/main.rs` mounts only the
/// frontend routes, `login`, `post_tweet`, and `private_timeline` — so the
/// request currently answers 404 from the router, an implementation-boundary
/// condition with no spec outcome, until the implementation phase lands the
/// route (the `posts::reply` model it will wire is already implemented).
///
/// No new proof obligation: the 401 `{"error": "session_expired"}` mapping for
/// an unusable session is already covered by
/// `ImplProofs.post-tweet-expired-maps-to-session-expired`
/// (`route-response expired ≡ route-session-expired`, `ImplProofs.agda:1438`),
/// which pins the shared `Step.failed-access` outcome this route reuses —
/// `failed-access` is the only `Step` constructor concluding `expired`, and it
/// is reached identically from `publish sid txt (just twt)` because
/// `extract-sid` ignores the parent. So this RED test adds nothing new to
/// `backend/ImplProofs.agda`. Modeled on [`expired_session_over_http`]; the
/// expired path writes nothing (`before → before`).
#[test]
fn post_reply_with_invalid_session_returns_401() {
	let server = Server::start();
	// No session is seeded: the token below was never issued, so the request
	// exercises the `Step.failed-access` (expired) path of `post-reply`.

	// The spec's request (`Interface.agda:63-73`): the well-formed 3-line body
	// `show tk ∷ txt ∷ show twt ∷ []` — unknown session token, text, parent
	// tweet id — with the spec's `Content-Type: text/plain; charset=utf-8`.
	let resp = server.post("/api/post-reply", POST_TWEET_CONTENT_TYPE, "9\nnope\n1\n");
	assert_eq!(resp.status_code(), 401, "an unissued session has no access");
	assert_eq!(resp.header("content-type"), Some("application/json"));
	assert_eq!(
		resp.body_str(),
		"{\"error\": \"session_expired\"}",
		"the expired-session response"
	);

	assert_eq!(
		post_count(server.db_path()),
		0,
		"the expired path writes nothing"
	);
}

/// A malformed request body over the network — no token line (`""`), a
/// non-numeric token (`"abc\nhello\n"`), an empty token line (`"\nhello\n"`),
/// or no text line at all (`"1"`) — is an implementation-boundary condition:
/// the API is "entirely unvalidated on purpose" (`Interface.agda:33`) and
/// `Interface.Response` has no malformed-input constructor (its `to-request`
/// always emits a well-formed `show tk ∷ txt ∷ []` body, `Interface.agda:58-62`).
/// The route answers 400 `{"error": "bad_request"}` and writes nothing — even
/// with a valid session seeded, so the parse gate runs before session
/// resolution (`src/api.rs`: `parse_post_tweet_body`, `post_tweet`; the
/// counterpart in-process unit test is `route_malformed_body_returns_400`).
/// Note an empty *text* after a valid token (`"1\n\n"`) is well-formed and
/// legal, so it is not in this list.
///
/// No new proof or property test: the malformed body has no spec outcome —
/// request parsing is deliberately not modeled (`ImplProofs.agda`'s
/// wire-layer note) — so there is nothing to prove about it, the same
/// rationale as the static-asset smoke tests above.
#[test]
fn malformed_post_tweet_body_over_http() {
	let server = Server::start();
	seed_session(server.db_path(), "alice", 1, true);

	for body in ["", "abc\nhello\n", "\nhello\n", "1"] {
		let resp = server.post("/api/post-tweet", POST_TWEET_CONTENT_TYPE, body);
		assert_eq!(
			resp.status_code(),
			400,
			"body {body:?} is not a well-formed post-tweet body"
		);
		assert_eq!(resp.header("content-type"), Some("application/json"));
		assert_eq!(
			resp.body_str(),
			"{\"error\": \"bad_request\"}",
			"the malformed-body response"
		);
	}

	assert_eq!(
		post_count(server.db_path()),
		0,
		"the malformed bodies write nothing"
	);
}

/// Restart persistence over the network: a post published on one server
/// instance is still served after the server is stopped and restarted against
/// the same database file — the reentrant startup preserves the stored `World`
/// (`ImplProofs.published-post-survives-restart`). This is the shape future
/// restart-persistence tests build on.
#[test]
fn data_survives_restart() {
	let mut server = Server::start();
	seed_session(server.db_path(), "alice", 1, true);
	let resp = server.post("/api/post-tweet", POST_TWEET_CONTENT_TYPE, "1\nhello\n");
	assert_eq!(
		resp.status_code(),
		200,
		"the first instance serves the post"
	);
	let db_path = server.db_path().to_path_buf();
	server.stop();

	// Reentrant startup on the same file: a new process, the same database.
	let server = Server::start_with_path(&db_path);
	assert_eq!(
		server.get("/").status_code(),
		200,
		"the restarted server is up and serves the frontend"
	);
	assert_eq!(
		post_count(&db_path),
		1,
		"the published post survived the restart"
	);
}

/// Seeds a `World.follows` self-row (`follows user user ≡ true`) for
/// `username` directly via the database — the same single-writer pattern as
/// [`seed_session`], called before the test's first HTTP request.
///
/// The personal timeline requires `follows-post-author` for every listed post
/// (`spec/Twitter.agda:364`), so a user's own posts appear only with such a
/// row; the harness's `seed_session` does not create one.
fn seed_self_follow(db_path: &Path, username: &str) {
	let mut conn = establish(db_path).expect("establish the database for seeding");
	diesel::insert_into(follows::table)
		.values((
			follows::follower.eq(username),
			follows::followee.eq(username),
		))
		.execute(&mut conn)
		.expect("seed the self-follow");
}

/// Seeds a `World.follows` row: `follows follower followee ≡ true`, directly
/// via the database — the same single-writer pattern as [`seed_self_follow`],
/// called before the test's first HTTP request.
///
/// A seeded follows row is spec-compliant: `Step.follow-user`
/// (`spec/Twitter.agda:653`) requires only a valid session for the follower,
/// and no existence check on the followee, so a row between two registered
/// accounts is a legal `World` state.
fn seed_follow(db_path: &Path, follower: &str, followee: &str) {
	let mut conn = establish(db_path).expect("establish the database for seeding");
	diesel::insert_into(follows::table)
		.values((
			follows::follower.eq(follower),
			follows::followee.eq(followee),
		))
		.execute(&mut conn)
		.expect("seed the follow");
}

/// `POST /api/private-timeline` over the network: a fresh world answers the
/// empty timeline `{"timeline": []}`; after publishing a tweet through
/// `POST /api/post-tweet`, the personal timeline lists the new post's id
/// (newest-first); an unused session token answers 401
/// `{"error": "session_expired"}`.
///
/// Spec content: `ImplProofs.private-timeline-valid-session-result-is-pipeline`
/// (the `get-personal-timeline` pipeline over the seeded world, with the
/// self-follow row making the user's own post readable),
/// `ImplProofs.private-timeline-returned-maps-to-timeline` (the
/// `{"timeline": …}` rendering, `show-tweets`'s bare ids), and
/// `ImplProofs.private-timeline-expired-maps-to-session-expired` (401). The
/// matching QuickCheck properties are in `tests/properties.rs`
/// (`personal_timeline_matches_spec_pipeline`,
/// `private_timeline_returned_maps_to_timeline_json`,
/// `private_timeline_expired_maps_to_session_expired`).
#[test]
fn private_timeline_over_http() {
	let server = Server::start();
	seed_session(server.db_path(), "alice", 1, true);
	seed_self_follow(server.db_path(), "alice");

	// A fresh world: the empty timeline (`show-tweets [] = ""`,
	// `Interface.agda:220`).
	let resp = server.post("/api/private-timeline", POST_TWEET_CONTENT_TYPE, "1\n10\n");
	assert_eq!(
		resp.status_code(),
		200,
		"a valid session returns the personal timeline"
	);
	assert_eq!(resp.header("content-type"), Some("application/json"));
	assert_eq!(
		resp.body_str(),
		"{\"timeline\": []}",
		"a fresh world has an empty timeline"
	);

	// Publish a tweet, then read it back through the personal timeline: the
	// new post's id heads the list (`Step.successful-post` prepends it to
	// `World.newest-first`, and the timeline reads that list newest-first).
	let resp = server.post("/api/post-tweet", POST_TWEET_CONTENT_TYPE, "1\nhello\n");
	assert_eq!(resp.status_code(), 200, "the tweet is published");
	let resp = server.post("/api/private-timeline", POST_TWEET_CONTENT_TYPE, "1\n10\n");
	assert_eq!(resp.status_code(), 200, "the timeline is served");
	assert_eq!(
		resp.body_str(),
		"{\"timeline\": [1]}",
		"the published post is in the personal timeline (fresh db ⇒ pid 1)"
	);

	// An unused session token (sid 9 was never issued): 401, and the world is
	// unchanged (`Step.failed-access` steps `before → before`).
	let resp = server.post("/api/private-timeline", POST_TWEET_CONTENT_TYPE, "9\n10\n");
	assert_eq!(resp.status_code(), 401, "an unused session has no access");
	assert_eq!(resp.header("content-type"), Some("application/json"));
	assert_eq!(
		resp.body_str(),
		"{\"error\": \"session_expired\"}",
		"the expired-session response"
	);
}

/// Multi-user timeline visibility over the network: account A follows account
/// B but **not** account C, all three publish a tweet over `POST /api/post-tweet`,
/// and A's `POST /api/private-timeline` lists only B's post id — C's post is
/// filtered out because A does not follow C, and A's own post is filtered out
/// too because no self-follow row exists (`register` creates no follows row;
/// `follows-post-author` requires the row even for one's own posts).
///
/// Three accounts are seeded (the scenario needs C to hold an account and
/// session as well, to publish), each via [`seed_session`] — `establish` +
/// `users::register` plus a `sessions` row — before the first HTTP request,
/// because SQLite is single-writer. The single `follows` row (alice → bob) is
/// inserted directly via [`seed_follow`], the same pattern as
/// [`seed_self_follow`].
///
/// Spec content: `follows-post-author` (`spec/Twitter.agda:364`) lists a post
/// only when the session user follows its author, and the
/// `get-personal-timeline` pipeline (`spec/Twitter.agda:555`) applies it over
/// `World.newest-first`. The outcomes are already proved by
/// `ImplProofs.private-timeline-valid-session-result-is-pipeline` (the pipeline
/// over the seeded world) and
/// `ImplProofs.private-timeline-returned-maps-to-timeline` (the
/// `{"timeline": …}` rendering of `show-tweets`'s bare ids), and the post-tweet
/// outcomes by `ImplProofs.post-tweet-created-maps-to-tweet-id` — so no new
/// proof or property is needed.
#[test]
fn multi_user_timeline_visibility_over_http() {
	let server = Server::start();
	// Seed the three accounts with active sessions (A = alice sid 1, B = bob
	// sid 2, C = carol sid 3) before the first HTTP request — SQLite is
	// single-writer, so seeding precedes every write.
	seed_session(server.db_path(), "alice", 1, true);
	seed_session(server.db_path(), "bob", 2, true);
	seed_session(server.db_path(), "carol", 3, true);
	// One follows row: alice follows bob, but not carol (and no self-follow,
	// so alice's own post is unreadable to her timeline too).
	seed_follow(server.db_path(), "alice", "bob");

	// Publish one tweet from each account over `POST /api/post-tweet`: a valid
	// session creates the post and reports its id
	// (`ImplProofs.post-tweet-created-maps-to-tweet-id`), and the fresh
	// database hands out the pids 1, 2, 3 in publish order
	// (`Step.successful-post` prepends each pid to `World.newest-first`).
	let posters = [("1", "from-a"), ("2", "from-b"), ("3", "from-c")];
	for (token, text) in posters {
		let resp = server.post(
			"/api/post-tweet",
			POST_TWEET_CONTENT_TYPE,
			&format!("{token}\n{text}\n"),
		);
		assert_eq!(resp.status_code(), 200, "a valid session creates the post");
		assert_eq!(resp.header("content-type"), Some("application/json"));
		assert_eq!(
			resp.body_str(),
			format!("{{\"tweet_id\": \"{token}\"}}"),
			"the created post's id is reported (fresh db ⇒ successive pids)"
		);
	}

	// A's personal timeline: `filterᵇ (follows-post-author before alice)` keeps
	// only the posts whose author alice follows — bob's post (pid 2) is listed,
	// carol's post (pid 3) is filtered out (no follows row), and alice's own
	// post (pid 1) is filtered out as well (no self-follow row). The exact
	// body pins the whole `get-personal-timeline` pipeline at once
	// (`ImplProofs.private-timeline-valid-session-result-is-pipeline`,
	// `ImplProofs.private-timeline-returned-maps-to-timeline`).
	let resp = server.post("/api/private-timeline", POST_TWEET_CONTENT_TYPE, "1\n10\n");
	assert_eq!(
		resp.status_code(),
		200,
		"a valid session returns the personal timeline"
	);
	assert_eq!(resp.header("content-type"), Some("application/json"));
	assert_eq!(
		resp.body_str(),
		"{\"timeline\": [2]}",
		"the followed author's post is listed; the unfollowed and own posts are filtered out"
	);
}

/// `POST /api/login` over the network with a known username and the correct
/// password: HTTP 200 with the JSON session-token body
/// `{"session_token": "<id>"}` — the `issued-session sid` outcome of
/// `Step.login` (`spec/Twitter.agda:488-503`: the account exists, its password
/// matches, and the issued sid is `unused` before the step), rendered by
/// `to-output (issued-session x) = session-token x` (`Interface.agda:336`) and
/// `to-response (session-token (token tk))` (`Interface.agda:268-277`).
/// Proved by `ImplProofs.login-issued-session-maps-to-session-token`, with
/// `ImplProofs.authenticate-issued-session-comes-from-login` pinning that the
/// outcome can only come from `Step.login`.
///
/// Deliberately RED: the route is not mounted — `src/main.rs` mounts only the
/// frontend routes, `post_tweet`, and `private_timeline` — so the request
/// currently answers 404 from the router, an implementation-boundary condition
/// with no spec outcome, until the implementation phase lands the route.
///
/// The issued sid is asserted by shape, not value: `Step.login` does not pin
/// *which* `unused` sid is issued (any unused sid qualifies), so the test pins
/// the `{"session_token": "<id>"}` body — `<id>` the decimal `LoginToken`
/// (`Interface.agda:23-26`) — and then resolves it through the database: the
/// token must be an `active` session for the known user (`Step.login`'s
/// conclusion `session-at after sid ≡ active username`, whose witness is
/// `ImplProofs.active-session-with-account-is-valid`), a fresh sid (the seeded
/// session already holds sid 1, and `Step.login` requires the issued sid to be
/// `unused`), persisted before serving — the same read-only database check as
/// [`post_tweet_over_http`]'s post count.
#[test]
fn login_over_http_issues_session_token() {
	let server = Server::start();
	// The known account: [`seed_session`] registers `alice` with the
	// harness's fixed password `"secret"` (`harness/mod.rs`). The seeded
	// session is irrelevant to `login` — only the account is the credential —
	// and it occupies sid 1, so the login must issue a fresh sid.
	seed_session(server.db_path(), "alice", 1, true);

	// The spec's request (`Interface.agda:181-190`): `POST /api/login` with
	// `Content-Type: text/plain; charset=utf-8` and the body
	// `unlines-crlf $ username ∷ passwd ∷ []` — the CRLF framing the spec's
	// `to-request` emits and `frontend/modern/app.js` sends.
	let resp = server.post("/api/login", POST_TWEET_CONTENT_TYPE, "alice\r\nsecret\r\n");
	assert_eq!(
		resp.status_code(),
		200,
		"a known username with the correct password logs in"
	);
	assert_eq!(resp.header("content-type"), Some("application/json"));

	// The issued token, `{"session_token": "<id>"}` (the exact rendering of
	// `to-response (session-token (token tk))`, `Interface.agda:269`): which
	// unused sid is issued is not spec-pinned, so the body is asserted by
	// shape — the decimal sid between the spec's exact prefix and suffix.
	let body = resp.body_str();
	let sid = body
		.strip_prefix("{\"session_token\": \"")
		.and_then(|rest| rest.strip_suffix("\"}"))
		.and_then(|token| token.parse::<i64>().ok())
		.unwrap_or_else(|| panic!("the body is the session-token JSON, got {body:?}"));
	assert_ne!(
		sid, 1,
		"the issued sid is fresh (the seeded session holds sid 1; `Step.login` requires an `unused` sid)"
	);

	// The issued token is a real, active session for the known user, persisted
	// before serving: resolving it directly through the database — the
	// read-only check pattern of [`post_count`] — yields alice's
	// `ValidSession` witness.
	let mut conn = establish(server.db_path()).expect("establish the database");
	assert_eq!(
		resolve_session(&mut conn, sid).expect("resolve the issued session"),
		SessionOutcome::Active {
			username: "alice".to_owned(),
			account: Account {
				username: "alice".to_owned(),
				password: "secret".to_owned(),
				default_visibility: Visibility::Everyone,
			},
		},
		"the issued token resolves to an active session for the known user"
	);
}

/// `POST /api/login` over the network with a known username and the **wrong**
/// password: HTTP 401 with the JSON body `{"error": "login_failed"}` — the
/// `login-failed` outcome of `Step.failed-login-2`
/// (`spec/Twitter.agda:510-514`: the account exists and
/// `Account.password user ≢ passwd`, so the step is `before → before`),
/// rendered by `to-output login-failed = login-error` (`Interface.agda:333`)
/// and `to-response login-error` (`Interface.agda:278-287`).
/// Proved by `ImplProofs.login-failed-maps-to-login-error`, with
/// `ImplProofs.authenticate-login-failed-comes-from-failed-login` pinning that
/// a `login-failed` outcome can only come from `Step.failed-login-1`/
/// `failed-login-2` — here the account exists, so the rule is
/// `failed-login-2`.
///
/// Deliberately RED: the route is not mounted — `src/main.rs` mounts only the
/// frontend routes, `post_tweet`, and `private_timeline` — so the request
/// currently answers 404 from the router, an implementation-boundary condition
/// with no spec outcome, until the implementation phase lands the route.
///
/// A failed login writes nothing (`Step.failed-login-2` steps `before →
/// before`): no session is issued, so the `sessions` table still holds exactly
/// the seeded row after the request — the same read-only database check as
/// [`post_tweet_over_http`]'s post count.
#[test]
fn login_over_http_wrong_password_is_login_failed() {
	let server = Server::start();
	// The known account: [`seed_session`] registers `alice` with the
	// harness's fixed password `"secret"` (`harness/mod.rs`); the request below
	// sends a different password, so `Account.password user ≢ passwd` holds.
	seed_session(server.db_path(), "alice", 1, true);

	// The spec's request (`Interface.agda:181-190`): the same CRLF framing as
	// the success path, but with a password that does not match the account.
	let resp = server.post("/api/login", POST_TWEET_CONTENT_TYPE, "alice\r\nwrong\r\n");
	assert_eq!(
		resp.status_code(),
		401,
		"a wrong password is a failed login"
	);
	assert_eq!(resp.header("content-type"), Some("application/json"));
	assert_eq!(
		resp.body_str(),
		"{\"error\": \"login_failed\"}",
		"the exact rendering of to-response login-error (Interface.agda:279)"
	);

	// `Step.failed-login-2` steps `before → before`: no session was issued, so
	// the sessions table still holds exactly the seeded row (sid 1).
	let mut conn = establish(server.db_path()).expect("establish the database");
	assert_eq!(
		sessions::table
			.count()
			.get_result::<i64>(&mut conn)
			.expect("count sessions"),
		1,
		"a failed login issues no session"
	);
}
