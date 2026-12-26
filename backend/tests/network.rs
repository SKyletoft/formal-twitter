//! Network integration tests: the backend binary runs as a subprocess
//! against a temporary SQLite database (see `tests/harness`), and requests
//! go over real TCP. The harness is reusable — future integration test files
//! reuse it the same way (`mod harness;`).
//!
//! The smoke tests ([`health_check_serves_fresh_db`], [`post_tweet_over_http`],
//! [`expired_session_over_http`], [`data_survives_restart`]) validate the
//! harness end-to-end against behavior already implemented, so they pass now.
//!
//! Spec content: no new proofs are needed for the harness or the smoke tests —
//! they add no spec functionality, and the outcomes exercised are already
//! proved: `ImplProofs.post-tweet-created-maps-to-tweet-id` (valid session ⇒
//! `{"tweet_id": …}`), `ImplProofs.post-tweet-expired-maps-to-session-expired`
//! (no valid session ⇒ 401, writes nothing), and
//! `ImplProofs.published-post-survives-restart` (a reentrant startup on the
//! same database preserves the stored `World`). The matching QuickCheck
//! properties are in `tests/properties.rs`.

mod harness;

use harness::{Server, seed_session};

/// The spec's request content type (`Interface.agda:57`:
/// `Content-Type: text/plain; charset=utf-8`).
const POST_TWEET_CONTENT_TYPE: &str = "text/plain; charset=utf-8";

/// The health check (`GET /`) answers a freshly started server with the
/// stored post count: a fresh database has none.
#[test]
fn health_check_serves_fresh_db() {
	let server = Server::start();
	let resp = server.get("/");
	assert_eq!(resp.status_code(), 200, "the health check answers");
	assert_eq!(resp.body_str(), "0", "a fresh database has no posts");
}

/// `POST /api/post-tweet` over the network with a seeded active session:
/// 200 `{"tweet_id": "1"}` (`ImplProofs.post-tweet-created-maps-to-tweet-id`),
/// and the post is persisted before serving — the health check that follows
/// counts it (`Interface.agda:337,249-257`; persist-before-serving).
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

	let resp = server.get("/");
	assert_eq!(resp.body_str(), "1", "the post is persisted before serving");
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

	let resp = server.get("/");
	assert_eq!(resp.body_str(), "0", "the expired path writes nothing");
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
	let resp = server.get("/");
	assert_eq!(
		resp.body_str(),
		"1",
		"the published post survived the restart"
	);
}
