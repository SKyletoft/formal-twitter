//! QuickCheck and unit tests for the wire helpers and SQLite store.
//!
//! Every QuickCheck property names the matching theorem in
//! `backend/ImplProofs.agda`.  HTTP framing details that have no counterpart
//! in the Agda model (unknown endpoints, malformed bodies, JSON parser
//! round-trips) are marked as implementation-only wire validation.

use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{SystemTime, UNIX_EPOCH};

use diesel::Connection;
use diesel::connection::SimpleConnection;
use diesel::sqlite::SqliteConnection;
use formal_twitter::model::{Command, CommandResult};
use formal_twitter::store::Store;
use formal_twitter::wire::{
	ApiResponse, RenderedResponse, body_inner, escape_json, parse_nat, parse_request,
	render_response, show_tweets, to_output,
};
use quickcheck_macros::quickcheck;

static DB_COUNTER: AtomicU64 = AtomicU64::new(0);

struct TempDb {
	path: PathBuf,
}

impl TempDb {
	fn new(tag: &str) -> Self {
		let nanos = SystemTime::now()
			.duration_since(UNIX_EPOCH)
			.expect("time after epoch")
			.as_nanos();
		let serial = DB_COUNTER.fetch_add(1, Ordering::SeqCst);
		let mut path = std::env::temp_dir();
		path.push(format!(
			"formal-twitter-wire-store-{tag}-{}-{nanos}-{serial}.db",
			std::process::id()
		));
		Self { path }
	}

	fn path_str(&self) -> &str {
		self.path.to_str().expect("utf-8 temp db path")
	}
}

impl Drop for TempDb {
	fn drop(&mut self) {
		let _ = std::fs::remove_file(&self.path);
		for suffix in ["-wal", "-shm", "-journal"] {
			let mut extra = self.path.clone().into_os_string();
			extra.push(suffix);
			let _ = std::fs::remove_file(PathBuf::from(extra));
		}
	}
}

fn expect_ok<T, E: std::fmt::Debug>(result: Result<T, E>, context: &str) -> T {
	result.unwrap_or_else(|error| panic!("{context}: {error:?}"))
}

// ---------------------------------------------------------------------------
// to-output / render_response
// ---------------------------------------------------------------------------

#[quickcheck]
fn prop_to_output_success() -> bool {
	// Mirrors ImplProofs.to-output-success.
	to_output(&CommandResult::Success) == ApiResponse::Ok
}

#[quickcheck]
fn prop_to_output_denied() -> bool {
	// Mirrors ImplProofs.to-output-denied.
	to_output(&CommandResult::Denied) == ApiResponse::PermissionError
}

#[quickcheck]
fn prop_to_output_expired() -> bool {
	// Mirrors ImplProofs.to-output-expired.
	to_output(&CommandResult::Expired) == ApiResponse::OutdatedLoginToken
}

#[quickcheck]
fn prop_to_output_login_failed() -> bool {
	// Mirrors ImplProofs.to-output-login-failed.
	to_output(&CommandResult::LoginFailed) == ApiResponse::LoginError
}

#[quickcheck]
fn prop_to_output_signup_failed() -> bool {
	// Mirrors ImplProofs.to-output-signup-failed.
	to_output(&CommandResult::SignupFailed) == ApiResponse::SignupError
}

#[quickcheck]
fn prop_to_output_timeline(ids: Vec<u64>) -> bool {
	// Mirrors ImplProofs.to-output-returned-timeline.
	to_output(&CommandResult::ReturnedTimeline(ids.clone())) == ApiResponse::Timeline(ids)
}

#[quickcheck]
fn prop_to_output_issued_session(sid: u64) -> bool {
	// Mirrors ImplProofs.to-output-issued-session.
	to_output(&CommandResult::IssuedSession(sid)) == ApiResponse::SessionToken(sid)
}

#[quickcheck]
fn prop_to_output_created_post(pid: u64) -> bool {
	// Mirrors ImplProofs.to-output-created-post.
	to_output(&CommandResult::CreatedPost(pid)) == ApiResponse::TweetId(pid)
}

#[quickcheck]
fn prop_to_output_returned_post(
	author: String,
	text: String,
	likes: u64,
	replies: Vec<u64>,
) -> bool {
	// Mirrors ImplProofs.to-output-returned-post.
	to_output(&CommandResult::ReturnedPost {
		author: author.clone(),
		text: text.clone(),
		likes,
		replies: replies.clone(),
	}) == ApiResponse::Tweet {
		username: author,
		text,
		likes,
		replies,
	}
}

#[quickcheck]
fn prop_render_ok() -> bool {
	// Mirrors ImplProofs.render-ok.
	render_response(&ApiResponse::Ok)
		== RenderedResponse {
			status_code: 200,
			content_type: None,
			cache_no_store: false,
			body: String::new(),
		}
}

#[quickcheck]
fn prop_render_permission_error() -> bool {
	// Mirrors ImplProofs.render-permission-error.
	render_response(&ApiResponse::PermissionError)
		== RenderedResponse {
			status_code: 403,
			content_type: Some("application/json"),
			cache_no_store: false,
			body: "{\"error\": \"access_denied\"}".to_owned(),
		}
}

#[quickcheck]
fn prop_render_outdated_login_token() -> bool {
	// Mirrors ImplProofs.render-outdated-login-token.
	render_response(&ApiResponse::OutdatedLoginToken)
		== RenderedResponse {
			status_code: 401,
			content_type: Some("application/json"),
			cache_no_store: false,
			body: "{\"error\": \"session_expired\"}".to_owned(),
		}
}

#[quickcheck]
fn prop_render_login_error() -> bool {
	// Mirrors ImplProofs.render-login-error.
	render_response(&ApiResponse::LoginError)
		== RenderedResponse {
			status_code: 401,
			content_type: Some("application/json"),
			cache_no_store: false,
			body: "{\"error\": \"login_failed\"}".to_owned(),
		}
}

#[quickcheck]
fn prop_render_signup_error() -> bool {
	// Mirrors ImplProofs.render-signup-error.
	render_response(&ApiResponse::SignupError)
		== RenderedResponse {
			status_code: 400,
			content_type: Some("application/json"),
			cache_no_store: false,
			body: "{\"error\": \"signup_failed\"}".to_owned(),
		}
}

#[quickcheck]
fn prop_render_bad_request() -> bool {
	// Mirrors ImplProofs.render-shape (BadRequest is an implementation-only
	// wire error; see the ImplProofs note on HTTP-level validation).
	render_response(&ApiResponse::BadRequest)
		== RenderedResponse {
			status_code: 400,
			content_type: Some("application/json"),
			cache_no_store: false,
			body: "{\"error\": \"bad_request\"}".to_owned(),
		}
}

#[quickcheck]
fn prop_render_internal_error() -> bool {
	// Mirrors ImplProofs.render-shape (InternalError is an implementation-only
	// wire error; see the ImplProofs note on HTTP-level validation).
	render_response(&ApiResponse::InternalError)
		== RenderedResponse {
			status_code: 500,
			content_type: Some("application/json"),
			cache_no_store: false,
			body: "{\"error\": \"internal\"}".to_owned(),
		}
}

#[quickcheck]
fn prop_render_tweet_id(id: u64) -> bool {
	// Mirrors ImplProofs.render-tweet-id.
	render_response(&ApiResponse::TweetId(id))
		== RenderedResponse {
			status_code: 200,
			content_type: Some("application/json"),
			cache_no_store: false,
			body: format!("{{\"tweet_id\": \"{id}\"}}"),
		}
}

#[quickcheck]
fn prop_render_timeline(ids: Vec<u64>) -> bool {
	// Mirrors ImplProofs.render-timeline.
	render_response(&ApiResponse::Timeline(ids.clone()))
		== RenderedResponse {
			status_code: 200,
			content_type: Some("application/json"),
			cache_no_store: true,
			body: format!("{{\"timeline\": [{}]}}", show_tweets(&ids)),
		}
}

#[quickcheck]
fn prop_render_session_token(sid: u64) -> bool {
	// Mirrors ImplProofs.render-session-token.
	render_response(&ApiResponse::SessionToken(sid))
		== RenderedResponse {
			status_code: 200,
			content_type: Some("application/json"),
			cache_no_store: true,
			body: format!("{{\"session_token\": \"{sid}\"}}"),
		}
}

#[quickcheck]
fn prop_render_tweet(username: String, text: String, likes: u64, replies: Vec<u64>) -> bool {
	// Mirrors ImplProofs.render-tweet.
	render_response(&ApiResponse::Tweet {
		username: username.clone(),
		text: text.clone(),
		likes,
		replies: replies.clone(),
	}) == RenderedResponse {
		status_code: 200,
		content_type: Some("application/json"),
		cache_no_store: true,
		body: format!(
			"{{\"username\": \"{}\", \"text\": \"{}\", \"likes\": {}, \"replies\": [{}]}}",
			escape_json(&username),
			escape_json(&text),
			likes,
			show_tweets(&replies)
		),
	}
}

// ---------------------------------------------------------------------------
// from-input / parse_request
// ---------------------------------------------------------------------------

#[quickcheck]
fn prop_parse_login(username: String, password: String) -> bool {
	// Mirrors ImplProofs.from-input-login.
	if username.contains('\r') || username.contains('\n') {
		return true;
	}
	let body = format!("{username}\r\n{password}\r\n");
	parse_request("login", &body) == Ok(Command::Authenticate { username, password })
}

#[quickcheck]
fn prop_parse_signup(username: String, password: String) -> bool {
	// Mirrors ImplProofs.from-input-signup.
	if username.contains('\r') || username.contains('\n') {
		return true;
	}
	let body = format!("{username}\r\n{password}\r\n");
	parse_request("signup", &body) == Ok(Command::Register { username, password })
}

#[quickcheck]
fn prop_parse_logout(sid: u64) -> bool {
	// Mirrors ImplProofs.from-input-logout.
	let body = format!("{sid}\r\n");
	parse_request("logout", &body) == Ok(Command::RevokeToken { sid })
}

#[quickcheck]
fn prop_parse_post_tweet(sid: u64, text: String) -> bool {
	// Mirrors ImplProofs.from-input-post-tweet.
	let body = format!("{sid}\r\n{text}\r\n");
	parse_request("post-tweet", &body)
		== Ok(Command::Publish {
			sid,
			text,
			parent: None,
		})
}

#[quickcheck]
fn prop_parse_post_reply(sid: u64, text: String, pid: u64) -> bool {
	// Mirrors ImplProofs.from-input-post-reply.
	let body = format!("{sid}\r\n{text}\r\n{pid}\r\n");
	parse_request("post-reply", &body)
		== Ok(Command::Publish {
			sid,
			text,
			parent: Some(pid),
		})
}

#[quickcheck]
fn prop_parse_delete_tweet(sid: u64, pid: u64) -> bool {
	// Mirrors ImplProofs.from-input-delete-tweet.
	let body = format!("{sid}\r\n{pid}\r\n");
	parse_request("delete-tweet", &body) == Ok(Command::Delete { sid, pid })
}

#[quickcheck]
fn prop_parse_like_tweet(sid: u64, pid: u64) -> bool {
	// Mirrors ImplProofs.from-input-like.
	let body = format!("{sid}\r\n{pid}\r\n");
	parse_request("like-tweet", &body) == Ok(Command::Like { sid, pid })
}

#[quickcheck]
fn prop_parse_unlike_tweet(sid: u64, pid: u64) -> bool {
	// Mirrors ImplProofs.from-input-unlike.
	let body = format!("{sid}\r\n{pid}\r\n");
	parse_request("unlike-tweet", &body) == Ok(Command::Unlike { sid, pid })
}

#[quickcheck]
fn prop_parse_follow_user(sid: u64, username: String) -> bool {
	// Mirrors ImplProofs.from-input-follow-user.
	let body = format!("{sid}\r\n{username}\r\n");
	parse_request("follow-user", &body)
		== Ok(Command::Follow {
			sid,
			followee: username,
		})
}

#[quickcheck]
fn prop_parse_unfollow_user(sid: u64, username: String) -> bool {
	// Mirrors ImplProofs.from-input-unfollow-user.
	let body = format!("{sid}\r\n{username}\r\n");
	parse_request("unfollow-user", &body)
		== Ok(Command::Unfollow {
			sid,
			followee: username,
		})
}

#[quickcheck]
fn prop_parse_private_timeline(sid: u64, len: u64) -> bool {
	// Mirrors ImplProofs.from-input-private-timeline.
	let body = format!("{sid}\r\n{len}\r\n");
	parse_request("private-timeline", &body) == Ok(Command::ReadPersonalTimeline { sid, len })
}

#[quickcheck]
fn prop_parse_global_timeline_anonymous(len: u64) -> bool {
	// Mirrors ImplProofs.from-input-global-timeline-nothing.
	let body = format!("{len}\r\n");
	parse_request("global-timeline", &body) == Ok(Command::ReadGlobalTimeline { sid: None, len })
}

#[quickcheck]
fn prop_parse_global_timeline_authenticated(sid: u64, len: u64) -> bool {
	// Mirrors ImplProofs.from-input-global-timeline-just.
	let body = format!("{sid}\r\n{len}\r\n");
	parse_request("global-timeline", &body)
		== Ok(Command::ReadGlobalTimeline {
			sid: Some(sid),
			len,
		})
}

#[quickcheck]
fn prop_parse_get_tweet_anonymous(pid: u64) -> bool {
	// Mirrors ImplProofs.from-input-get-tweet-nothing.
	let body = format!("{pid}\r\n");
	parse_request("get-tweet", &body) == Ok(Command::ReadPost { sid: None, pid })
}

#[quickcheck]
fn prop_parse_get_tweet_authenticated(sid: u64, pid: u64) -> bool {
	// Mirrors ImplProofs.from-input-get-tweet-just.
	let body = format!("{sid}\r\n{pid}\r\n");
	parse_request("get-tweet", &body)
		== Ok(Command::ReadPost {
			sid: Some(sid),
			pid,
		})
}

#[quickcheck]
fn prop_parse_unknown_endpoint_rejected() -> bool {
	// Mirrors ImplProofs.from-input-login through
	// ImplProofs.from-input-logout (valid endpoints); unknown-endpoint
	// rejection is implementation-only wire validation.
	parse_request("no-such-endpoint", "x\r\n").is_err()
}

#[quickcheck]
fn prop_parse_malformed_bodies_rejected() -> bool {
	// Mirrors ImplProofs.from-input-login through
	// ImplProofs.from-input-logout (valid mappings); malformed-body rejection
	// is implementation-only wire validation.
	let cases: [(&str, &str); 9] = [
		("login", "only-one-field"),
		("logout", "not-a-number"),
		("post-tweet", "sid\r\nx"),
		("post-reply", "1\r\nbody"),
		("get-tweet", "1\r\n2\r\n3"),
		("global-timeline", "1\r\n2\r\n3"),
		("delete-tweet", "1"),
		("follow-user", "1"),
		("private-timeline", "1\r\nx"),
	];
	cases
		.iter()
		.all(|(endpoint, body)| parse_request(endpoint, body).is_err())
}

// ---------------------------------------------------------------------------
// escape_json / parse_nat / body_inner
// ---------------------------------------------------------------------------

#[quickcheck]
fn prop_escape_json_specials() -> bool {
	// Mirrors ImplProofs.escape-json-specials.
	escape_json("\"\\\u{08}\u{0C}\n\r\t") == "\\\"\\\\\\b\\f\\n\\r\\t"
}

#[quickcheck]
fn prop_escape_json_control_char(code: u8) -> bool {
	// Mirrors ImplProofs.escape-json-specials, escape-json-nul and
	// escape-json-unit-separator.
	let code = code % 0x20;
	let ch = char::from_u32(u32::from(code)).expect("control code is a char");
	let actual = escape_json(&ch.to_string());
	let expected = match code {
		0x08 => "\\b".to_owned(),
		0x0c => "\\f".to_owned(),
		0x0a => "\\n".to_owned(),
		0x0d => "\\r".to_owned(),
		0x09 => "\\t".to_owned(),
		_ => format!("\\u{code:04x}"),
	};
	actual == expected
}

#[quickcheck]
fn prop_escape_json_plain_unicode() -> bool {
	// Mirrors ImplProofs.escape-json-plain.
	escape_json("plain \u{2713} \u{1F600}") == "plain \u{2713} \u{1F600}"
}

#[quickcheck]
fn prop_escape_json_roundtrip(input: String) -> bool {
	// Mirrors ImplProofs.escape-string and escape-json-specials; JSON parser
	// round-trip validation uses serde_json (implementation-only check).
	let escaped = escape_json(&input);
	if escaped.chars().any(|ch| (ch as u32) < 0x20) {
		return false;
	}
	serde_json::from_str::<String>(&format!("\"{escaped}\"")).ok() == Some(input)
}

#[quickcheck]
fn prop_parse_nat_values() -> bool {
	// Mirrors ImplProofs.parse-nat-empty, parse-nat-non-digit and
	// parse-nat-value.
	parse_nat("").is_err()
		&& parse_nat("12a").is_err()
		&& parse_nat("-1").is_err()
		&& parse_nat("0") == Ok(0)
		&& parse_nat("42") == Ok(42)
		&& parse_nat("18446744073709551615") == Ok(u64::MAX)
		&& parse_nat("18446744073709551616").is_err()
}

#[quickcheck]
fn prop_body_inner() -> bool {
	// Mirrors ImplProofs.body-inner-plain and body-inner-strips-crlf.
	body_inner("line") == "line"
		&& body_inner("line\r\n") == "line"
		&& body_inner("line\r\n\r\n") == "line\r\n"
		&& body_inner("").is_empty()
}

// ---------------------------------------------------------------------------
// Store persistence and validation
// ---------------------------------------------------------------------------

#[test]
fn store_roundtrip_replies_likes_follows() {
	let db = TempDb::new("roundtrip");
	let path = db.path_str();
	let mut store = expect_ok(Store::open(path), "open store");

	expect_ok(
		store.apply(Command::Register {
			username: "alice".to_owned(),
			password: "pw".to_owned(),
		}),
		"register alice",
	);
	expect_ok(
		store.apply(Command::Register {
			username: "bob".to_owned(),
			password: "pw".to_owned(),
		}),
		"register bob",
	);
	let alice = match expect_ok(
		store.apply(Command::Authenticate {
			username: "alice".to_owned(),
			password: "pw".to_owned(),
		}),
		"login alice",
	) {
		CommandResult::IssuedSession(sid) => sid,
		other => panic!("unexpected login result: {other:?}"),
	};
	let bob = match expect_ok(
		store.apply(Command::Authenticate {
			username: "bob".to_owned(),
			password: "pw".to_owned(),
		}),
		"login bob",
	) {
		CommandResult::IssuedSession(sid) => sid,
		other => panic!("unexpected login result: {other:?}"),
	};

	let parent = match expect_ok(
		store.apply(Command::Publish {
			sid: alice,
			text: "parent".to_owned(),
			parent: None,
		}),
		"publish parent",
	) {
		CommandResult::CreatedPost(pid) => pid,
		other => panic!("unexpected publish result: {other:?}"),
	};
	let reply1 = match expect_ok(
		store.apply(Command::Publish {
			sid: bob,
			text: "reply one".to_owned(),
			parent: Some(parent),
		}),
		"publish reply one",
	) {
		CommandResult::CreatedPost(pid) => pid,
		other => panic!("unexpected reply result: {other:?}"),
	};
	let reply2 = match expect_ok(
		store.apply(Command::Publish {
			sid: alice,
			text: "reply two".to_owned(),
			parent: Some(parent),
		}),
		"publish reply two",
	) {
		CommandResult::CreatedPost(pid) => pid,
		other => panic!("unexpected reply result: {other:?}"),
	};

	expect_ok(
		store.apply(Command::Like {
			sid: alice,
			pid: parent,
		}),
		"alice likes parent",
	);
	expect_ok(
		store.apply(Command::Like {
			sid: bob,
			pid: parent,
		}),
		"bob likes parent",
	);
	expect_ok(
		store.apply(Command::Follow {
			sid: alice,
			followee: "bob".to_owned(),
		}),
		"alice follows bob",
	);
	expect_ok(
		store.apply(Command::Follow {
			sid: bob,
			followee: "alice".to_owned(),
		}),
		"bob follows alice",
	);
	expect_ok(
		store.apply(Command::Follow {
			sid: alice,
			followee: "carol".to_owned(),
		}),
		"alice follows nonexistent carol",
	);

	let in_memory = store.world().clone();
	drop(store);

	let reopened = expect_ok(Store::open(path), "reopen store");
	let world = reopened.world();
	assert_eq!(world, &in_memory);
	assert_eq!(world.newest_first, vec![reply2, reply1, parent]);
	assert_eq!(
		world.post_at(parent).map(|post| post.replies.clone()),
		Some(vec![reply2, reply1])
	);
	// Mirrors ImplProofs.store-replies-order.
	let parent_likes = world
		.post_at(parent)
		.map(|post| post.likes.clone())
		.expect("parent exists after reload");
	assert_eq!(parent_likes.len(), 2);
	assert!(parent_likes.contains(&"alice".to_owned()));
	assert!(parent_likes.contains(&"bob".to_owned()));
	assert_eq!(world.follows.len(), 3);
	assert!(world.follows("alice", "bob"));
	assert!(world.follows("bob", "alice"));
	assert!(world.follows("alice", "carol"));
	assert_eq!(world.accounts, in_memory.accounts);
	assert_eq!(world.sessions, in_memory.sessions);
}

#[test]
fn store_rejects_invalid_rows() {
	// Mirrors ImplProofs.invalid-visibility-rejected,
	// invalid-post-status-rejected and invalid-session-status-rejected;
	// negative-id rejection is implementation-only validation.
	let db = TempDb::new("invalid-visibility");
	drop(expect_ok(Store::open(db.path_str()), "create schema"));
	let mut conn = SqliteConnection::establish(db.path_str()).expect("open sqlite for invalid row");
	conn.batch_execute(
		"PRAGMA ignore_check_constraints = ON;\
		 INSERT INTO posts (id, author, text, visibility, status, parent_id) \
		 VALUES (1, 'alice', 'bad', 'bogus', 'live', NULL);",
	)
	.expect("insert invalid visibility row");
	let error = Store::open(db.path_str())
		.err()
		.expect("invalid row rejected");
	assert!(error.contains("unknown visibility"), "{error}");

	let db = TempDb::new("invalid-status");
	drop(expect_ok(Store::open(db.path_str()), "create schema"));
	let mut conn = SqliteConnection::establish(db.path_str()).expect("open sqlite for invalid row");
	conn.batch_execute(
		"PRAGMA ignore_check_constraints = ON;\
		 INSERT INTO posts (id, author, text, visibility, status, parent_id) \
		 VALUES (1, 'alice', 'bad', 'everyone', 'bogus', NULL);",
	)
	.expect("insert invalid status row");
	let error = Store::open(db.path_str())
		.err()
		.expect("invalid row rejected");
	assert!(error.contains("unknown post status"), "{error}");

	let db = TempDb::new("invalid-session");
	drop(expect_ok(Store::open(db.path_str()), "create schema"));
	let mut conn = SqliteConnection::establish(db.path_str()).expect("open sqlite for invalid row");
	conn.batch_execute(
		"PRAGMA ignore_check_constraints = ON;\
		 INSERT INTO sessions (id, username, status) VALUES (1, 'alice', 'bogus');",
	)
	.expect("insert invalid session row");
	let error = Store::open(db.path_str())
		.err()
		.expect("invalid row rejected");
	assert!(error.contains("unknown session status"), "{error}");

	let db = TempDb::new("negative-post-id");
	drop(expect_ok(Store::open(db.path_str()), "create schema"));
	let mut conn = SqliteConnection::establish(db.path_str()).expect("open sqlite for invalid row");
	conn.batch_execute(
		"INSERT INTO posts (id, author, text, visibility, status, parent_id) \
		 VALUES (-1, 'alice', 'bad', 'everyone', 'live', NULL);",
	)
	.expect("insert negative id row");
	let error = Store::open(db.path_str())
		.err()
		.expect("invalid row rejected");
	assert!(error.contains("negative id"), "{error}");

	let db = TempDb::new("negative-session-id");
	drop(expect_ok(Store::open(db.path_str()), "create schema"));
	let mut conn = SqliteConnection::establish(db.path_str()).expect("open sqlite for invalid row");
	conn.batch_execute(
		"INSERT INTO sessions (id, username, status) VALUES (-1, 'alice', 'active');",
	)
	.expect("insert negative session id row");
	let error = Store::open(db.path_str())
		.err()
		.expect("invalid row rejected");
	assert!(error.contains("negative id"), "{error}");
}

#[test]
fn store_failed_save_rolls_back() {
	// Mirrors ImplProofs.save-failure-keeps-state.
	let db = TempDb::new("rollback");
	let path = db.path_str();
	let mut store = expect_ok(Store::open(path), "open store");
	expect_ok(
		store.apply(Command::Register {
			username: "alice".to_owned(),
			password: "pw".to_owned(),
		}),
		"register alice",
	);
	let sid = match expect_ok(
		store.apply(Command::Authenticate {
			username: "alice".to_owned(),
			password: "pw".to_owned(),
		}),
		"login alice",
	) {
		CommandResult::IssuedSession(sid) => sid,
		other => panic!("unexpected login result: {other:?}"),
	};
	let good_pid = match expect_ok(
		store.apply(Command::Publish {
			sid,
			text: "good".to_owned(),
			parent: None,
		}),
		"publish good",
	) {
		CommandResult::CreatedPost(pid) => pid,
		other => panic!("unexpected publish result: {other:?}"),
	};
	let snapshot = store.world().clone();

	let mut conn = SqliteConnection::establish(path).expect("open sqlite for failure trigger");
	conn.batch_execute(
		"CREATE TRIGGER fail_boom BEFORE INSERT ON posts \
		 WHEN NEW.text = 'boom' \
		 BEGIN SELECT RAISE(ABORT, 'boom'); END;",
	)
	.expect("create failure trigger");
	drop(conn);

	let error = store
		.apply(Command::Publish {
			sid,
			text: "boom".to_owned(),
			parent: None,
		})
		.expect_err("save failure is reported");
	assert!(error.contains("could not save database"), "{error}");
	assert_eq!(store.world(), &snapshot);
	assert_eq!(store.world().posts.len(), 1);
	assert!(store.world().post_at(good_pid).is_some());

	drop(store);
	let reopened = expect_ok(Store::open(path), "reopen after failed save");
	assert_eq!(reopened.world(), &snapshot);
}
