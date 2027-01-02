//! Network integration tests: spawn the real server binary over a TCP
//! socket and drive the thirteen `/api` endpoints with the CRLF wire
//! format of `spec/Interface.agda`, asserting status codes and JSON
//! bodies. Also covers reentrancy: restarting over an existing database.
//!
//! The HTTP client is hand-rolled on `std::net::TcpStream` because the
//! project has no HTTP client dependency (dev-dependencies are
//! quickcheck only).

use std::io::{Read, Write};
use std::net::{Shutdown, TcpListener, TcpStream};
use std::process::{Child, Command, Stdio};
use std::time::Duration;

const BIN: &str = env!("CARGO_BIN_EXE_formal-twitter");

// ----------------------------------------------------------------------
// test harness
// ----------------------------------------------------------------------

/// A server process running against a temporary SQLite database.
struct Server {
	child: Child,
	port: u16,
	db_path: String,
}

impl Server {
	fn start() -> Server {
		Self::start_with_port(free_port())
	}

	fn start_with_port(port: u16) -> Server {
		let db_path = format!("/tmp/formal-twitter-it-{}.sqlite", port);
		let db_wal = format!("{db_path}-wal");
		let db_shm = format!("{db_path}-shm");
		for p in [&db_path, &db_wal, &db_shm] {
			let _ = std::fs::remove_file(p);
		}
		let child = Command::new(BIN)
			.arg("--db")
			.arg(&db_path)
			.arg("--port")
			.arg(port.to_string())
			// No frontend directory exists here; the loader skips
			// missing files, so the API still serves.
			.arg("--frontend")
			.arg("/tmp/formal-twitter-it-no-frontend")
			.stdout(Stdio::null())
			.stderr(Stdio::null())
			.spawn()
			.expect("spawn server");
		let mut server = Server {
			child,
			port,
			db_path,
		};
		server.wait_ready();
		server
	}

	fn restart(&mut self) {
		self.stop();
		self.child = Command::new(BIN)
			.arg("--db")
			.arg(&self.db_path)
			.arg("--port")
			.arg(self.port.to_string())
			.arg("--frontend")
			.arg("/tmp/formal-twitter-it-no-frontend")
			.stdout(Stdio::null())
			.stderr(Stdio::null())
			.spawn()
			.expect("respawn server");
		self.wait_ready();
	}

	fn stop(&mut self) {
		let _ = self.child.kill();
		let _ = self.child.wait();
	}

	fn wait_ready(&mut self) {
		let deadline = std::time::Instant::now() + Duration::from_secs(20);
		loop {
			// A raw TCP connect only proves the listener exists; probe with
			// a real request so the server is actually serving.
			if let Ok((status, _)) = self.try_post("post-tweet", "")
				&& status != 0
			{
				return;
			}
			assert!(
				std::time::Instant::now() < deadline,
				"server did not become ready on port {}",
				self.port
			);
			std::thread::sleep(Duration::from_millis(50));
		}
	}

	/// One request attempt; IO errors (reset/refused during a restart, or
	/// sandbox slowness) are reported so callers can retry.
	fn try_post(&self, path: &str, body: &str) -> std::io::Result<(u16, String)> {
		let mut stream = TcpStream::connect(("127.0.0.1", self.port))?;
		stream.set_read_timeout(Some(Duration::from_secs(10)))?;
		let request = format!(
			"POST /api/{path} HTTP/1.1\r\nHost: 127.0.0.1\r\nContent-Type: text/plain\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{}",
			body.len(),
			body
		);
		stream.write_all(request.as_bytes())?;
		stream.flush()?;
		let mut raw = Vec::new();
		stream.read_to_end(&mut raw)?;
		let _ = stream.shutdown(Shutdown::Both);
		Ok(parse_response(&String::from_utf8_lossy(&raw)))
	}

	/// POST `body` to `/api/<path>`; returns (status code, body text).
	/// Retries transient IO errors: a restarted server can reset the first
	/// connections while it comes back up.
	fn post(&self, path: &str, body: &str) -> (u16, String) {
		for attempt in 0..10 {
			match self.try_post(path, body) {
				Ok((status, body)) if status != 0 => return (status, body),
				Ok(_) => {}
				Err(_) => {}
			}
			std::thread::sleep(Duration::from_millis(100 * (attempt + 1)));
		}
		panic!("request to /api/{path} never completed");
	}
}

impl Drop for Server {
	fn drop(&mut self) {
		self.stop();
		for suffix in ["", "-wal", "-shm"] {
			let _ = std::fs::remove_file(format!("{}{}", self.db_path, suffix));
		}
	}
}

/// Minimal HTTP/1.1 response parser: status code + body.
fn parse_response(raw: &str) -> (u16, String) {
	let (head, body) = raw.split_once("\r\n\r\n").unwrap_or((raw, ""));
	let mut status = 0u16;
	for line in head.lines() {
		let mut parts = line.splitn(2, ' ');
		let proto = parts.next().unwrap_or("");
		if proto == "HTTP/1.1" || proto == "HTTP/1.0" {
			status = parts
				.next()
				.and_then(|code| code.split(' ').next())
				.and_then(|s| s.parse().ok())
				.unwrap_or(0);
		}
	}
	if status == 0 {
		panic!("unparsed response:\n{raw}");
	}
	(status, body.to_string())
}

fn free_port() -> u16 {
	let listener = TcpListener::bind("127.0.0.1:0").unwrap();
	let port = listener.local_addr().unwrap().port();
	drop(listener);
	port
}

/// Build a CRLF-terminated request body (the spec's `unlines-crlf`).
fn crlf_body(lines: &[&str]) -> String {
	let mut s = lines.join("\r\n");
	s.push_str("\r\n");
	s
}

/// Parse a `{"timeline":[...]}` response body into its ids.
fn parse_timeline(body: &str) -> Vec<String> {
	let inner = body
		.trim()
		.strip_prefix("{\"timeline\":[")
		.and_then(|s| s.strip_suffix("]}"))
		.unwrap_or_else(|| panic!("bad timeline body: {body}"));
	if inner.is_empty() {
		return Vec::new();
	}
	inner
		.split(',')
		.map(|s| s.trim().trim_matches('"').to_string())
		.collect()
}

fn json_field(body: &str, key: &str) -> String {
	// serde is a regular dependency of the binary, not of tests; parse by
	// hand is fine here — the bodies are small and flat.
	let needle = format!("\"{key}\":\"");
	if let Some(start) = body.find(&needle) {
		let rest = &body[start + needle.len()..];
		let end = rest.find('"').unwrap_or(rest.len());
		return rest[..end].to_string();
	}
	panic!("field {key} missing from {body}");
}

fn json_number(body: &str, key: &str) -> u64 {
	let needle = format!("\"{key}\":");
	let start = body
		.find(&needle)
		.unwrap_or_else(|| panic!("field {key} missing from {body}"));
	let rest = &body[start + needle.len()..];
	let end = rest
		.find(|c: char| !c.is_ascii_digit())
		.unwrap_or(rest.len());
	rest[..end]
		.parse()
		.unwrap_or_else(|_| panic!("{key} not numeric: {body}"))
}

// ----------------------------------------------------------------------
// tests
// ----------------------------------------------------------------------

#[test]
fn signup_login_post_read_delete_flow() {
	let server = Server::start();

	// signup: 200 with empty body
	let (status, _) = server.post("signup", &crlf_body(&["alice", "hunter2"]));
	assert_eq!(status, 200, "signup alice");

	// duplicate signup fails with 400
	let (status, body) = server.post("signup", &crlf_body(&["alice", "hunter2"]));
	assert_eq!(status, 400);
	assert_eq!(body, "{\"error\":\"signup_failed\"}");

	// login: 200 with session token; wrong password is 401
	let (status, body) = server.post("login", &crlf_body(&["alice", "hunter2"]));
	assert_eq!(status, 200);
	let token = json_field(&body, "session_token");
	assert!(!token.is_empty());
	let (status, body) = server.post("login", &crlf_body(&["alice", "wrong"]));
	assert_eq!(status, 401);
	assert_eq!(body, "{\"error\":\"login_failed\"}");

	// login for a nonexistent user is also 401
	let (status, _) = server.post("login", &crlf_body(&["nobody", "x"]));
	assert_eq!(status, 401);

	// post a tweet: 200 with tweet_id
	let (status, body) = server.post("post-tweet", &crlf_body(&[&token, "hello world"]));
	assert_eq!(status, 200);
	let pid = json_field(&body, "tweet_id");
	assert!(!pid.is_empty());

	// anonymous read of the (public by default) tweet
	let (status, body) = server.post("get-tweet", &crlf_body(&[&pid]));
	assert_eq!(status, 200);
	assert_eq!(json_field(&body, "username"), "alice");
	assert_eq!(json_field(&body, "text"), "hello world");
	assert_eq!(json_number(&body, "likes"), 0);

	// authenticated read of a nonexistent tweet is denied
	let (status, body) = server.post("get-tweet", &crlf_body(&[&token, "999999999999"]));
	assert_eq!(status, 403);
	assert_eq!(body, "{\"error\":\"access_denied\"}");

	// delete by a non-author is denied; by the author it succeeds
	let (_, _) = server.post("signup", &crlf_body(&["bob", "pw"]));
	let (_, body) = server.post("login", &crlf_body(&["bob", "pw"]));
	let bob = json_field(&body, "session_token");
	let (status, body) = server.post("delete-tweet", &crlf_body(&[&bob, &pid]));
	assert_eq!(status, 403);
	assert_eq!(body, "{\"error\":\"access_denied\"}");
	let (status, _) = server.post("delete-tweet", &crlf_body(&[&token, &pid]));
	assert_eq!(status, 200);

	// the deleted tweet is no longer readable, even anonymously
	let (status, _) = server.post("get-tweet", &crlf_body(&[&pid]));
	assert_eq!(status, 403);

	// logout revokes the session; further use is expired
	let (status, _) = server.post("logout", &crlf_body(&[&token]));
	assert_eq!(status, 200);
	let (status, body) = server.post("post-tweet", &crlf_body(&[&token, "again"]));
	assert_eq!(status, 401);
	assert_eq!(body, "{\"error\":\"session_expired\"}");

	// a fresh login works after logout
	let (status, body) = server.post("login", &crlf_body(&["alice", "hunter2"]));
	assert_eq!(status, 200);
	let token2 = json_field(&body, "session_token");
	assert!(!token2.is_empty());
	let (status, _) = server.post("post-tweet", &crlf_body(&[&token2, "back"]));
	assert_eq!(status, 200);
}

#[test]
fn likes_follows_and_timelines() {
	let server = Server::start();

	let (_, _) = server.post("signup", &crlf_body(&["ann", "pw"]));
	let (_, body) = server.post("login", &crlf_body(&["ann", "pw"]));
	let ann = json_field(&body, "session_token");
	let (_, _) = server.post("signup", &crlf_body(&["ben", "pw"]));
	let (_, body) = server.post("login", &crlf_body(&["ben", "pw"]));
	let ben = json_field(&body, "session_token");

	// ann posts three tweets
	let mut ids = Vec::new();
	for text in ["one", "two", "three"] {
		let (status, body) = server.post("post-tweet", &crlf_body(&[&ann, text]));
		assert_eq!(status, 200);
		ids.push(json_field(&body, "tweet_id"));
	}

	// ben likes the first tweet; likes count is visible
	let (status, _) = server.post("like-tweet", &crlf_body(&[&ben, &ids[0]]));
	assert_eq!(status, 200);
	let (status, body) = server.post("get-tweet", &crlf_body(&[&ids[0]]));
	assert_eq!(status, 200);
	assert_eq!(json_number(&body, "likes"), 1);

	// liking again is idempotent (spec: successful like either way)
	let (status, _) = server.post("like-tweet", &crlf_body(&[&ben, &ids[0]]));
	assert_eq!(status, 200);
	let (_, body) = server.post("get-tweet", &crlf_body(&[&ids[0]]));
	assert_eq!(json_number(&body, "likes"), 1);

	// unlike removes the like
	let (status, _) = server.post("unlike-tweet", &crlf_body(&[&ben, &ids[0]]));
	assert_eq!(status, 200);
	let (_, body) = server.post("get-tweet", &crlf_body(&[&ids[0]]));
	assert_eq!(json_number(&body, "likes"), 0);

	// ann follows ben (following a nonexistent user also succeeds, and
	// following twice is idempotent)
	let (status, _) = server.post("follow-user", &crlf_body(&[&ann, "ben"]));
	assert_eq!(status, 200);
	let (status, _) = server.post("follow-user", &crlf_body(&[&ann, "ben"]));
	assert_eq!(status, 200);
	let (status, _) = server.post("follow-user", &crlf_body(&[&ann, "nobody"]));
	assert_eq!(status, 200);

	// the personal timeline holds posts of *followed* users, newest first
	let (_, body) = server.post("post-tweet", &crlf_body(&[&ben, "ben-one"]));
	let ben1 = json_field(&body, "tweet_id");
	let (_, body) = server.post("post-tweet", &crlf_body(&[&ben, "ben-two"]));
	let ben2 = json_field(&body, "tweet_id");
	let (status, body) = server.post("private-timeline", &crlf_body(&[&ann, "10"]));
	assert_eq!(status, 200);
	let timeline = parse_timeline(&body);
	assert_eq!(timeline, vec![ben2.clone(), ben1.clone()]); // newest first

	// unfollowing empties the personal timeline again
	let (status, _) = server.post("unfollow-user", &crlf_body(&[&ann, "ben"]));
	assert_eq!(status, 200);
	let (_, body) = server.post("private-timeline", &crlf_body(&[&ann, "10"]));
	assert_eq!(parse_timeline(&body).len(), 0);

	// global timeline (anonymous) contains every public tweet
	let (status, body) = server.post("global-timeline", &crlf_body(&["5"]));
	assert_eq!(status, 200);
	assert!(
		ids.iter().all(|id| body.contains(id)),
		"global timeline missing posts: {body}"
	);

	// unfollow is idempotent too
	let (status, _) = server.post("unfollow-user", &crlf_body(&[&ann, "nobody"]));
	assert_eq!(status, 200);
	let (status, _) = server.post("unfollow-user", &crlf_body(&[&ann, "nobody"]));
	assert_eq!(status, 200);

	// requesting a personal timeline with a revoked/absent token fails
	let (status, body) = server.post("private-timeline", &crlf_body(&["12345", "10"]));
	assert_eq!(status, 401);
	assert_eq!(body, "{\"error\":\"session_expired\"}");
}

#[test]
fn replies_and_read_permissions() {
	let server = Server::start();

	let (_, _) = server.post("signup", &crlf_body(&["cat", "pw"]));
	let (_, body) = server.post("login", &crlf_body(&["cat", "pw"]));
	let cat = json_field(&body, "session_token");
	let (_, _) = server.post("signup", &crlf_body(&["dog", "pw"]));
	let (_, body) = server.post("login", &crlf_body(&["dog", "pw"]));
	let dog = json_field(&body, "session_token");

	let (_, body) = server.post("post-tweet", &crlf_body(&[&cat, "root"]));
	let root = json_field(&body, "tweet_id");

	// dog replies to the root tweet
	let (status, body) = server.post("post-reply", &crlf_body(&[&dog, "reply!", &root]));
	assert_eq!(status, 200);
	let reply = json_field(&body, "tweet_id");

	// the root tweet now shows the reply
	let (_, body) = server.post("get-tweet", &crlf_body(&[&root]));
	assert!(body.contains(&reply), "replies missing: {body}");
	assert!(body.contains("\"replies\":[\""));

	// replying to a nonexistent tweet is denied
	let (status, body) = server.post("post-reply", &crlf_body(&[&dog, "x", "888888"]));
	assert_eq!(status, 403);
	assert_eq!(body, "{\"error\":\"access_denied\"}");

	// anonymous read shows the reply, with dog as author
	let (status, body) = server.post("get-tweet", &crlf_body(&[&reply]));
	assert_eq!(status, 200);
	assert_eq!(json_field(&body, "username"), "dog");
	assert_eq!(json_field(&body, "text"), "reply!");
}

#[test]
fn malformed_requests_are_rejected() {
	let server = Server::start();

	// not a number
	let (status, body) = server.post("post-tweet", &crlf_body(&["nope", "hi"]));
	assert_eq!(status, 400);
	assert_eq!(body, "{\"error\":\"bad_request\"}");

	// too few lines
	let (status, _) = server.post("post-tweet", &crlf_body(&["123"]));
	assert_eq!(status, 400);

	// empty body
	let (status, _) = server.post("post-tweet", "");
	assert_eq!(status, 400);

	// a non-numeric tweet id
	let (_, _) = server.post("signup", &crlf_body(&["mal", "pw"]));
	let (_, body) = server.post("login", &crlf_body(&["mal", "pw"]));
	let token = json_field(&body, "session_token");
	let (status, _) = server.post("like-tweet", &crlf_body(&[&token, "abc"]));
	assert_eq!(status, 400);
}

#[test]
fn restart_reuses_existing_database() {
	let mut server = Server::start();

	let (_, _) = server.post("signup", &crlf_body(&["zoe", "pw"]));
	let (_, body) = server.post("login", &crlf_body(&["zoe", "pw"]));
	let token = json_field(&body, "session_token");
	let (_, body) = server.post("post-tweet", &crlf_body(&[&token, "persisted"]));
	let pid = json_field(&body, "tweet_id");

	// kill the server and restart it over the same database
	server.restart();

	// the tweet is still readable and the old token expired only if the
	// cache was cold — sessions are persisted, so it must survive
	let (status, body) = server.post("get-tweet", &crlf_body(&[&pid]));
	assert_eq!(status, 200);
	assert_eq!(json_field(&body, "text"), "persisted");

	let (status, _) = server.post("post-tweet", &crlf_body(&[&token, "after restart"]));
	assert_eq!(status, 200, "session must survive restart");

	// signing up again fails: the account is still in the database
	let (status, _) = server.post("signup", &crlf_body(&["zoe", "pw"]));
	assert_eq!(status, 400);
}
