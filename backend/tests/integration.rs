//! Network integration tests: spawn the real server binary over a TCP
//! socket and drive the thirteen `/api` endpoints with the CRLF wire
//! format of `spec/Interface.agda`, asserting status codes, JSON bodies
//! and cache-control headers. Also covers the whitelisted frontend
//! (on-disk first, embedded copy as the fallback), session expiry under a
//! short TTL, and reentrancy: restarting over an existing database.
//!
//! The HTTP client is hand-rolled on `std::net::TcpStream` because the
//! project has no HTTP client dependency (dev-dependencies are
//! quickcheck only).

use std::io::{Read, Write};
use std::net::{Shutdown, TcpListener, TcpStream};
use std::path::PathBuf;
use std::process::{Child, Command, Stdio};
use std::time::Duration;

use diesel::Connection;
use diesel::RunQueryDsl;
use diesel::sql_query;
use diesel::sqlite::SqliteConnection;

#[derive(diesel::QueryableByName)]
struct CountRow {
	#[diesel(sql_type = diesel::sql_types::BigInt)]
	n: i64,
}

/// A filesystem path that removes itself when dropped: directories are
/// removed recursively, files are unlinked. Binding one near the top of a
/// test makes the cleanup happen even when the test panics, so the suite
/// never leaves artifacts in the temp directory.
struct TempPath {
	path: PathBuf,
	dir: bool,
}

impl TempPath {
	fn new_dir(path: impl Into<PathBuf>) -> TempPath {
		let path = path.into();
		let _ = std::fs::remove_dir_all(&path);
		TempPath { path, dir: true }
	}

	fn new_file(path: impl Into<PathBuf>) -> TempPath {
		let path = path.into();
		let _ = std::fs::remove_file(&path);
		TempPath { path, dir: false }
	}
}

impl Drop for TempPath {
	fn drop(&mut self) {
		if self.dir {
			let _ = std::fs::remove_dir_all(&self.path);
		} else {
			let _ = std::fs::remove_file(&self.path);
		}
	}
}

const BIN: &str = env!("CARGO_BIN_EXE_formal-twitter");

// ----------------------------------------------------------------------
// test harness
// ----------------------------------------------------------------------

/// A server process running against a temporary SQLite database.
struct Server {
	child: Child,
	port: u16,
	db_path: String,
	frontend: String,
}

impl Server {
	fn start() -> Server {
		Self::start_with(free_port(), "/tmp/formal-twitter-it-no-frontend", None)
	}

	/// `session_ttl` passes `--session-ttl` so a test can observe session
	/// expiry without waiting for the default half-hour.
	fn start_with(port: u16, frontend: &str, session_ttl: Option<u64>) -> Server {
		// free_port() has an inherent TOCTOU race — the port can be taken
		// between dropping the probe listener and the child binding it — so
		// retry on a fresh port if the server dies before serving.
		for attempt in 0..3 {
			let port = if attempt == 0 { port } else { free_port() };
			let db_path = format!("/tmp/formal-twitter-it-{}.sqlite", port);
			let db_wal = format!("{db_path}-wal");
			let db_shm = format!("{db_path}-shm");
			for p in [&db_path, &db_wal, &db_shm] {
				let _ = std::fs::remove_file(p);
			}
			let mut cmd = Command::new(BIN);
			cmd.arg("--db")
				.arg(&db_path)
				.arg("--port")
				.arg(port.to_string())
				// No frontend directory exists by default; the loader falls
				// back to the embedded frontend, so the API and the whole frontend
				// still serve.
				.arg("--frontend")
				.arg(frontend)
				.stdout(Stdio::null())
				.stderr(Stdio::null());
			if let Some(ttl) = session_ttl {
				cmd.arg("--session-ttl").arg(ttl.to_string());
			}
			let child = cmd.spawn().expect("spawn server");
			let mut server = Server {
				child,
				port,
				db_path,
				frontend: frontend.to_string(),
			};
			if server.wait_ready().is_ok() {
				return server;
			}
			server.stop();
		}
		panic!("server never became ready on any of the attempted ports");
	}

	/// Start the server with fully custom arguments and working directory.
	/// The standard constructors always pass `--frontend`, so this exists to
	/// pin the frontend directory resolution rules: an explicit flag is
	/// resolved relative to the cwd, and without the flag the directory
	/// next to the executable (`$out/frontend` under `nix run`) is used.
	/// `extra_args` carries anything beyond `--db`/`--port` (e.g. the
	/// `--frontend` flag or nothing at all).
	fn start_custom(port: u16, extra_args: &[String], cwd: Option<&str>) -> Server {
		// Same TOCTOU retry as start_with: a taken port kills the child
		// before it can serve.
		for attempt in 0..3 {
			let port = if attempt == 0 { port } else { free_port() };
			let db_path = format!("/tmp/formal-twitter-it-{}.sqlite", port);
			let db_wal = format!("{db_path}-wal");
			let db_shm = format!("{db_path}-shm");
			for p in [&db_path, &db_wal, &db_shm] {
				let _ = std::fs::remove_file(p);
			}
			let mut cmd = Command::new(BIN);
			cmd.args(extra_args)
				.arg("--db")
				.arg(&db_path)
				.arg("--port")
				.arg(port.to_string())
				.stdout(Stdio::null())
				.stderr(Stdio::null());
			if let Some(cwd) = cwd {
				cmd.current_dir(cwd);
			}
			let child = cmd.spawn().expect("spawn server");
			let mut server = Server {
				child,
				port,
				db_path,
				frontend: String::new(),
			};
			if server.wait_ready().is_ok() {
				return server;
			}
			server.stop();
		}
		panic!("server never became ready on any of the attempted ports");
	}

	fn restart(&mut self) {
		self.stop();
		self.child = Command::new(BIN)
			.arg("--db")
			.arg(&self.db_path)
			.arg("--port")
			.arg(self.port.to_string())
			.arg("--frontend")
			.arg(&self.frontend)
			.stdout(Stdio::null())
			.stderr(Stdio::null())
			.spawn()
			.expect("respawn server");
		self.wait_ready()
			.expect("the respawned server did not become ready");
	}

	fn stop(&mut self) {
		let _ = self.child.kill();
		let _ = self.child.wait();
	}

	/// Run one SQL statement against this server's live database, to seed a
	/// state the public API cannot create (e.g. a followers-only account from
	/// an existing database).
	fn exec(&self, sql: &str) {
		let mut conn =
			SqliteConnection::establish(&self.db_path).expect("open server db for test SQL");
		sql_query("PRAGMA busy_timeout = 5000")
			.execute(&mut conn)
			.expect("set busy_timeout");
		sql_query(sql).execute(&mut conn).expect("run test SQL");
	}

	/// Wait until the server is actually serving. A bare TCP connect only
	/// proves the listener exists, so probe with a real request. Returns
	/// `Err` if the server dies before serving (e.g. the port was taken in
	/// the `free_port` race), so the caller can retry on a fresh port.
	fn wait_ready(&mut self) -> Result<(), ()> {
		let deadline = std::time::Instant::now() + Duration::from_secs(20);
		loop {
			if let Ok((status, _, _)) = self.try_post("post-tweet", "")
				&& status != 0
			{
				return Ok(());
			}
			if self.child.try_wait().ok().flatten().is_some() {
				return Err(());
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
	fn try_post(&self, path: &str, body: &str) -> std::io::Result<(u16, String, String)> {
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

	/// One GET attempt against a non-/api route (the frontend), optionally
	/// with a Cookie header.
	fn try_get_cookie(
		&self,
		path: &str,
		cookie: Option<&str>,
	) -> std::io::Result<(u16, String, String)> {
		let mut stream = TcpStream::connect(("127.0.0.1", self.port))?;
		stream.set_read_timeout(Some(Duration::from_secs(10)))?;
		let cookie_line = match cookie {
			Some(c) => format!("Cookie: {c}\r\n"),
			None => String::new(),
		};
		let request = format!(
			"GET /{path} HTTP/1.1\r\nHost: 127.0.0.1\r\n{cookie_line}Connection: close\r\n\r\n"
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
		let (status, _, body) = self.post_full(path, body);
		(status, body)
	}

	/// POST `body` to `/api/<path>`; returns (status, headers, body).
	fn post_full(&self, path: &str, body: &str) -> (u16, String, String) {
		for attempt in 0..10 {
			match self.try_post(path, body) {
				Ok((status, headers, body)) if status != 0 => return (status, headers, body),
				Ok(_) => {}
				Err(_) => {}
			}
			std::thread::sleep(Duration::from_millis(100 * (attempt + 1)));
		}
		panic!("request to /api/{path} never completed");
	}

	/// GET `/<path>`; returns (status, headers, body), retrying transient IO
	/// errors like `post`.
	fn get(&self, path: &str) -> (u16, String, String) {
		self.get_with_cookie_opt(path, None)
	}

	fn get_with_cookie(&self, path: &str, cookie: &str) -> (u16, String, String) {
		self.get_with_cookie_opt(path, Some(cookie))
	}

	fn get_with_cookie_opt(&self, path: &str, cookie: Option<&str>) -> (u16, String, String) {
		for attempt in 0..10 {
			match self.try_get_cookie(path, cookie) {
				Ok((status, headers, body)) if status != 0 => return (status, headers, body),
				Ok(_) => {}
				Err(_) => {}
			}
			std::thread::sleep(Duration::from_millis(100 * (attempt + 1)));
		}
		panic!("request to /{path} never completed");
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

/// Minimal HTTP/1.1 response parser: status code, header block, body.
fn parse_response(raw: &str) -> (u16, String, String) {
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
	(status, head.to_string(), body.to_string())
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

/// Run a scalar `SELECT COUNT(*) AS n ...` against the server's database
/// through an independent SQLite connection.
fn db_count(db_path: &str, sql: &str) -> i64 {
	let mut conn = SqliteConnection::establish(db_path).expect("open db for assertion");
	sql_query("PRAGMA busy_timeout = 5000")
		.execute(&mut conn)
		.expect("set busy_timeout");
	sql_query(sql)
		.get_result::<CountRow>(&mut conn)
		.unwrap_or_else(|e| panic!("query failed ({e}): {sql}"))
		.n
}

// ----------------------------------------------------------------------
// tests
// ----------------------------------------------------------------------

#[test]
fn signup_login_post_read_delete_flow() {
	let server = Server::start();

	// signup: 200 with empty body
	let (status, body) = server.post("signup", &crlf_body(&["alice", "hunter2"]));
	assert_eq!(status, 200, "signup alice");
	assert_eq!(body, "", "ok has an empty body");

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

	// the requested length caps the timeline
	let (_, body) = server.post("private-timeline", &crlf_body(&[&ann, "1"]));
	assert_eq!(parse_timeline(&body), vec![ben2.clone()]);

	// unfollowing empties the personal timeline again
	let (status, _) = server.post("unfollow-user", &crlf_body(&[&ann, "ben"]));
	assert_eq!(status, 200);
	let (_, body) = server.post("private-timeline", &crlf_body(&[&ann, "10"]));
	assert_eq!(parse_timeline(&body).len(), 0);

	// global timeline (anonymous) contains every public tweet, newest first
	let (status, body) = server.post("global-timeline", &crlf_body(&["5"]));
	assert_eq!(status, 200);
	assert_eq!(
		parse_timeline(&body),
		vec![
			ben2.clone(),
			ben1.clone(),
			ids[2].clone(),
			ids[1].clone(),
			ids[0].clone()
		],
		"global timeline order/content: {body}"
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

/// The wire length is any decimal Nat, but the database LIMIT is an i64:
/// lengths above i64::MAX saturate rather than error or wrap, so a u64::MAX
/// request still returns the whole timeline (logic.rs clamp_limit, mirrored
/// by the clamp-limit lemmas in ImplProofs.agda and qc_clamp_limit).
#[test]
fn timeline_length_is_clamped() {
	let server = Server::start();

	let (_, _) = server.post("signup", &crlf_body(&["ann", "pw"]));
	let (_, body) = server.post("login", &crlf_body(&["ann", "pw"]));
	let ann = json_field(&body, "session_token");

	let mut ids = Vec::new();
	for text in ["one", "two", "three"] {
		let (status, body) = server.post("post-tweet", &crlf_body(&[&ann, text]));
		assert_eq!(status, 200);
		ids.push(json_field(&body, "tweet_id"));
	}
	// following self puts ann's own posts on her personal timeline
	let (status, _) = server.post("follow-user", &crlf_body(&[&ann, "ann"]));
	assert_eq!(status, 200);

	let max = u64::MAX.to_string(); // 18446744073709551615 > i64::MAX
	let (status, body) = server.post("global-timeline", &crlf_body(&[&max]));
	assert_eq!(status, 200, "u64::MAX length must not error: {body}");
	assert_eq!(
		parse_timeline(&body),
		vec![ids[2].clone(), ids[1].clone(), ids[0].clone()],
		"u64::MAX length returns the full timeline, newest first: {body}"
	);
	let (status, body) = server.post("private-timeline", &crlf_body(&[&ann, &max]));
	assert_eq!(status, 200, "u64::MAX length must not error: {body}");
	assert_eq!(
		parse_timeline(&body),
		vec![ids[2].clone(), ids[1].clone(), ids[0].clone()],
		"authenticated path clamps the same way: {body}"
	);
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

	// cat replies to their own root as well
	let (status, body) = server.post("post-reply", &crlf_body(&[&cat, "second", &root]));
	assert_eq!(status, 200);
	let reply2 = json_field(&body, "tweet_id");

	// the root tweet shows both replies, newest first
	let (_, body) = server.post("get-tweet", &crlf_body(&[&root]));
	let newest = body
		.find(&reply2)
		.unwrap_or_else(|| panic!("newest reply missing: {body}"));
	let older = body
		.find(&reply)
		.unwrap_or_else(|| panic!("older reply missing: {body}"));
	assert!(newest < older, "replies not newest-first: {body}");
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

	// The returned post carries its parent (`returned-post`'s
	// `parent : Maybe PostId`): a reply reports it as a decimal-string id,
	// a top-level post reports null (Interface.agda's `show-parent`).
	assert!(
		body.contains(&format!("\"parent\":\"{root}\"")),
		"reply must report its parent: {body}"
	);
	let (status, body) = server.post("get-tweet", &crlf_body(&[&root]));
	assert_eq!(status, 200);
	assert!(
		body.contains("\"parent\":null"),
		"root must report no parent: {body}"
	);

	// Deleting a reply keeps it in the parent's reply list (the spec's
	// delete only changes the child's status) while making the reply
	// itself unreadable and un-repliable.
	let (status, _) = server.post("delete-tweet", &crlf_body(&[&dog, &reply]));
	assert_eq!(status, 200);
	let (status, body) = server.post("get-tweet", &crlf_body(&[&root]));
	assert_eq!(status, 200);
	assert!(
		body.contains(&reply),
		"deleted reply dropped from parent reply list: {body}"
	);
	let (status, _) = server.post("get-tweet", &crlf_body(&[&reply]));
	assert_eq!(status, 403, "deleted reply must be unreadable");
	let (status, body) = server.post("post-reply", &crlf_body(&[&cat, "nested", &reply]));
	assert_eq!(status, 403, "replying to a deleted reply must be denied");
	assert_eq!(body, "{\"error\":\"access_denied\"}");
}

#[test]
fn followers_only_visibility_over_the_network() {
	// Followers-only state comes from an existing database (the public API
	// has no endpoint to change an account's default visibility): flip
	// carol's default before her first login caches the account, then drive
	// every visibility rule through the HTTP interface.
	let server = Server::start();

	for user in ["carol", "bob", "alice"] {
		let (status, _) = server.post("signup", &crlf_body(&[user, "pw"]));
		assert_eq!(status, 200, "signup {user}");
	}
	server.exec("UPDATE accounts SET default_visibility = 1 WHERE username = 'carol'");

	let login = |user: &str| -> String {
		let (status, body) = server.post("login", &crlf_body(&[user, "pw"]));
		assert_eq!(status, 200, "login {user}");
		json_field(&body, "session_token")
	};
	let carol = login("carol");
	let bob = login("bob");
	let alice = login("alice");

	// carol's top-level post inherits her followers-only default.
	let (status, body) = server.post("post-tweet", &crlf_body(&[&carol, "secret"]));
	assert_eq!(status, 200);
	let secret = json_field(&body, "tweet_id");

	// Anonymous and unfollowed logged-in readers cannot read it, and it is in
	// neither the anonymous global timeline nor bob's personal timeline.
	let (status, body) = server.post("get-tweet", &crlf_body(&[&secret]));
	assert_eq!(status, 403);
	assert_eq!(body, "{\"error\":\"access_denied\"}");
	let (status, _) = server.post("get-tweet", &crlf_body(&[&bob, &secret]));
	assert_eq!(status, 403);
	let (status, body) = server.post("global-timeline", &crlf_body(&["10"]));
	assert_eq!(status, 200);
	assert!(
		parse_timeline(&body).is_empty(),
		"private post leaked: {body}"
	);
	let (status, body) = server.post("private-timeline", &crlf_body(&[&bob, "10"]));
	assert_eq!(status, 200);
	assert!(
		parse_timeline(&body).is_empty(),
		"unfollowed post leaked: {body}"
	);

	// Following the author makes it readable and lands it in both timelines.
	let (status, _) = server.post("follow-user", &crlf_body(&[&bob, "carol"]));
	assert_eq!(status, 200);
	let (status, body) = server.post("get-tweet", &crlf_body(&[&bob, &secret]));
	assert_eq!(status, 200);
	assert_eq!(json_field(&body, "username"), "carol");
	assert_eq!(json_field(&body, "text"), "secret");
	let (_, body) = server.post("private-timeline", &crlf_body(&[&bob, "10"]));
	assert_eq!(parse_timeline(&body), vec![secret.clone()]);
	let (status, body) = server.post("global-timeline", &crlf_body(&[&bob, "10"]));
	assert_eq!(status, 200);
	assert_eq!(parse_timeline(&body), vec![secret.clone()]);

	// A reply to a followers-only post is followers-only too (`new-reply`),
	// even though alice's own default visibility is everyone.
	let (status, _) = server.post("follow-user", &crlf_body(&[&alice, "carol"]));
	assert_eq!(status, 200);
	let (status, body) = server.post(
		"post-reply",
		&crlf_body(&[&alice, "private reply", &secret]),
	);
	assert_eq!(status, 200);
	let reply = json_field(&body, "tweet_id");

	// Not even alice can read her own followers-only reply (the spec has no
	// author exception), and bob cannot until he follows alice.
	let (status, _) = server.post("get-tweet", &crlf_body(&[&alice, &reply]));
	assert_eq!(status, 403);
	let (status, _) = server.post("get-tweet", &crlf_body(&[&bob, &reply]));
	assert_eq!(status, 403);
	let (status, _) = server.post("get-tweet", &crlf_body(&[&reply]));
	assert_eq!(status, 403);
	let (_, body) = server.post("global-timeline", &crlf_body(&["10"]));
	assert!(
		parse_timeline(&body).is_empty(),
		"private reply leaked anonymously: {body}"
	);

	let (status, _) = server.post("follow-user", &crlf_body(&[&bob, "alice"]));
	assert_eq!(status, 200);
	let (status, body) = server.post("get-tweet", &crlf_body(&[&bob, &reply]));
	assert_eq!(status, 200);
	assert_eq!(json_field(&body, "username"), "alice");
	assert_eq!(json_field(&body, "text"), "private reply");
	let (_, body) = server.post("private-timeline", &crlf_body(&[&bob, "10"]));
	assert_eq!(parse_timeline(&body), vec![reply.clone(), secret.clone()]);
	let (_, body) = server.post("global-timeline", &crlf_body(&[&bob, "10"]));
	assert_eq!(parse_timeline(&body), vec![reply.clone(), secret.clone()]);

	// A top-level post by alice (everyone default) is public: anonymous
	// readers see it and only it in the global timeline.
	let (status, body) = server.post("post-tweet", &crlf_body(&[&alice, "public"]));
	assert_eq!(status, 200);
	let public = json_field(&body, "tweet_id");
	let (status, _) = server.post("get-tweet", &crlf_body(&[&public]));
	assert_eq!(status, 200);
	let (_, body) = server.post("global-timeline", &crlf_body(&["10"]));
	assert_eq!(parse_timeline(&body), vec![public]);
}

#[test]
fn malformed_requests_are_rejected() {
	let server = Server::start();

	// not a number
	let (status, body) = server.post("post-tweet", &crlf_body(&["nope", "hi"]));
	assert_eq!(status, 400);
	assert_eq!(body, "{\"error\":\"bad_request\"}");

	// too few lines
	let (status, body) = server.post("post-tweet", &crlf_body(&["123"]));
	assert_eq!(status, 400);
	assert_eq!(body, "{\"error\":\"bad_request\"}");

	// empty body
	let (status, body) = server.post("post-tweet", "");
	assert_eq!(status, 400);
	assert_eq!(body, "{\"error\":\"bad_request\"}");

	// a non-numeric tweet id
	let (_, _) = server.post("signup", &crlf_body(&["mal", "pw"]));
	let (_, body) = server.post("login", &crlf_body(&["mal", "pw"]));
	let token = json_field(&body, "session_token");
	let (status, _) = server.post("like-tweet", &crlf_body(&[&token, "abc"]));
	assert_eq!(status, 400);
}

#[test]
fn extra_lines_are_rejected() {
	// The wire grammar is exact: `to-request` (Interface.agda) emits precisely
	// an endpoint's fields and `from-input` consumes them, and parsing is
	// unvalidated on purpose — so a body with one line too many is malformed
	// on every endpoint; extra lines are never silently dropped.
	let server = Server::start();
	let cases: &[(&str, &[&str])] = &[
		("post-tweet", &["1", "hi", "extra"]),
		("post-reply", &["1", "hi", "2", "extra"]),
		("delete-tweet", &["1", "2", "extra"]),
		("like-tweet", &["1", "2", "extra"]),
		("unlike-tweet", &["1", "2", "extra"]),
		("follow-user", &["1", "bob", "extra"]),
		("unfollow-user", &["1", "bob", "extra"]),
		("private-timeline", &["1", "5", "extra"]),
		("logout", &["1", "extra"]),
		("login", &["alice", "pw", "extra"]),
		("signup", &["alice", "pw", "extra"]),
		("get-tweet", &["1", "2", "extra"]),
		("global-timeline", &["1", "5", "extra"]),
	];
	for (path, lines) in cases {
		let (status, body) = server.post(path, &crlf_body(lines));
		assert_eq!(status, 400, "{path} with an extra line: {body}");
		assert_eq!(body, "{\"error\":\"bad_request\"}", "{path}");
	}
}

#[test]
fn old_session_survives_relogin() {
	// The spec's `login` constructor frames every other session: issuing a
	// new session leaves existing ones untouched, so an old token survives a
	// re-login (Twitter.agda, mirrored by login-preserves-other-sessions in
	// ImplProofs.agda). The implementation inserts a new session row and
	// leaves existing rows alone, so the old token stays usable.
	let server = Server::start();
	let (_, _) = server.post("signup", &crlf_body(&["old", "pw"]));
	let (_, body) = server.post("login", &crlf_body(&["old", "pw"]));
	let t1 = json_field(&body, "session_token");
	let (_, body) = server.post("login", &crlf_body(&["old", "pw"]));
	let t2 = json_field(&body, "session_token");
	assert_ne!(t1, t2, "each login issues a fresh session");

	// The old token still works...
	let (status, _) = server.post("post-tweet", &crlf_body(&[&t1, "from the old session"]));
	assert_eq!(status, 200, "the old session must survive a re-login");
	// ...and so does the new one.
	let (status, _) = server.post("post-tweet", &crlf_body(&[&t2, "from the new session"]));
	assert_eq!(status, 200);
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
#[test]
fn frontend_files_are_served_and_others_are_not() {
	// A frontend directory the loader recognises: the whitelisted names are
	// served, everything else — including traversal attempts — is not.
	let dir = "/tmp/formal-twitter-it-frontend";
	let _cleanup = TempPath::new_dir(dir);
	for sub in ["", "/classic", "/modern"] {
		std::fs::create_dir_all(format!("{dir}{sub}")).unwrap();
	}
	std::fs::write(format!("{dir}/index.html"), "<html>root</html>").unwrap();
	std::fs::write(format!("{dir}/app.js"), "console.log(1);").unwrap();
	std::fs::write(format!("{dir}/style.css"), "body{}").unwrap();
	std::fs::write(format!("{dir}/classic/index.html"), "<html>classic</html>").unwrap();
	std::fs::write(format!("{dir}/classic/app.js"), "console.log(0);").unwrap();
	std::fs::write(format!("{dir}/classic/style.css"), "body{}").unwrap();
	std::fs::write(format!("{dir}/modern/index.html"), "<html>modern</html>").unwrap();
	std::fs::write(format!("{dir}/modern/app.js"), "console.log(2);").unwrap();
	std::fs::write(format!("{dir}/modern/style.css"), "body{}").unwrap();
	// Present on disk but not whitelisted: must never be served.
	std::fs::write(format!("{dir}/secret.txt"), "not served").unwrap();

	let server = Server::start_with(free_port(), dir, None);

	// whitelisted names are served with their content type and body
	let (status, _headers, body) = server.get("index.html");
	assert_eq!(status, 200);
	assert_eq!(body, "<html>root</html>");
	let (status, headers, _body) = server.get("app.js");
	assert_eq!(status, 200);
	// rocket 0.5 renders ContentType::JavaScript as text/javascript
	assert!(headers.to_ascii_lowercase().contains("content-type:"));
	assert!(headers.to_ascii_lowercase().contains("javascript"));
	let (status, headers, body) = server.get("classic");
	assert_eq!(status, 200);
	assert_eq!(body, "<html>classic</html>");
	let headers_lower = headers.to_ascii_lowercase();
	assert!(headers_lower.contains("text/html"));
	assert!(
		headers_lower.contains("set-cookie") && headers_lower.contains("ft-view=classic"),
		"opening /classic records the view preference: {headers}"
	);
	let (status, headers, body) = server.get("classic/");
	assert_eq!(status, 200, "/classic/ serves the classic page too");
	assert_eq!(body, "<html>classic</html>");
	assert!(headers.to_ascii_lowercase().contains("set-cookie"));
	let (status, headers, body) = server.get("modern/style.css");
	assert_eq!(status, 200);
	assert_eq!(body, "body{}");
	assert!(headers.to_ascii_lowercase().contains("text/css"));
	let (status, headers, _body) = server.get("modern");
	assert_eq!(status, 200);
	let headers_lower = headers.to_ascii_lowercase();
	assert!(
		headers_lower.contains("set-cookie") && headers_lower.contains("ft-view=modern"),
		"opening /modern records the view preference: {headers}"
	);

	// everything outside the whitelist is refused, including traversal
	// attempts: only the whitelisted names are ever read from disk.
	for path in [
		"secret.txt",
		"../secret.txt",
		"classic/../../secret.txt",
		"nope.js",
	] {
		let (status, _headers, body) = server.get(path);
		assert_ne!(status, 200, "GET /{path} must not be served");
		assert_ne!(body, "not served", "GET /{path} leaked the file");
	}

	// The embedded frontend is the fallback only: a sentinel file on disk
	// wins over the embedded copy for every whitelisted name.
	let (status, _headers, body) = server.get("classic/app.js");
	assert_eq!(status, 200);
	assert_eq!(body, "console.log(0);");
	let (status, _headers, body) = server.get("modern");
	assert_eq!(status, 200);
	assert_eq!(body, "<html>modern</html>");

	// `GET /` serves the chosen frontend directly: modern by default, the
	// classic page when the ft-view cookie selects it. The response depends
	// on the cookie, so it must not be cached.
	let (status, headers, body) = server.get("");
	assert_eq!(status, 200, "GET / must serve the modern page by default");
	assert!(headers.to_ascii_lowercase().contains("text/html"));
	assert!(
		headers.to_ascii_lowercase().contains("cache-control"),
		"the view-dependent root page must not be cached"
	);
	assert_eq!(body, "<html>modern</html>");
	let (status, _headers, body) = server.get_with_cookie("", "ft-view=classic");
	assert_eq!(status, 200);
	assert_eq!(body, "<html>classic</html>");
	let (status, _headers, body) = server.get_with_cookie("", "other=1; ft-view=classic");
	assert_eq!(status, 200);
	assert_eq!(body, "<html>classic</html>");
	let (status, _headers, body) = server.get_with_cookie("", "ft-view=modern");
	assert_eq!(status, 200);
	assert_eq!(body, "<html>modern</html>");
	let (status, _headers, body) = server.get_with_cookie("", "ft-view=unknown");
	assert_eq!(status, 200);
	assert_eq!(
		body, "<html>modern</html>",
		"an unknown view falls back to modern"
	);
}

/// With no frontend directory on disk, the whole frontend still serves
/// from the bytes embedded in the binary: the root redirect page and both
/// frontends. This is what makes `nix run` work from any cwd.
#[test]
fn embedded_frontend_serves_without_a_directory() {
	let server = Server::start();

	// GET / serves the selected frontend directly (no client-side redirect):
	// modern by default and classic for a visitor with the ft-view cookie.
	let (status, headers, body) = server.get("");
	assert_eq!(status, 200, "GET / must serve the modern page by default");
	assert!(
		headers.to_ascii_lowercase().contains("text/html"),
		"GET / is HTML: {headers}"
	);
	assert!(
		headers.to_ascii_lowercase().contains("cache-control"),
		"GET / varies by cookie and must not be cached"
	);
	assert!(
		body.contains("site-header") && !body.contains("location.replace"),
		"GET / must directly serve the modern page, not a redirect: {body}"
	);
	assert!(
		body.contains("/modern/style.css") && body.contains("/modern/app.js"),
		"the modern page references its assets by absolute path: {body}"
	);

	let (status, _headers, body) = server.get_with_cookie("", "ft-view=classic");
	assert_eq!(status, 200, "GET / with ft-view=classic");
	assert!(
		body.contains("id=\"masthead\"") && !body.contains("location.replace"),
		"GET / with ft-view=classic must directly serve the classic page: {body}"
	);
	assert!(
		body.contains("/classic/style.css") && body.contains("/classic/app.js"),
		"the classic page references its assets by absolute path: {body}"
	);

	for path in ["modern", "classic"] {
		let (status, headers, body) = server.get(path);
		assert_eq!(status, 200, "GET /{path} from the embedded frontend");
		assert!(
			headers.to_ascii_lowercase().contains("text/html"),
			"GET /{path} is HTML: {headers}"
		);
		assert!(
			body.contains("Formal Twitter"),
			"GET /{path} must be the embedded {path} page: {body}"
		);
		assert!(
			headers
				.to_ascii_lowercase()
				.contains(&format!("ft-view={path}")),
			"GET /{path} must record the view preference: {headers}"
		);
	}

	// The embedded fallback is per-route, not blanket: names outside the
	// whitelist are still refused even with no directory on disk.
	for path in ["secret.txt", "../secret.txt", "modern/../../secret.txt"] {
		let (status, _headers, _body) = server.get(path);
		assert_ne!(status, 200, "GET /{path} must not be served");
	}
}

#[test]
fn frontend_flag_is_resolved_relative_to_the_cwd() {
	// `--frontend frontend` is resolved relative to the cwd: a working
	// directory holding `frontend/` serves those files (the repo-root case,
	// pinned with sentinels so the on-disk copies are distinguishable from
	// the embedded ones).
	let port = free_port();
	let cwd = format!("/tmp/formal-twitter-it-cwd-{port}");
	let _cleanup = TempPath::new_dir(&cwd);
	for sub in ["", "/frontend/modern", "/frontend/classic"] {
		std::fs::create_dir_all(format!("{cwd}{sub}")).unwrap();
	}
	std::fs::write(
		format!("{cwd}/frontend/modern/index.html"),
		"<html>sentinel-modern</html>",
	)
	.unwrap();
	std::fs::write(
		format!("{cwd}/frontend/modern/app.js"),
		"// sentinel-modern-js",
	)
	.unwrap();
	std::fs::write(
		format!("{cwd}/frontend/classic/index.html"),
		"<html>sentinel-classic</html>",
	)
	.unwrap();

	let args: Vec<String> = vec!["--frontend".to_string(), "frontend".to_string()];
	let server = Server::start_custom(port, &args, Some(&cwd));

	let (status, _headers, body) = server.get("modern");
	assert_eq!(status, 200);
	assert_eq!(
		body, "<html>sentinel-modern</html>",
		"the cwd-relative directory must be served"
	);
	let (status, _headers, body) = server.get("classic");
	assert_eq!(status, 200);
	assert_eq!(body, "<html>sentinel-classic</html>");
	let (status, _headers, body) = server.get("modern/app.js");
	assert_eq!(status, 200);
	assert_eq!(body, "// sentinel-modern-js");

	// GET / serves the chosen view from the cwd-relative directory too:
	// modern by default, classic with the cookie.
	let (status, _headers, body) = server.get("");
	assert_eq!(status, 200);
	assert_eq!(body, "<html>sentinel-modern</html>");
	let (status, _headers, body) = server.get_with_cookie("", "ft-view=classic");
	assert_eq!(status, 200);
	assert_eq!(body, "<html>sentinel-classic</html>");
}

#[test]
fn no_frontend_flag_serves_from_beside_the_executable() {
	// Without `--frontend` the server resolves the directory next to the
	// executable (`$out/frontend` under `nix run`); where none exists it
	// falls back to the embedded copies — either way the frontend serves.
	let server = Server::start_custom(free_port(), &[], None);

	let (status, _headers, body) = server.get("");
	assert_eq!(status, 200, "GET / without --frontend");
	assert!(
		body.contains("site-header"),
		"GET / defaults to the embedded modern page: {body}"
	);
	let (status, _headers, body) = server.get_with_cookie("", "ft-view=classic");
	assert_eq!(status, 200, "GET / with ft-view=classic without --frontend");
	assert!(
		body.contains("id=\"masthead\""),
		"GET / with ft-view=classic serves the embedded classic page: {body}"
	);
	for path in ["modern", "classic"] {
		let (status, _headers, body) = server.get(path);
		assert_eq!(status, 200, "GET /{path} without --frontend");
		assert!(
			body.contains("Formal Twitter"),
			"the {path} page must serve: {body}"
		);
	}
}

#[test]
fn cache_control_headers_follow_the_spec() {
	let server = Server::start();

	// signup carries nothing secret: no cache-control
	let (status, headers, _) = server.post_full("signup", &crlf_body(&["alice", "pw"]));
	assert_eq!(status, 200);
	assert!(!headers.to_ascii_lowercase().contains("cache-control"));

	// the issued session token is marked no-store
	let (status, headers, body) = server.post_full("login", &crlf_body(&["alice", "pw"]));
	assert_eq!(status, 200);
	assert!(
		headers
			.to_ascii_lowercase()
			.contains("cache-control: no-store")
	);
	let token = json_field(&body, "session_token");

	// a created tweet is not marked no-store
	let (status, headers, body) = server.post_full("post-tweet", &crlf_body(&[&token, "hi"]));
	assert_eq!(status, 200);
	assert!(!headers.to_ascii_lowercase().contains("cache-control"));
	let pid = json_field(&body, "tweet_id");

	// reading a tweet is marked no-store and carries JSON
	let (status, headers, _) = server.post_full("get-tweet", &crlf_body(&[&pid]));
	assert_eq!(status, 200);
	assert!(
		headers
			.to_ascii_lowercase()
			.contains("cache-control: no-store")
	);
	assert!(
		headers
			.to_ascii_lowercase()
			.contains("content-type: application/json")
	);

	// timelines are marked no-store
	let (status, headers, _) = server.post_full("global-timeline", &crlf_body(&["5"]));
	assert_eq!(status, 200);
	assert!(
		headers
			.to_ascii_lowercase()
			.contains("cache-control: no-store")
	);

	// error responses are not cacheable and carry JSON
	let (status, headers, _) = server.post_full("get-tweet", &crlf_body(&["999999"]));
	assert_eq!(status, 403);
	assert!(!headers.to_ascii_lowercase().contains("cache-control"));
	assert!(
		headers
			.to_ascii_lowercase()
			.contains("content-type: application/json")
	);
}

#[test]
fn sessions_expire_after_their_ttl() {
	// A one-second session TTL: the session is live immediately and gone
	// after the TTL has passed. Expiry is checked at lookup time, so it is
	// observed even from a warm cache, without waiting for the background
	// reaper.
	let server = Server::start_with(free_port(), "/tmp/formal-twitter-it-no-frontend", Some(1));

	let (_, _) = server.post("signup", &crlf_body(&["ttl", "pw"]));
	let (_, body) = server.post("login", &crlf_body(&["ttl", "pw"]));
	let token = json_field(&body, "session_token");

	// live within the TTL
	let (status, _) = server.post("post-tweet", &crlf_body(&[&token, "in time"]));
	assert_eq!(status, 200);

	// expired after the TTL has passed
	std::thread::sleep(Duration::from_millis(1500));
	let (status, body) = server.post("post-tweet", &crlf_body(&[&token, "too late"]));
	assert_eq!(status, 401);
	assert_eq!(body, "{\"error\":\"session_expired\"}");

	// a fresh login works again
	let (_, body) = server.post("login", &crlf_body(&["ttl", "pw"]));
	let token2 = json_field(&body, "session_token");
	let (status, _) = server.post("post-tweet", &crlf_body(&[&token2, "again"]));
	assert_eq!(status, 200);
}
/// Everything a write endpoint returns must already be committed to the
/// database when the HTTP response arrives: an independent SQLite connection
/// checks the affected row after each write returns.
#[test]
fn writes_are_committed_before_each_response() {
	let server = Server::start();

	// signup -> accounts row with the hashed password and everyone default
	let (status, _) = server.post("signup", &crlf_body(&["w", "pw"]));
	assert_eq!(status, 200);
	assert_eq!(
		db_count(
			&server.db_path,
			"SELECT COUNT(*) AS n FROM accounts WHERE username = 'w' AND default_visibility = 0 AND length(password) = 64"
		),
		1,
		"signup row must be committed before the response"
	);

	// login -> active session row
	let (_, body) = server.post("login", &crlf_body(&["w", "pw"]));
	let token = json_field(&body, "session_token");
	assert_eq!(
		db_count(
			&server.db_path,
			&format!(
				"SELECT COUNT(*) AS n FROM sessions WHERE token = '{token}' AND username = 'w' AND status = 1"
			)
		),
		1,
		"session row must be committed before the response"
	);

	// post-tweet -> live public post row
	let (_, body) = server.post("post-tweet", &crlf_body(&[&token, "committed"]));
	let pid = json_field(&body, "tweet_id");
	assert_eq!(
		db_count(
			&server.db_path,
			&format!(
				"SELECT COUNT(*) AS n FROM posts WHERE id = '{pid}' AND author = 'w' AND text = 'committed' AND visibility = 0 AND status = 0 AND parent IS NULL"
			)
		),
		1,
		"post row must be committed before the response"
	);

	// post-reply -> child post row with parent plus replies link
	let (_, body) = server.post("post-reply", &crlf_body(&[&token, "kid", &pid]));
	let reply = json_field(&body, "tweet_id");
	assert_eq!(
		db_count(
			&server.db_path,
			&format!(
				"SELECT COUNT(*) AS n FROM posts WHERE id = '{reply}' AND parent = '{pid}' AND author = 'w' AND text = 'kid'"
			)
		),
		1,
		"reply post row must be committed before the response"
	);
	assert_eq!(
		db_count(
			&server.db_path,
			&format!(
				"SELECT COUNT(*) AS n FROM replies WHERE parent_id = '{pid}' AND child_id = '{reply}'"
			)
		),
		1,
		"reply link must be committed before the response"
	);

	// like-tweet / unlike-tweet -> likes row appears and disappears
	assert_eq!(
		server.post("like-tweet", &crlf_body(&[&token, &pid])).0,
		200
	);
	assert_eq!(
		db_count(
			&server.db_path,
			&format!("SELECT COUNT(*) AS n FROM likes WHERE post_id = '{pid}' AND username = 'w'")
		),
		1,
		"like row must be committed before the response"
	);
	assert_eq!(
		server.post("unlike-tweet", &crlf_body(&[&token, &pid])).0,
		200
	);
	assert_eq!(
		db_count(
			&server.db_path,
			&format!("SELECT COUNT(*) AS n FROM likes WHERE post_id = '{pid}' AND username = 'w'")
		),
		0,
		"unlike row must be deleted before the response"
	);

	// follow-user / unfollow-user -> follows row appears and disappears
	assert_eq!(
		server.post("follow-user", &crlf_body(&[&token, "bob"])).0,
		200
	);
	assert_eq!(
		db_count(
			&server.db_path,
			"SELECT COUNT(*) AS n FROM follows WHERE follower = 'w' AND followee = 'bob'"
		),
		1,
		"follow row must be committed before the response"
	);
	assert_eq!(
		server.post("unfollow-user", &crlf_body(&[&token, "bob"])).0,
		200
	);
	assert_eq!(
		db_count(
			&server.db_path,
			"SELECT COUNT(*) AS n FROM follows WHERE follower = 'w' AND followee = 'bob'"
		),
		0,
		"unfollow row must be deleted before the response"
	);

	// delete-tweet -> the row stays with status = deleted (1)
	assert_eq!(
		server.post("delete-tweet", &crlf_body(&[&token, &pid])).0,
		200
	);
	assert_eq!(
		db_count(
			&server.db_path,
			&format!("SELECT COUNT(*) AS n FROM posts WHERE id = '{pid}' AND status = 1")
		),
		1,
		"delete must commit the deleted status before the response"
	);

	// logout -> the session row stays revoked (2), not removed
	assert_eq!(server.post("logout", &crlf_body(&[&token])).0, 200);
	assert_eq!(
		db_count(
			&server.db_path,
			&format!("SELECT COUNT(*) AS n FROM sessions WHERE token = '{token}' AND status = 2")
		),
		1,
		"logout must commit the revoked status before the response"
	);
}

/// Restarting over an existing database preserves every table, not just
/// accounts and posts: follows, likes, replies, visibility, deletion and
/// revoked sessions all survive a cold start.
#[test]
fn restart_preserves_all_persisted_state() {
	let mut server = Server::start();

	for user in ["alice", "bob"] {
		assert_eq!(server.post("signup", &crlf_body(&[user, "pw"])).0, 200);
	}
	// Seed a followers-only default before bob's first login (the public API
	// cannot change an account's default visibility).
	server.exec("UPDATE accounts SET default_visibility = 1 WHERE username = 'bob'");
	let login = |s: &Server, user: &str| -> String {
		let (status, body) = s.post("login", &crlf_body(&[user, "pw"]));
		assert_eq!(status, 200, "login {user}");
		json_field(&body, "session_token")
	};
	let alice = login(&server, "alice");
	let bob = login(&server, "bob");
	let alice2 = login(&server, "alice");

	// bob's top-level post is followers-only (default visibility).
	let (_, body) = server.post("post-tweet", &crlf_body(&[&bob, "bob secret"]));
	let secret = json_field(&body, "tweet_id");
	// alice's top-level post is public.
	let (_, body) = server.post("post-tweet", &crlf_body(&[&alice, "root"]));
	let root = json_field(&body, "tweet_id");
	// The reply inherits followers-only from bob's default visibility (the
	// parent is public, so `new-reply` uses the poster's default).
	let (_, body) = server.post("post-reply", &crlf_body(&[&bob, "bob reply", &root]));
	let reply = json_field(&body, "tweet_id");
	// alice follows bob, bob likes the root.
	assert_eq!(
		server.post("follow-user", &crlf_body(&[&alice, "bob"])).0,
		200
	);
	assert_eq!(server.post("like-tweet", &crlf_body(&[&bob, &root])).0, 200);
	// A deleted post must stay deleted after the restart.
	let (_, body) = server.post("post-tweet", &crlf_body(&[&alice, "temp"]));
	let temp = json_field(&body, "tweet_id");
	assert_eq!(
		server.post("delete-tweet", &crlf_body(&[&alice, &temp])).0,
		200
	);
	// A revoked session must stay revoked after the restart.
	assert_eq!(server.post("logout", &crlf_body(&[&alice2])).0, 200);

	server.restart();

	// Accounts and their password hashes survived: both live tokens still
	// work, the revoked one stays expired.
	let (status, body) = server.post("post-tweet", &crlf_body(&[&alice, "after"]));
	assert_eq!(status, 200, "alice's session must survive the restart");
	let after = json_field(&body, "tweet_id");
	let (status, body) = server.post("post-tweet", &crlf_body(&[&bob, "bob after"]));
	assert_eq!(status, 200, "bob's session must survive the restart");
	let bob_after = json_field(&body, "tweet_id");
	let (status, body) = server.post("post-tweet", &crlf_body(&[&alice2, "revoked"]));
	assert_eq!(status, 401, "revoked session must stay revoked");
	assert_eq!(body, "{\"error\":\"session_expired\"}");

	// Follows, likes and replies survived: the public root shows one like and
	// the reply, and the personal timeline still follows bob.
	let (status, body) = server.post("get-tweet", &crlf_body(&[&root]));
	assert_eq!(status, 200);
	assert_eq!(json_field(&body, "text"), "root");
	assert_eq!(json_number(&body, "likes"), 1);
	assert!(body.contains(&reply), "reply lost across restart: {body}");
	let (_, body) = server.post("private-timeline", &crlf_body(&[&alice, "10"]));
	assert_eq!(
		parse_timeline(&body),
		vec![bob_after.clone(), reply.clone(), secret.clone()],
		"follow relation lost across restart"
	);

	// Followers-only visibility and deletion survived.
	let (status, _) = server.post("get-tweet", &crlf_body(&[&secret]));
	assert_eq!(status, 403, "followers-only post leaked anonymously");
	let (status, _) = server.post("get-tweet", &crlf_body(&[&alice, &secret]));
	assert_eq!(status, 200, "follower lost access across restart");
	let (status, _) = server.post("get-tweet", &crlf_body(&[&bob_after]));
	assert_eq!(status, 403, "bob's default visibility lost across restart");
	let (status, _) = server.post("get-tweet", &crlf_body(&[&alice, &bob_after]));
	assert_eq!(status, 200, "follower lost access to bob's new post");
	let (status, _) = server.post("get-tweet", &crlf_body(&[&reply]));
	assert_eq!(status, 403, "followers-only reply leaked anonymously");
	let (status, _) = server.post("get-tweet", &crlf_body(&[&temp]));
	assert_eq!(status, 403, "deleted post must stay deleted");
	let (status, _) = server.post("get-tweet", &crlf_body(&[&alice, &temp]));
	assert_eq!(status, 403, "deleted post must stay deleted for its author");

	// Anonymous global timeline: public live posts only, newest first.
	let (status, body) = server.post("global-timeline", &crlf_body(&["10"]));
	assert_eq!(status, 200);
	assert_eq!(
		parse_timeline(&body),
		vec![after.clone(), root.clone()],
		"global timeline state lost across restart"
	);
}

/// An invalid database file (garbage bytes) is refused: the server exits
/// non-zero with an error on stderr, never binds the port, and leaves the
/// corrupt file byte-for-byte untouched. Mirrors the `open-model` lemmas in
/// backend/ImplProofs.agda.
#[test]
fn invalid_database_file_refuses_to_start() {
	let port = free_port();
	let db_path = format!("/tmp/formal-twitter-it-bad-{}.sqlite", port);
	let _cleanup = TempPath::new_file(&db_path);
	let garbage = b"this is not a sqlite database".to_vec();
	std::fs::write(&db_path, &garbage).expect("write garbage db file");

	let mut child = Command::new(BIN)
		.arg("--db")
		.arg(&db_path)
		.arg("--port")
		.arg(port.to_string())
		.arg("--frontend")
		.arg("/tmp/formal-twitter-it-no-frontend")
		.stdout(Stdio::piped())
		.stderr(Stdio::piped())
		.spawn()
		.expect("spawn server");

	// The server must exit on its own — never serve, never hang.
	let deadline = std::time::Instant::now() + Duration::from_secs(20);
	let status = loop {
		if let Some(status) = child.try_wait().expect("wait on child") {
			break status;
		}
		assert!(
			std::time::Instant::now() < deadline,
			"server did not exit on an invalid database file"
		);
		std::thread::sleep(Duration::from_millis(50));
	};
	assert!(
		!status.success(),
		"an invalid database must not start successfully"
	);

	// The error names the problem on stderr.
	let mut err = String::new();
	child
		.stderr
		.take()
		.expect("captured stderr")
		.read_to_string(&mut err)
		.expect("read stderr");
	assert!(
		err.contains("cannot open database"),
		"stderr should report the open failure, got: {err}"
	);

	// The corrupt file is left untouched: it is refused, not repaired or
	// overwritten.
	let after = std::fs::read(&db_path).expect("read db file");
	assert_eq!(
		after, garbage,
		"the invalid database file must not be modified"
	);
}
