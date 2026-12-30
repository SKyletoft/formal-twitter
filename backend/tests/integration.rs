//! Network integration tests: these spawn the actual server binary and talk to
//! it over TCP, exercising the full HTTP surface of `spec/Interface.agda`
//! (request framing, response formats, status codes) as well as reentrant
//! startup from an existing database.
//!
//! The server is launched with the path cargo exposes through
//! `CARGO_BIN_EXE_*`, so `cargo test` builds the binary first.

use std::io::{BufRead, BufReader, Read, Write};
use std::net::TcpListener;
use std::net::TcpStream;
use std::path::PathBuf;
use std::process::{Child, Command, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{Duration, Instant};

use formal_twitter::model::{Account, Post, PostStatus, SessionStatus, Visibility, World};
use formal_twitter::store;

/// Response headers as `(name, value)` pairs.
type Headers = Vec<(String, String)>;

/// A parsed HTTP response: status, headers and body.
type ParsedResponse = (u16, Headers, String);

/// The server binary cargo built for this package.
fn binary_path() -> String {
	for name in [
		"CARGO_BIN_EXE_formal_twitter",
		"CARGO_BIN_EXE_formal-twitter",
	] {
		if let Ok(p) = std::env::var(name) {
			return p;
		}
	}
	panic!("server binary path not exposed by cargo");
}

fn unique_db_path() -> PathBuf {
	static COUNTER: AtomicUsize = AtomicUsize::new(0);
	let n = COUNTER.fetch_add(1, Ordering::SeqCst);
	std::env::temp_dir().join(format!("ft-integration-{}-{n}.db", std::process::id()))
}

fn free_port() -> u16 {
	TcpListener::bind("127.0.0.1:0")
		.unwrap()
		.local_addr()
		.unwrap()
		.port()
}

/// A running server instance: it owns the child process and the database file.
struct Server {
	child: Child,
	port: u16,
	#[allow(dead_code)]
	db_path: PathBuf,
	log_path: PathBuf,
}

impl Server {
	/// Start the server against a fresh database at a new path and port.
	fn start() -> Server {
		Server::start_with_db(unique_db_path())
	}

	/// Start the server against `db_path` (creating it if absent, loading it if
	/// present — this is the reentrant startup path).
	fn start_with_db(db_path: PathBuf) -> Server {
		let port = free_port();
		let log_path = db_path.with_extension("log");
		let log_file = std::fs::File::create(&log_path).expect("failed to create log file");
		let child = Command::new(binary_path())
			.arg("--db")
			.arg(&db_path)
			.arg("--port")
			.arg(port.to_string())
			.stdout(Stdio::null())
			.stderr(log_file)
			.spawn()
			.expect("failed to spawn the server");
		let mut server = Server {
			child,
			port,
			db_path: db_path.clone(),
			log_path,
		};
		server.wait_ready();
		server
	}

	/// Poll `/api/health` until the server answers, failing if it dies first.
	fn wait_ready(&mut self) {
		let deadline = Instant::now() + Duration::from_secs(15);
		loop {
			if let Some(status) = self.child.try_wait().unwrap() {
				let log = std::fs::read_to_string(&self.log_path).unwrap_or_default();
				panic!("server exited before becoming ready: {status}; server log:\n{log}");
			}
			if Instant::now() > deadline {
				panic!("server did not become ready in time");
			}
			if let Ok((200, _, _)) = self.try_request("GET", "/api/health", "") {
				return;
			}
			std::thread::sleep(Duration::from_millis(50));
		}
	}

	/// Perform an HTTP/1.1 request, returning `(status, body)`.
	fn request(&self, method: &str, path: &str, body: &str) -> (u16, String) {
		let (status, _, body) = self.try_request(method, path, body).unwrap();
		(status, body)
	}

	/// As [`Server::request`], but also returning the response headers.
	fn request_headers(&self, method: &str, path: &str, body: &str) -> ParsedResponse {
		self.try_request(method, path, body).unwrap()
	}

	fn try_request(&self, method: &str, path: &str, body: &str) -> std::io::Result<ParsedResponse> {
		let mut stream = TcpStream::connect(("127.0.0.1", self.port))?;
		stream.set_read_timeout(Some(Duration::from_secs(10)))?;
		let request = format!(
			"{method} {path} HTTP/1.1\r\nHost: 127.0.0.1\r\nContent-Type: text/plain\r\n\
             Content-Length: {}\r\nConnection: close\r\n\r\n{body}",
			body.len()
		);
		stream.write_all(request.as_bytes())?;
		stream.flush()?;
		let mut reader = BufReader::new(stream);

		let mut status_line = String::new();
		reader.read_line(&mut status_line)?;
		let status: u16 = status_line
			.split_whitespace()
			.nth(1)
			.ok_or_else(|| std::io::Error::other("malformed status line"))?
			.parse()
			.map_err(std::io::Error::other)?;

		let mut headers = Vec::new();
		let mut content_length = 0usize;
		loop {
			let mut line = String::new();
			if reader.read_line(&mut line)? == 0 {
				break;
			}
			if line == "\r\n" || line == "\n" {
				break;
			}
			if let Some((name, value)) = line.split_once(':') {
				let name = name.trim().to_string();
				let value = value.trim().to_string();
				if name.eq_ignore_ascii_case("content-length") {
					content_length = value.parse().unwrap_or(0);
				}
				headers.push((name, value));
			}
		}

		let mut buf = vec![0u8; content_length];
		if content_length > 0 {
			reader.read_exact(&mut buf)?;
		}
		Ok((status, headers, String::from_utf8_lossy(&buf).into_owned()))
	}
}

impl Drop for Server {
	fn drop(&mut self) {
		let _ = self.child.kill();
		let _ = self.child.wait();
	}
}

// ---------------------------------------------------------------------------
// Small response extractors (the JSON bodies are simple and known).
// ---------------------------------------------------------------------------

fn field_string(body: &str, field: &str) -> String {
	let key = format!("\"{field}\": \"");
	let start = body
		.find(&key)
		.unwrap_or_else(|| panic!("no {field} in {body}"))
		+ key.len();
	let rest = &body[start..];
	let end = rest.find('"').unwrap();
	rest[..end].to_string()
}

fn field_number(body: &str, field: &str) -> u64 {
	let key = format!("\"{field}\": ");
	let start = body
		.find(&key)
		.unwrap_or_else(|| panic!("no {field} in {body}"))
		+ key.len();
	let rest = &body[start..];
	let end = rest
		.find(|c: char| !c.is_ascii_digit())
		.unwrap_or(rest.len());
	rest[..end].parse().unwrap()
}

fn field_ids(body: &str, field: &str) -> Vec<u64> {
	let key = format!("\"{field}\": [");
	let start = body
		.find(&key)
		.unwrap_or_else(|| panic!("no {field} in {body}"))
		+ key.len();
	let rest = &body[start..];
	let end = rest.find(']').unwrap();
	rest[..end]
		.split(',')
		.filter_map(|s| s.trim().parse().ok())
		.collect()
}

/// A spec-framed body: every line terminated by CRLF (`unlines-crlf`).
fn frame(lines: &[&str]) -> String {
	let mut s = String::new();
	for l in lines {
		s.push_str(l);
		s.push_str("\r\n");
	}
	s
}

/// Look up a response header by name (case-insensitive).
fn header(headers: &[(String, String)], name: &str) -> Option<String> {
	headers
		.iter()
		.find(|(n, _)| n.eq_ignore_ascii_case(name))
		.map(|(_, v)| v.clone())
}

// ---------------------------------------------------------------------------
// Tests
// ---------------------------------------------------------------------------

#[test]
fn signup_login_post_and_read_back() {
	let s = Server::start();
	// signup, then login yields session token "1".
	assert_eq!(
		s.request("POST", "/api/signup", &frame(&["alice", "pw"])),
		(200, String::new())
	);
	let (status, body) = s.request("POST", "/api/login", &frame(&["alice", "pw"]));
	assert_eq!(status, 200);
	assert_eq!(field_string(&body, "session_token"), "1");

	// post a tweet as alice.
	let (status, body) = s.request("POST", "/api/post-tweet", &frame(&["1", "hello world"]));
	assert_eq!(status, 200);
	assert_eq!(field_string(&body, "tweet_id"), "1");

	// anonymous global timeline lists it.
	let (status, body) = s.request("POST", "/api/global-timeline", &frame(&["10"]));
	assert_eq!(status, 200);
	assert_eq!(field_ids(&body, "timeline"), vec![1]);

	// anonymous read of the post returns its content.
	let (status, body) = s.request("POST", "/api/get-tweet", &frame(&["1"]));
	assert_eq!(status, 200);
	assert_eq!(field_string(&body, "username"), "alice");
	assert_eq!(field_string(&body, "text"), "hello world");
	assert_eq!(field_number(&body, "likes"), 0);
	assert_eq!(field_ids(&body, "replies"), Vec::<u64>::new());
}

#[test]
fn duplicate_signup_and_bad_login_fail() {
	let s = Server::start();
	assert_eq!(
		s.request("POST", "/api/signup", &frame(&["alice", "pw"])),
		(200, String::new())
	);
	// second signup with the same username is rejected.
	let (status, body) = s.request("POST", "/api/signup", &frame(&["alice", "pw"]));
	assert_eq!(status, 400);
	assert_eq!(field_string(&body, "error"), "signup_failed");
	// wrong password is rejected.
	let (status, body) = s.request("POST", "/api/login", &frame(&["alice", "wrong"]));
	assert_eq!(status, 401);
	assert_eq!(field_string(&body, "error"), "login_failed");
	// unknown user is rejected.
	let (status, body) = s.request("POST", "/api/login", &frame(&["bob", "pw"]));
	assert_eq!(status, 401);
	assert_eq!(field_string(&body, "error"), "login_failed");
}

#[test]
fn reply_appears_under_its_parent() {
	let s = Server::start();
	s.request("POST", "/api/signup", &frame(&["alice", "pw"]));
	let (_, body) = s.request("POST", "/api/login", &frame(&["alice", "pw"]));
	let token = field_string(&body, "session_token");

	let (_, body) = s.request("POST", "/api/post-tweet", &frame(&[&token, "parent tweet"]));
	let parent = field_string(&body, "tweet_id");
	let (_, body) = s.request(
		"POST",
		"/api/post-reply",
		&frame(&[&token, "a reply", &parent]),
	);
	let reply = field_string(&body, "tweet_id");
	assert_ne!(parent, reply);

	// the parent now lists the reply.
	let (_, body) = s.request("POST", "/api/get-tweet", &frame(&[&token, &parent]));
	assert_eq!(
		field_ids(&body, "replies"),
		vec![reply.parse::<u64>().unwrap()]
	);
}

#[test]
fn like_then_unlike_changes_the_count() {
	let s = Server::start();
	s.request("POST", "/api/signup", &frame(&["alice", "pw"]));
	s.request("POST", "/api/signup", &frame(&["bob", "pw"]));
	let (_, body) = s.request("POST", "/api/login", &frame(&["alice", "pw"]));
	let alice = field_string(&body, "session_token");
	let (_, body) = s.request("POST", "/api/login", &frame(&["bob", "pw"]));
	let bob = field_string(&body, "session_token");

	let (_, body) = s.request("POST", "/api/post-tweet", &frame(&[&alice, "likeable"]));
	let pid = field_string(&body, "tweet_id");

	// bob likes alice's post.
	assert_eq!(
		s.request("POST", "/api/like-tweet", &frame(&[&bob, &pid])),
		(200, String::new())
	);
	let (_, body) = s.request("POST", "/api/get-tweet", &frame(&[&bob, &pid]));
	assert_eq!(field_number(&body, "likes"), 1);

	// liking twice does not double-count (no-duplicate-likes).
	assert_eq!(
		s.request("POST", "/api/like-tweet", &frame(&[&bob, &pid])),
		(200, String::new())
	);
	let (_, body) = s.request("POST", "/api/get-tweet", &frame(&[&bob, &pid]));
	assert_eq!(field_number(&body, "likes"), 1);

	// bob unlikes.
	assert_eq!(
		s.request("POST", "/api/unlike-tweet", &frame(&[&bob, &pid])),
		(200, String::new())
	);
	let (_, body) = s.request("POST", "/api/get-tweet", &frame(&[&bob, &pid]));
	assert_eq!(field_number(&body, "likes"), 0);
}

#[test]
fn only_the_author_can_delete() {
	let s = Server::start();
	s.request("POST", "/api/signup", &frame(&["alice", "pw"]));
	s.request("POST", "/api/signup", &frame(&["bob", "pw"]));
	let (_, body) = s.request("POST", "/api/login", &frame(&["alice", "pw"]));
	let alice = field_string(&body, "session_token");
	let (_, body) = s.request("POST", "/api/login", &frame(&["bob", "pw"]));
	let bob = field_string(&body, "session_token");

	let (_, body) = s.request("POST", "/api/post-tweet", &frame(&[&alice, "alice's post"]));
	let pid = field_string(&body, "tweet_id");

	// bob is not the author: denied.
	let (status, body) = s.request("POST", "/api/delete-tweet", &frame(&[&bob, &pid]));
	assert_eq!(status, 403);
	assert_eq!(field_string(&body, "error"), "access_denied");

	// alice is the author: success, and the post becomes unreadable.
	assert_eq!(
		s.request("POST", "/api/delete-tweet", &frame(&[&alice, &pid])),
		(200, String::new())
	);
	let (status, body) = s.request("POST", "/api/get-tweet", &frame(&[&alice, &pid]));
	assert_eq!(status, 403);
	assert_eq!(field_string(&body, "error"), "access_denied");
}

#[test]
fn invalid_and_revoked_sessions_expire() {
	let s = Server::start();
	s.request("POST", "/api/signup", &frame(&["alice", "pw"]));
	let (_, body) = s.request("POST", "/api/login", &frame(&["alice", "pw"]));
	let token = field_string(&body, "session_token");

	// a never-issued session id is expired.
	let (status, body) = s.request("POST", "/api/post-tweet", &frame(&["999", "hi"]));
	assert_eq!(status, 401);
	assert_eq!(field_string(&body, "error"), "session_expired");

	// logging out revokes the session; using it afterwards is expired.
	assert_eq!(
		s.request("POST", "/api/logout", &frame(&[&token])),
		(200, String::new())
	);
	let (status, body) = s.request("POST", "/api/post-tweet", &frame(&[&token, "hi"]));
	assert_eq!(status, 401);
	assert_eq!(field_string(&body, "error"), "session_expired");
}

#[test]
fn restart_reloads_persisted_state() {
	let db_path = unique_db_path();
	let tweet_id;
	let token;
	{
		let s = Server::start_with_db(db_path.clone());
		s.request("POST", "/api/signup", &frame(&["alice", "pw"]));
		s.request("POST", "/api/signup", &frame(&["bob", "pw"]));
		let (_, body) = s.request("POST", "/api/login", &frame(&["alice", "pw"]));
		token = field_string(&body, "session_token");
		let (_, body) = s.request("POST", "/api/login", &frame(&["bob", "pw"]));
		let bob = field_string(&body, "session_token");
		let (_, body) = s.request("POST", "/api/post-tweet", &frame(&[&token, "persisted"]));
		tweet_id = field_string(&body, "tweet_id");
		// bob follows alice and likes her post.
		s.request("POST", "/api/follow-user", &frame(&[&bob, "alice"]));
		s.request("POST", "/api/like-tweet", &frame(&[&bob, &tweet_id]));
		// s is dropped here, killing the server.
	}
	// A fresh server on the same database sees the earlier post, its like,
	// bob's follow, and alice's live session (reentrancy).
	let s = Server::start_with_db(db_path.clone());
	let (_, body) = s.request("POST", "/api/global-timeline", &frame(&["10"]));
	assert_eq!(
		field_ids(&body, "timeline"),
		vec![tweet_id.parse::<u64>().unwrap()]
	);
	let (_, body) = s.request("POST", "/api/get-tweet", &frame(&[&tweet_id]));
	assert_eq!(field_string(&body, "text"), "persisted");
	assert_eq!(field_number(&body, "likes"), 1);

	// The follow survived: a fresh bob session still sees alice's post on his
	// personal timeline.
	let (_, body) = s.request("POST", "/api/login", &frame(&["bob", "pw"]));
	let bob2 = field_string(&body, "session_token");
	let (_, body) = s.request("POST", "/api/private-timeline", &frame(&[&bob2, "10"]));
	assert_eq!(
		field_ids(&body, "timeline"),
		vec![tweet_id.parse::<u64>().unwrap()]
	);

	// alice's pre-restart session is still active, and the post counter
	// continues where it left off.
	let (_, body) = s.request(
		"POST",
		"/api/post-tweet",
		&frame(&[&token, "after restart"]),
	);
	assert_eq!(field_string(&body, "tweet_id"), "2");
}

#[test]
fn followers_only_posts_are_restricted() {
	// The HTTP API always registers accounts with `everyone` visibility, so a
	// followers-only post cannot be created through the network.  Seed the
	// database directly with `store::save_delta` (from an empty world), then
	// let the server load it.
	let db_path = unique_db_path();
	{
		let mut conn = store::open(&db_path).expect("open seed db");
		let mut w = World::default();
		for name in ["alice", "bob", "carol"] {
			w.accounts.insert(
				name.to_string(),
				Account {
					password: "pw".to_string(),
					default_visibility: Visibility::Everyone,
				},
			);
		}
		w.posts.insert(
			1,
			Post {
				author: "alice".to_string(),
				text: "secret".to_string(),
				visibility: Visibility::FollowersOnly,
				status: PostStatus::Live,
				likes: vec![],
				parent: None,
			},
		);
		// bob follows alice; carol does not.
		w.follows.insert(("bob".to_string(), "alice".to_string()));
		// session 1 is bob's, session 2 is carol's.
		w.sessions
			.insert(1, SessionStatus::Active("bob".to_string()));
		w.sessions
			.insert(2, SessionStatus::Active("carol".to_string()));
		w.next_post_id = 2;
		w.next_session_id = 3;
		store::save_delta(&World::default(), &w, &mut conn).expect("save seed world");
	}

	let s = Server::start_with_db(db_path);
	// anonymous read of a followers-only post is denied (not public).
	let (status, body) = s.request("POST", "/api/get-tweet", &frame(&["1"]));
	assert_eq!(status, 403);
	assert_eq!(field_string(&body, "error"), "access_denied");

	// bob follows alice, so he can read it.
	let (status, body) = s.request("POST", "/api/get-tweet", &frame(&["1", "1"]));
	assert_eq!(status, 200);
	assert_eq!(field_string(&body, "text"), "secret");

	// carol does not follow alice, so she cannot.
	let (status, body) = s.request("POST", "/api/get-tweet", &frame(&["2", "1"]));
	assert_eq!(status, 403);
	assert_eq!(field_string(&body, "error"), "access_denied");
}

#[test]
fn personal_timeline_only_lists_followed_authors() {
	let s = Server::start();
	s.request("POST", "/api/signup", &frame(&["alice", "pw"]));
	s.request("POST", "/api/signup", &frame(&["bob", "pw"]));
	let (_, body) = s.request("POST", "/api/login", &frame(&["alice", "pw"]));
	let alice = field_string(&body, "session_token");
	let (_, body) = s.request("POST", "/api/login", &frame(&["bob", "pw"]));
	let bob = field_string(&body, "session_token");

	// alice posts, bob posts.
	let (_, body) = s.request("POST", "/api/post-tweet", &frame(&[&alice, "from alice"]));
	let alice_pid = field_string(&body, "tweet_id");
	s.request("POST", "/api/post-tweet", &frame(&[&bob, "from bob"]));

	// Before following anyone, bob's personal timeline is empty.
	let (_, body) = s.request("POST", "/api/private-timeline", &frame(&[&bob, "10"]));
	assert_eq!(field_ids(&body, "timeline"), Vec::<u64>::new());

	// bob follows alice: his personal timeline now lists alice's post.  His own
	// post stays out, because the personal timeline only contains posts by
	// authors the user follows, and bob does not follow himself.
	assert_eq!(
		s.request("POST", "/api/follow-user", &frame(&[&bob, "alice"])),
		(200, String::new())
	);
	let (_, body) = s.request("POST", "/api/private-timeline", &frame(&[&bob, "10"]));
	assert_eq!(
		field_ids(&body, "timeline"),
		vec![alice_pid.parse::<u64>().unwrap()]
	);

	// alice follows nobody, so her personal timeline stays empty despite her post.
	let (_, body) = s.request("POST", "/api/private-timeline", &frame(&[&alice, "10"]));
	assert_eq!(field_ids(&body, "timeline"), Vec::<u64>::new());
}

#[test]
fn unfollow_removes_from_personal_timeline() {
	let s = Server::start();
	s.request("POST", "/api/signup", &frame(&["alice", "pw"]));
	s.request("POST", "/api/signup", &frame(&["bob", "pw"]));
	let (_, body) = s.request("POST", "/api/login", &frame(&["alice", "pw"]));
	let alice = field_string(&body, "session_token");
	let (_, body) = s.request("POST", "/api/login", &frame(&["bob", "pw"]));
	let bob = field_string(&body, "session_token");

	let (_, body) = s.request("POST", "/api/post-tweet", &frame(&[&alice, "from alice"]));
	let alice_pid = field_string(&body, "tweet_id");

	// bob follows alice: her post is on his personal timeline.
	assert_eq!(
		s.request("POST", "/api/follow-user", &frame(&[&bob, "alice"])),
		(200, String::new())
	);
	let (_, body) = s.request("POST", "/api/private-timeline", &frame(&[&bob, "10"]));
	assert_eq!(
		field_ids(&body, "timeline"),
		vec![alice_pid.parse::<u64>().unwrap()]
	);

	// bob unfollows alice: the post drops off the personal timeline.
	assert_eq!(
		s.request("POST", "/api/unfollow-user", &frame(&[&bob, "alice"])),
		(200, String::new())
	);
	let (_, body) = s.request("POST", "/api/private-timeline", &frame(&[&bob, "10"]));
	assert_eq!(field_ids(&body, "timeline"), Vec::<u64>::new());
}

#[test]
fn malformed_requests_are_bad_request() {
	let s = Server::start();
	s.request("POST", "/api/signup", &frame(&["alice", "pw"]));

	// Wrong line count for the endpoint.
	let (status, body) = s.request("POST", "/api/signup", &frame(&["alice"]));
	assert_eq!(status, 400);
	assert_eq!(field_string(&body, "error"), "bad_request");

	// Empty body.
	let (status, body) = s.request("POST", "/api/post-tweet", "");
	assert_eq!(status, 400);
	assert_eq!(field_string(&body, "error"), "bad_request");

	// Non-numeric session id.
	let (status, body) = s.request("POST", "/api/post-tweet", &frame(&["nope", "hi"]));
	assert_eq!(status, 400);
	assert_eq!(field_string(&body, "error"), "bad_request");

	// Non-numeric tweet id.
	let (status, body) = s.request("POST", "/api/get-tweet", &frame(&["1", "nope"]));
	assert_eq!(status, 400);
	assert_eq!(field_string(&body, "error"), "bad_request");
}

#[test]
fn reply_to_unreadable_parent_is_denied() {
	let s = Server::start();
	s.request("POST", "/api/signup", &frame(&["alice", "pw"]));
	s.request("POST", "/api/signup", &frame(&["bob", "pw"]));
	let (_, body) = s.request("POST", "/api/login", &frame(&["alice", "pw"]));
	let alice = field_string(&body, "session_token");
	let (_, body) = s.request("POST", "/api/login", &frame(&["bob", "pw"]));
	let bob = field_string(&body, "session_token");

	// A missing parent is denied (spec `failed-reply`).
	let (status, body) = s.request("POST", "/api/post-reply", &frame(&[&alice, "hi", "999"]));
	assert_eq!(status, 403);
	assert_eq!(field_string(&body, "error"), "access_denied");

	// A deleted parent is denied.
	let (_, body) = s.request("POST", "/api/post-tweet", &frame(&[&bob, "doomed"]));
	let pid = field_string(&body, "tweet_id");
	assert_eq!(
		s.request("POST", "/api/delete-tweet", &frame(&[&bob, &pid])),
		(200, String::new())
	);
	let (status, body) = s.request("POST", "/api/post-reply", &frame(&[&alice, "hi", &pid]));
	assert_eq!(status, 403);
	assert_eq!(field_string(&body, "error"), "access_denied");

	// A followers-only parent the session cannot read is denied; that case
	// cannot be created over HTTP (accounts default to `everyone`), so it is
	// covered by the property test `reply_denied_when_parent_unreadable`.
}

#[test]
fn replies_and_timelines_are_newest_first_and_truncated() {
	let s = Server::start();
	s.request("POST", "/api/signup", &frame(&["alice", "pw"]));
	let (_, body) = s.request("POST", "/api/login", &frame(&["alice", "pw"]));
	let alice = field_string(&body, "session_token");

	// A parent with two replies: the newer reply is listed first.
	let (_, body) = s.request("POST", "/api/post-tweet", &frame(&[&alice, "parent"]));
	let parent = field_string(&body, "tweet_id");
	let (_, body) = s.request(
		"POST",
		"/api/post-reply",
		&frame(&[&alice, "first", &parent]),
	);
	let r1 = field_string(&body, "tweet_id");
	let (_, body) = s.request(
		"POST",
		"/api/post-reply",
		&frame(&[&alice, "second", &parent]),
	);
	let r2 = field_string(&body, "tweet_id");

	let (_, body) = s.request("POST", "/api/get-tweet", &frame(&[&parent]));
	assert_eq!(
		field_ids(&body, "replies"),
		vec![r2.parse::<u64>().unwrap(), r1.parse::<u64>().unwrap()]
	);

	// The global timeline is newest-first and truncated to the requested n.
	let (_, body) = s.request("POST", "/api/global-timeline", &frame(&["1"]));
	assert_eq!(
		field_ids(&body, "timeline"),
		vec![r2.parse::<u64>().unwrap()]
	);
	let (_, body) = s.request("POST", "/api/global-timeline", &frame(&["10"]));
	assert_eq!(
		field_ids(&body, "timeline"),
		vec![
			r2.parse::<u64>().unwrap(),
			r1.parse::<u64>().unwrap(),
			parent.parse::<u64>().unwrap()
		]
	);
}

#[test]
fn spec_response_headers() {
	let s = Server::start();

	// `ok`: 200, Date, Content-Length: 0, empty body (spec `to-response ok`).
	let (status, headers, body) =
		s.request_headers("POST", "/api/signup", &frame(&["alice", "pw"]));
	assert_eq!(status, 200);
	assert_eq!(body, "");
	assert!(header(&headers, "date").is_some());
	assert_eq!(header(&headers, "content-length").as_deref(), Some("0"));

	// `session-token`: Date, Cache-Control: no-store, Content-Type.
	let (_, headers, _) = s.request_headers("POST", "/api/login", &frame(&["alice", "pw"]));
	assert!(header(&headers, "date").is_some());
	assert_eq!(
		header(&headers, "cache-control").as_deref(),
		Some("no-store")
	);
	assert_eq!(
		header(&headers, "content-type").as_deref(),
		Some("application/json")
	);

	// `tweet-id`: Date and Content-Type, but no Cache-Control.
	let (_, headers, _) = s.request_headers("POST", "/api/post-tweet", &frame(&["1", "hi"]));
	assert!(header(&headers, "date").is_some());
	assert_eq!(
		header(&headers, "content-type").as_deref(),
		Some("application/json")
	);
	assert!(header(&headers, "cache-control").is_none());

	// `timeline`: Cache-Control: no-store.
	let (_, headers, _) = s.request_headers("POST", "/api/global-timeline", &frame(&["10"]));
	assert_eq!(
		header(&headers, "cache-control").as_deref(),
		Some("no-store")
	);

	// Error responses carry Date and Content-Type.
	let (_, headers, _) = s.request_headers("POST", "/api/login", &frame(&["alice", "wrong"]));
	assert!(header(&headers, "date").is_some());
	assert_eq!(
		header(&headers, "content-type").as_deref(),
		Some("application/json")
	);
}

#[test]
fn repeated_reads_are_served_from_cache() {
	let s = Server::start();
	s.request("POST", "/api/signup", &frame(&["alice", "pw"]));
	let (_, body) = s.request("POST", "/api/login", &frame(&["alice", "pw"]));
	let token = field_string(&body, "session_token");
	let (_, body) = s.request("POST", "/api/post-tweet", &frame(&[&token, "hello"]));
	let tweet_id = field_string(&body, "tweet_id");

	// Writes clear the cache, so nothing is held before the first read.
	let (_, body) = s.request("GET", "/api/cache-stats", "");
	assert_eq!(field_number(&body, "entries"), 0);
	assert_eq!(field_number(&body, "hits"), 0);
	assert_eq!(field_number(&body, "misses"), 0);

	// The first read misses and caches the result.
	let (status, first) = s.request("POST", "/api/get-tweet", &frame(&[&tweet_id]));
	assert_eq!(status, 200);
	let (_, body) = s.request("GET", "/api/cache-stats", "");
	assert_eq!(field_number(&body, "misses"), 1);
	assert_eq!(field_number(&body, "entries"), 1);

	// The second identical read is served from RAM: a hit, same body.
	let (status, second) = s.request("POST", "/api/get-tweet", &frame(&[&tweet_id]));
	assert_eq!(status, 200);
	assert_eq!(first, second);
	let (_, body) = s.request("GET", "/api/cache-stats", "");
	assert_eq!(field_number(&body, "hits"), 1);
	assert_eq!(field_number(&body, "misses"), 1);
	assert_eq!(field_number(&body, "entries"), 1);

	// The count and time bounds are configured and reported.
	assert!(field_number(&body, "max_entries") > 0);
	assert!(field_number(&body, "ttl_ms") > 0);
}

#[test]
fn mutations_clear_the_cache() {
	let s = Server::start();
	s.request("POST", "/api/signup", &frame(&["alice", "pw"]));
	s.request("POST", "/api/signup", &frame(&["bob", "pw"]));
	let (_, body) = s.request("POST", "/api/login", &frame(&["alice", "pw"]));
	let alice = field_string(&body, "session_token");
	let (_, body) = s.request("POST", "/api/login", &frame(&["bob", "pw"]));
	let bob = field_string(&body, "session_token");
	let (_, body) = s.request("POST", "/api/post-tweet", &frame(&[&alice, "hello"]));
	let tweet_id = field_string(&body, "tweet_id");

	// Populate the cache: one miss, then one hit.
	s.request("POST", "/api/get-tweet", &frame(&[&tweet_id]));
	s.request("POST", "/api/get-tweet", &frame(&[&tweet_id]));
	let (_, body) = s.request("GET", "/api/cache-stats", "");
	assert_eq!(field_number(&body, "entries"), 1);
	assert_eq!(field_number(&body, "hits"), 1);

	// A write (bob likes the post) goes to the database before it is served
	// and clears the cache: the cached view must not survive it.
	assert_eq!(
		s.request("POST", "/api/like-tweet", &frame(&[&bob, &tweet_id])),
		(200, String::new())
	);
	let (_, body) = s.request("GET", "/api/cache-stats", "");
	assert_eq!(field_number(&body, "entries"), 0);

	// The next read recomputes and sees the like — no stale cached view.
	let (_, body) = s.request("POST", "/api/get-tweet", &frame(&[&tweet_id]));
	assert_eq!(field_number(&body, "likes"), 1);
	let (_, body) = s.request("GET", "/api/cache-stats", "");
	assert_eq!(field_number(&body, "entries"), 1);
}

#[test]
fn cached_views_respect_live_permissions() {
	// Seed a followers-only post by alice; bob follows her, carol does not.
	// Sessions: 1 is bob's, 2 is carol's.
	let db_path = unique_db_path();
	{
		let mut conn = store::open(&db_path).expect("open seed db");
		let mut w = World::default();
		for name in ["alice", "bob", "carol"] {
			w.accounts.insert(
				name.to_string(),
				Account {
					password: "pw".to_string(),
					default_visibility: Visibility::Everyone,
				},
			);
		}
		w.posts.insert(
			1,
			Post {
				author: "alice".to_string(),
				text: "secret".to_string(),
				visibility: Visibility::FollowersOnly,
				status: PostStatus::Live,
				likes: vec![],
				parent: None,
			},
		);
		w.follows.insert(("bob".to_string(), "alice".to_string()));
		w.sessions
			.insert(1, SessionStatus::Active("bob".to_string()));
		w.sessions
			.insert(2, SessionStatus::Active("carol".to_string()));
		w.next_post_id = 2;
		w.next_session_id = 3;
		store::save_delta(&World::default(), &w, &mut conn).expect("save seed world");
	}

	let s = Server::start_with_db(db_path);
	// bob can read the post; his first read misses and caches it.
	let (status, first) = s.request("POST", "/api/get-tweet", &frame(&["1", "1"]));
	assert_eq!(status, 200);
	assert_eq!(field_string(&first, "text"), "secret");
	// The second read is served from the cache.
	let (status, second) = s.request("POST", "/api/get-tweet", &frame(&["1", "1"]));
	assert_eq!(status, 200);
	assert_eq!(first, second);
	let (_, body) = s.request("GET", "/api/cache-stats", "");
	assert_eq!(field_number(&body, "hits"), 1);
	assert_eq!(field_number(&body, "misses"), 1);

	// carol cannot read the post: the permission check runs against the live
	// world, so the cached view is never served to her, and her denied reads
	// are not cached either.
	let (status, body) = s.request("POST", "/api/get-tweet", &frame(&["2", "1"]));
	assert_eq!(status, 403);
	assert_eq!(field_string(&body, "error"), "access_denied");
	let (_, body) = s.request("GET", "/api/cache-stats", "");
	assert_eq!(field_number(&body, "hits"), 1);
	assert_eq!(field_number(&body, "misses"), 1);
	assert_eq!(field_number(&body, "entries"), 1);
}
