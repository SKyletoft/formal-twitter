//! Network integration tests.  Each test spawns the real binary and talks to
//! it over a TCP socket, exactly like the frontends do.

use std::io::{Read, Write};
use std::net::{TcpListener, TcpStream};
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::thread;
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use diesel::Connection;
use diesel::RunQueryDsl;
use diesel::connection::SimpleConnection;
use diesel::sql_types::Text;
use diesel::sqlite::SqliteConnection;
use serde_json::Value;

static DB_COUNTER: AtomicU64 = AtomicU64::new(0);

fn temp_db_path(tag: &str) -> PathBuf {
	let nanos = SystemTime::now()
		.duration_since(UNIX_EPOCH)
		.unwrap()
		.as_nanos();
	let serial = DB_COUNTER.fetch_add(1, Ordering::SeqCst);
	let mut path = std::env::temp_dir();
	path.push(format!(
		"formal-twitter-test-{tag}-{}-{nanos}-{serial}.db",
		std::process::id()
	));
	path
}

fn remove_db_files(path: &Path) {
	let _ = std::fs::remove_file(path);
	if let Some(name) = path.file_name().and_then(|name| name.to_str()) {
		let base = path.with_file_name(name);
		for suffix in ["-wal", "-shm", "-journal"] {
			let mut extra = base.clone().into_os_string();
			extra.push(suffix);
			let _ = std::fs::remove_file(PathBuf::from(extra));
		}
	}
}

struct Server {
	child: Child,
	port: u16,
}

impl Server {
	fn start(db_path: &Path) -> Self {
		let listener = TcpListener::bind(("127.0.0.1", 0)).expect("bind ephemeral port");
		let port = listener.local_addr().expect("local address").port();
		drop(listener);

		let child = Command::new(env!("CARGO_BIN_EXE_formal-twitter"))
			.env("ROCKET_ADDRESS", "127.0.0.1")
			.env("ROCKET_PORT", port.to_string())
			.env("FORMAL_TWITTER_DB", db_path)
			.stdin(Stdio::null())
			.stdout(Stdio::null())
			.stderr(Stdio::null())
			.spawn()
			.expect("spawn formal-twitter");
		let mut server = Self { child, port };
		server.wait_until_ready();
		server
	}

	fn wait_until_ready(&mut self) {
		let deadline = Instant::now() + Duration::from_secs(20);
		loop {
			if try_health(self.port) {
				return;
			}
			if let Some(status) = self.child.try_wait().expect("try_wait") {
				panic!("formal-twitter exited before becoming ready: {status}");
			}
			if Instant::now() >= deadline {
				let _ = self.child.kill();
				let _ = self.child.wait();
				panic!("timed out waiting for formal-twitter on port {}", self.port);
			}
			thread::sleep(Duration::from_millis(25));
		}
	}

	fn port(&self) -> u16 {
		self.port
	}
}

impl Drop for Server {
	fn drop(&mut self) {
		let _ = self.child.kill();
		let _ = self.child.wait();
	}
}

fn try_health(port: u16) -> bool {
	let Ok(mut stream) = TcpStream::connect(("127.0.0.1", port)) else {
		return false;
	};
	if stream
		.set_read_timeout(Some(Duration::from_millis(500)))
		.is_err()
	{
		return false;
	}
	let request = "GET /health HTTP/1.1\r\nHost: 127.0.0.1\r\nConnection: close\r\n\r\n";
	if stream.write_all(request.as_bytes()).is_err() {
		return false;
	}
	let mut raw = Vec::new();
	if stream.read_to_end(&mut raw).is_err() {
		return false;
	}
	let text = String::from_utf8_lossy(&raw);
	text.starts_with("HTTP/1.1 200") && text.ends_with("ok")
}

#[derive(Debug)]
struct Reply {
	status: u16,
	headers: Vec<(String, String)>,
	body: Vec<u8>,
}

impl Reply {
	fn header(&self, name: &str) -> Option<&str> {
		self.headers
			.iter()
			.find(|(key, _)| key == name)
			.map(|(_, value)| value.as_str())
	}

	fn text(&self) -> String {
		String::from_utf8_lossy(&self.body).into_owned()
	}

	fn json(&self) -> Value {
		serde_json::from_slice(&self.body)
			.unwrap_or_else(|error| panic!("invalid JSON body {:?}: {error}", self.text()))
	}

	fn assert_ok_empty(&self) {
		assert_eq!(self.status, 200, "body: {}", self.text());
		assert!(self.body.is_empty(), "body: {:?}", self.text());
		assert_eq!(self.header("content-length"), Some("0"));
	}

	fn assert_error(&self, status: u16, error: &str) {
		assert_eq!(self.status, status, "body: {}", self.text());
		assert_eq!(self.json()["error"], error);
		assert_eq!(self.header("content-type"), Some("application/json"));
	}
}

fn http_request(
	port: u16,
	method: &str,
	path: &str,
	body: Option<&[u8]>,
	content_type: Option<&str>,
) -> Reply {
	let mut stream = TcpStream::connect(("127.0.0.1", port))
		.unwrap_or_else(|error| panic!("connect to port {port}: {error}"));
	stream
		.set_read_timeout(Some(Duration::from_secs(10)))
		.expect("set read timeout");
	stream
		.set_write_timeout(Some(Duration::from_secs(10)))
		.expect("set write timeout");

	let mut head = format!("{method} {path} HTTP/1.1\r\nHost: 127.0.0.1\r\nConnection: close\r\n");
	if let Some(content_type) = content_type {
		head.push_str(&format!("Content-Type: {content_type}\r\n"));
	}
	let payload = body.unwrap_or(&[]);
	head.push_str(&format!("Content-Length: {}\r\n\r\n", payload.len()));

	stream.write_all(head.as_bytes()).expect("write headers");
	if !payload.is_empty() {
		stream.write_all(payload).expect("write body");
	}
	stream.flush().expect("flush request");

	let mut raw = Vec::new();
	stream.read_to_end(&mut raw).expect("read response");
	let split = raw
		.windows(4)
		.position(|window| window == b"\r\n\r\n")
		.unwrap_or_else(|| {
			panic!(
				"malformed HTTP response: {:?}",
				String::from_utf8_lossy(&raw)
			)
		});
	let head = String::from_utf8_lossy(&raw[..split]);
	let body_bytes = &raw[split + 4..];
	let mut lines = head.split("\r\n");
	let status_line = lines.next().expect("status line");
	let status: u16 = status_line
		.split_whitespace()
		.nth(1)
		.unwrap_or_else(|| panic!("bad status line: {status_line}"))
		.parse()
		.expect("numeric status");
	let headers: Vec<(String, String)> = lines
		.filter_map(|line| {
			line.split_once(':')
				.map(|(key, value)| (key.trim().to_ascii_lowercase(), value.trim().to_owned()))
		})
		.collect();

	let chunked = headers.iter().any(|(key, value)| {
		key == "transfer-encoding" && value.to_ascii_lowercase().contains("chunked")
	});
	let body = if chunked {
		decode_chunked(body_bytes)
	} else {
		let content_length = headers
			.iter()
			.find(|(key, _)| key == "content-length")
			.and_then(|(_, value)| value.parse::<usize>().ok());
		if let Some(length) = content_length {
			assert_eq!(
				length,
				body_bytes.len(),
				"Content-Length disagrees with bytes received for {path}"
			);
		}
		body_bytes.to_vec()
	};
	Reply {
		status,
		headers,
		body,
	}
}

fn decode_chunked(mut data: &[u8]) -> Vec<u8> {
	let mut out = Vec::new();
	loop {
		let Some(line_end) = data.windows(2).position(|window| window == b"\r\n") else {
			break;
		};
		let size_text = String::from_utf8_lossy(&data[..line_end]);
		let size = usize::from_str_radix(size_text.trim(), 16).unwrap_or(0);
		data = &data[line_end + 2..];
		if size == 0 {
			break;
		}
		out.extend_from_slice(&data[..size]);
		data = &data[size + 2..];
	}
	out
}

fn api(port: u16, endpoint: &str, fields: &[&str]) -> Reply {
	let body = format!("{}\r\n", fields.join("\r\n"));
	http_request(
		port,
		"POST",
		&format!("/api/{endpoint}"),
		Some(body.as_bytes()),
		Some("text/plain; charset=utf-8"),
	)
}

fn api_raw(port: u16, endpoint: &str, body: &str) -> Reply {
	http_request(
		port,
		"POST",
		&format!("/api/{endpoint}"),
		Some(body.as_bytes()),
		Some("text/plain; charset=utf-8"),
	)
}

fn get(port: u16, path: &str) -> Reply {
	http_request(port, "GET", path, None, None)
}

fn signup_login(port: u16, username: &str, password: &str) -> u64 {
	let signup = api(port, "signup", &[username, password]);
	signup.assert_ok_empty();
	let login = api(port, "login", &[username, password]);
	assert_eq!(login.status, 200, "login failed: {}", login.text());
	assert_eq!(login.header("cache-control"), Some("no-store"));
	assert_eq!(login.header("content-type"), Some("application/json"));
	assert!(login.header("date").is_some());
	login.json()["session_token"]
		.as_str()
		.expect("session_token string")
		.parse()
		.expect("numeric session_token")
}

fn tweet_id(reply: &Reply) -> u64 {
	assert_eq!(reply.status, 200, "post failed: {}", reply.text());
	reply.json()["tweet_id"]
		.as_str()
		.expect("tweet_id string")
		.parse()
		.expect("numeric tweet_id")
}

fn timeline(reply: &Reply) -> Vec<u64> {
	assert_eq!(reply.status, 200, "timeline failed: {}", reply.text());
	reply.json()["timeline"]
		.as_array()
		.expect("timeline array")
		.iter()
		.map(|value| value.as_u64().expect("timeline id is a number"))
		.collect()
}

fn tweet_replies(reply: &Reply) -> Vec<u64> {
	reply.json()["replies"]
		.as_array()
		.expect("replies array")
		.iter()
		.map(|value| value.as_u64().expect("reply id is a number"))
		.collect()
}

fn tweet_likes(reply: &Reply) -> u64 {
	reply.json()["likes"].as_u64().expect("likes number")
}

fn seed_followers_only_account(path: &Path, username: &str, password: &str) {
	drop(formal_twitter::store::Store::open(path.to_str().unwrap()).expect("create schema"));
	let mut conn = SqliteConnection::establish(path.to_str().unwrap()).expect("open sqlite");
	diesel::sql_query(
		"INSERT INTO accounts (username, password, default_visibility) VALUES (?, ?, ?)",
	)
	.bind::<Text, _>(username)
	.bind::<Text, _>(password)
	.bind::<Text, _>("followers-only")
	.execute(&mut conn)
	.expect("insert followers-only account");
}

#[test]
fn auth_flow_and_session_lifecycle() {
	let db = temp_db_path("auth");
	let server = Server::start(&db);
	let port = server.port();

	let signup = api(port, "signup", &["alice", "pw"]);
	signup.assert_ok_empty();
	assert!(signup.header("date").is_some());
	assert!(signup.header("content-type").is_none());

	let duplicate = api(port, "signup", &["alice", "other"]);
	duplicate.assert_error(400, "signup_failed");

	let unknown = api(port, "login", &["nobody", "pw"]);
	unknown.assert_error(401, "login_failed");

	let wrong = api(port, "login", &["alice", "wrong"]);
	wrong.assert_error(401, "login_failed");

	let first = api(port, "login", &["alice", "pw"]);
	assert_eq!(first.status, 200);
	assert_eq!(first.json()["session_token"], Value::String("1".to_owned()));
	assert_eq!(first.header("cache-control"), Some("no-store"));
	assert_eq!(first.json().as_object().unwrap().len(), 1);

	let second = api(port, "login", &["alice", "pw"]);
	assert_eq!(
		second.json()["session_token"],
		Value::String("2".to_owned())
	);

	let logout = api(port, "logout", &["1"]);
	logout.assert_ok_empty();

	api(port, "private-timeline", &["1", "10"]).assert_error(401, "session_expired");
	api(port, "post-tweet", &["1", "hello"]).assert_error(401, "session_expired");
	api(port, "logout", &["1"]).assert_error(401, "session_expired");
	api(port, "logout", &["999"]).assert_error(401, "session_expired");
	timeline(&api(port, "private-timeline", &["2", "10"]));

	// A fresh login allocates a fresh session id, never reusing revoked id 1.
	let third = api(port, "login", &["alice", "pw"]);
	assert_eq!(third.json()["session_token"], Value::String("3".to_owned()));
	timeline(&api(port, "private-timeline", &["3", "10"]));

	// Signup does not create a session; bob can log in afterwards.
	api(port, "signup", &["bob", "pw"]).assert_ok_empty();
	let bob_login = api(port, "login", &["bob", "pw"]);
	assert_eq!(
		bob_login.json()["session_token"],
		Value::String("4".to_owned())
	);

	drop(server);
	remove_db_files(&db);
}

#[test]
fn tweets_timelines_and_following() {
	let db = temp_db_path("timelines");
	let server = Server::start(&db);
	let port = server.port();

	let alice = signup_login(port, "alice", "pw");
	let bob = signup_login(port, "bob", "pw");

	let posted = api(port, "post-tweet", &[&alice.to_string(), "first"]);
	assert_eq!(posted.header("content-type"), Some("application/json"));
	assert!(posted.header("cache-control").is_none());
	assert_eq!(posted.json()["tweet_id"], Value::String("1".to_owned()));
	let second = api(port, "post-tweet", &[&bob.to_string(), "second"]);
	assert_eq!(tweet_id(&second), 2);

	let anonymous = api(port, "get-tweet", &["1"]);
	assert_eq!(anonymous.status, 200);
	assert_eq!(anonymous.header("cache-control"), Some("no-store"));
	let json = anonymous.json();
	assert_eq!(json["username"], "alice");
	assert_eq!(json["text"], "first");
	assert_eq!(json["likes"], 0);
	assert_eq!(json["replies"].as_array().unwrap().len(), 0);

	let authenticated = api(port, "get-tweet", &[&bob.to_string(), "1"]);
	assert_eq!(authenticated.status, 200);
	assert_eq!(authenticated.json()["text"], "first");

	api(port, "get-tweet", &["999"]).assert_error(401, "session_expired");
	api(port, "get-tweet", &[&bob.to_string(), "999"]).assert_error(403, "access_denied");

	assert_eq!(timeline(&api(port, "global-timeline", &["10"])), vec![2, 1]);
	assert_eq!(
		timeline(&api(port, "global-timeline", &[&alice.to_string(), "1"])),
		vec![2]
	);
	assert_eq!(
		timeline(&api(port, "global-timeline", &[&alice.to_string(), "0"])),
		Vec::<u64>::new()
	);
	assert_eq!(
		timeline(&api(port, "global-timeline", &["0"])),
		Vec::<u64>::new()
	);

	// Without following anyone, the personal timeline is empty (the spec
	// filters by followed authors, not by own authorship).
	assert!(timeline(&api(port, "private-timeline", &[&alice.to_string(), "10"])).is_empty());

	api(port, "follow-user", &[&alice.to_string(), "bob"]).assert_ok_empty();
	assert_eq!(
		timeline(&api(port, "private-timeline", &[&alice.to_string(), "10"])),
		vec![2]
	);

	api(port, "follow-user", &[&alice.to_string(), "alice"]).assert_ok_empty();
	assert_eq!(
		timeline(&api(port, "private-timeline", &[&alice.to_string(), "10"])),
		vec![2, 1]
	);

	api(port, "unfollow-user", &[&alice.to_string(), "bob"]).assert_ok_empty();
	assert_eq!(
		timeline(&api(port, "private-timeline", &[&alice.to_string(), "10"])),
		vec![1]
	);

	api(port, "unfollow-user", &[&alice.to_string(), "alice"]).assert_ok_empty();
	assert!(timeline(&api(port, "private-timeline", &[&alice.to_string(), "10"])).is_empty());

	// Following a nonexistent account is allowed by the spec.
	api(port, "follow-user", &[&alice.to_string(), "nobody"]).assert_ok_empty();
	assert!(timeline(&api(port, "private-timeline", &[&alice.to_string(), "10"])).is_empty());

	api(port, "follow-user", &["999", "bob"]).assert_error(401, "session_expired");
	api(port, "unfollow-user", &["999", "bob"]).assert_error(401, "session_expired");
	api(port, "global-timeline", &["999", "10"]).assert_error(401, "session_expired");

	drop(server);
	remove_db_files(&db);
}

#[test]
fn replies_likes_and_deletes() {
	let db = temp_db_path("actions");
	let server = Server::start(&db);
	let port = server.port();

	let alice = signup_login(port, "alice", "pw");
	let bob = signup_login(port, "bob", "pw");
	let alice_t = alice.to_string();
	let bob_t = bob.to_string();

	let parent = api(port, "post-tweet", &[&alice_t, "parent"]);
	assert_eq!(tweet_id(&parent), 1);

	let reply = api(port, "post-reply", &[&bob_t, "reply", "1"]);
	assert_eq!(tweet_id(&reply), 2);
	let nested = api(port, "post-reply", &[&bob_t, "nested", "2"]);
	assert_eq!(tweet_id(&nested), 3);

	let parent_view = api(port, "get-tweet", &["1"]);
	assert_eq!(tweet_replies(&parent_view), vec![2]);
	let reply_view = api(port, "get-tweet", &["2"]);
	assert_eq!(reply_view.json()["username"], "bob");
	assert_eq!(reply_view.json()["text"], "reply");
	assert_eq!(tweet_replies(&reply_view), vec![3]);
	let nested_view = api(port, "get-tweet", &["3"]);
	assert_eq!(nested_view.json()["text"], "nested");
	assert!(tweet_replies(&nested_view).is_empty());

	api(port, "post-reply", &[&bob_t, "orphan", "999"]).assert_error(403, "access_denied");
	api(port, "post-reply", &["999", "orphan", "1"]).assert_error(401, "session_expired");

	api(port, "like-tweet", &[&bob_t, "1"]).assert_ok_empty();
	assert_eq!(tweet_likes(&api(port, "get-tweet", &["1"])), 1);
	api(port, "like-tweet", &[&bob_t, "1"]).assert_ok_empty();
	assert_eq!(tweet_likes(&api(port, "get-tweet", &["1"])), 1);
	api(port, "like-tweet", &[&alice_t, "1"]).assert_ok_empty();
	assert_eq!(tweet_likes(&api(port, "get-tweet", &["1"])), 2);
	api(port, "unlike-tweet", &[&alice_t, "1"]).assert_ok_empty();
	assert_eq!(tweet_likes(&api(port, "get-tweet", &["1"])), 1);
	api(port, "unlike-tweet", &[&alice_t, "1"]).assert_ok_empty();
	assert_eq!(tweet_likes(&api(port, "get-tweet", &["1"])), 1);
	api(port, "unlike-tweet", &[&bob_t, "1"]).assert_ok_empty();
	assert_eq!(tweet_likes(&api(port, "get-tweet", &["1"])), 0);
	api(port, "unlike-tweet", &[&bob_t, "1"]).assert_ok_empty();
	assert_eq!(tweet_likes(&api(port, "get-tweet", &["1"])), 0);

	api(port, "like-tweet", &[&bob_t, "999"]).assert_error(403, "access_denied");
	api(port, "unlike-tweet", &[&bob_t, "999"]).assert_error(403, "access_denied");
	api(port, "like-tweet", &["999", "1"]).assert_error(401, "session_expired");

	// Bob may not delete Alice's post.
	api(port, "delete-tweet", &[&bob_t, "1"]).assert_error(403, "access_denied");
	assert_eq!(api(port, "get-tweet", &["1"]).status, 200);

	api(port, "delete-tweet", &[&alice_t, "1"]).assert_ok_empty();
	api(port, "get-tweet", &["1"]).assert_error(401, "session_expired");
	api(port, "get-tweet", &[&bob_t, "1"]).assert_error(403, "access_denied");
	api(port, "like-tweet", &[&bob_t, "1"]).assert_error(403, "access_denied");
	api(port, "post-reply", &[&bob_t, "late", "1"]).assert_error(403, "access_denied");
	api(port, "delete-tweet", &[&bob_t, "1"]).assert_error(403, "access_denied");

	// Replying to a deleted parent is denied; the earlier public replies stay
	// readable.
	assert_eq!(api(port, "get-tweet", &["2"]).status, 200);
	assert_eq!(timeline(&api(port, "global-timeline", &["10"])), vec![3, 2]);

	// Deleting one's own already-deleted post is still a success per spec.
	api(port, "delete-tweet", &[&alice_t, "1"]).assert_ok_empty();
	api(port, "delete-tweet", &[&alice_t, "999"]).assert_error(403, "access_denied");
	api(port, "delete-tweet", &["999", "2"]).assert_error(401, "session_expired");

	drop(server);
	remove_db_files(&db);
}

#[test]
fn followers_only_visibility() {
	let db = temp_db_path("visibility");
	seed_followers_only_account(&db, "carol", "pw");
	let server = Server::start(&db);
	let port = server.port();

	let carol_login = api(port, "login", &["carol", "pw"]);
	assert_eq!(carol_login.status, 200);
	let carol = carol_login.json()["session_token"]
		.as_str()
		.unwrap()
		.to_owned();
	let bob = signup_login(port, "bob", "pw").to_string();

	let secret = api(port, "post-tweet", &[&carol, "secret"]);
	assert_eq!(tweet_id(&secret), 1);

	api(port, "get-tweet", &["1"]).assert_error(401, "session_expired");
	api(port, "get-tweet", &[&carol, "1"]).assert_error(403, "access_denied");
	api(port, "get-tweet", &[&bob, "1"]).assert_error(403, "access_denied");
	assert!(timeline(&api(port, "global-timeline", &["10"])).is_empty());
	assert!(timeline(&api(port, "global-timeline", &[&bob, "10"])).is_empty());
	assert!(timeline(&api(port, "global-timeline", &[&carol, "10"])).is_empty());

	api(port, "follow-user", &[&carol, "carol"]).assert_ok_empty();
	let own = api(port, "get-tweet", &[&carol, "1"]);
	assert_eq!(own.status, 200);
	assert_eq!(own.json()["text"], "secret");
	assert_eq!(
		timeline(&api(port, "global-timeline", &[&carol, "10"])),
		vec![1]
	);
	assert_eq!(
		timeline(&api(port, "private-timeline", &[&carol, "10"])),
		vec![1]
	);

	api(port, "follow-user", &[&bob, "carol"]).assert_ok_empty();
	assert_eq!(api(port, "get-tweet", &[&bob, "1"]).status, 200);
	assert_eq!(
		timeline(&api(port, "global-timeline", &[&bob, "10"])),
		vec![1]
	);
	assert_eq!(
		timeline(&api(port, "private-timeline", &[&bob, "10"])),
		vec![1]
	);

	// A reply to a followers-only post is itself followers-only, even though
	// Bob's account defaults to everyone.
	let reply = api(port, "post-reply", &[&bob, "reply to secret", "1"]);
	assert_eq!(tweet_id(&reply), 2);
	api(port, "get-tweet", &["2"]).assert_error(401, "session_expired");
	api(port, "get-tweet", &[&bob, "2"]).assert_error(403, "access_denied");
	api(port, "get-tweet", &[&carol, "2"]).assert_error(403, "access_denied");

	api(port, "follow-user", &[&bob, "bob"]).assert_ok_empty();
	assert_eq!(api(port, "get-tweet", &[&bob, "2"]).status, 200);

	api(port, "follow-user", &[&carol, "bob"]).assert_ok_empty();
	assert_eq!(api(port, "get-tweet", &[&carol, "2"]).status, 200);
	assert_eq!(
		timeline(&api(port, "private-timeline", &[&carol, "10"])),
		vec![2, 1]
	);

	drop(server);
	remove_db_files(&db);
}

#[test]
fn reentrant_database_and_restart() {
	let db = temp_db_path("restart");
	{
		let server = Server::start(&db);
		let port = server.port();
		let alice = signup_login(port, "alice", "pw");
		let bob = signup_login(port, "bob", "pw");
		let alice_t = alice.to_string();
		let bob_t = bob.to_string();

		assert_eq!(
			tweet_id(&api(port, "post-tweet", &[&alice_t, "persisted"])),
			1
		);
		assert_eq!(
			tweet_id(&api(port, "post-reply", &[&bob_t, "persisted reply", "1"])),
			2
		);
		api(port, "like-tweet", &[&bob_t, "1"]).assert_ok_empty();
		api(port, "follow-user", &[&alice_t, "bob"]).assert_ok_empty();
	}

	{
		let server = Server::start(&db);
		let port = server.port();

		// Sessions persisted across the restart: alice's token is still 1.
		let persisted = api(port, "get-tweet", &["1", "1"]);
		assert_eq!(persisted.status, 200);

		let parent = api(port, "get-tweet", &["1"]);
		assert_eq!(parent.json()["text"], "persisted");
		assert_eq!(tweet_likes(&parent), 1);
		assert_eq!(tweet_replies(&parent), vec![2]);
		let reply = api(port, "get-tweet", &["2"]);
		assert_eq!(reply.json()["username"], "bob");
		assert_eq!(reply.json()["text"], "persisted reply");

		api(port, "signup", &["alice", "different"]).assert_error(400, "signup_failed");
		let login = api(port, "login", &["alice", "pw"]);
		assert_eq!(login.status, 200);
		assert_eq!(login.json()["session_token"], Value::String("3".to_owned()));

		// The persisted session tokens 1 (alice) and 2 (bob) still work.
		assert_eq!(
			tweet_id(&api(port, "post-tweet", &["1", "after restart"])),
			3
		);
		assert_eq!(
			timeline(&api(port, "global-timeline", &["10"])),
			vec![3, 2, 1]
		);
		assert_eq!(
			timeline(&api(port, "private-timeline", &["1", "10"])),
			vec![2]
		);
		assert_eq!(
			timeline(&api(port, "private-timeline", &["2", "10"])),
			Vec::<u64>::new()
		);

		api(port, "logout", &["1"]).assert_ok_empty();
		api(port, "private-timeline", &["1", "10"]).assert_error(401, "session_expired");
		timeline(&api(port, "private-timeline", &["2", "10"]));
	}

	{
		// A second restart also sees the logout and the new post.
		let server = Server::start(&db);
		let port = server.port();
		api(port, "private-timeline", &["1", "10"]).assert_error(401, "session_expired");
		assert_eq!(
			timeline(&api(port, "global-timeline", &["10"])),
			vec![3, 2, 1]
		);
		let login = api(port, "login", &["alice", "pw"]);
		assert_eq!(login.json()["session_token"], Value::String("4".to_owned()));
	}

	remove_db_files(&db);
}

#[test]
fn frontend_static_files() {
	let db = temp_db_path("frontend");
	let server = Server::start(&db);
	let port = server.port();
	let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../frontend");

	let index = get(port, "/");
	assert_eq!(index.status, 200);
	assert_eq!(
		index.header("content-type"),
		Some("text/html; charset=utf-8")
	);
	assert_eq!(
		index.text(),
		std::fs::read_to_string(root.join("modern/index.html")).unwrap()
	);

	let css = get(port, "/style.css");
	assert_eq!(css.status, 200);
	assert_eq!(css.header("content-type"), Some("text/css; charset=utf-8"));
	assert_eq!(
		css.text(),
		std::fs::read_to_string(root.join("modern/style.css")).unwrap()
	);

	let js = get(port, "/app.js");
	assert_eq!(js.status, 200);
	assert!(js.header("content-type").unwrap().contains("javascript"));
	assert_eq!(
		js.text(),
		std::fs::read_to_string(root.join("modern/app.js")).unwrap()
	);

	let classic = get(port, "/classic");
	assert_eq!(classic.status, 200);
	assert_eq!(
		classic.header("content-type"),
		Some("text/html; charset=utf-8")
	);
	assert_eq!(
		classic.text(),
		std::fs::read_to_string(root.join("classic/index.html")).unwrap()
	);

	let classic_slash = get(port, "/classic/");
	assert_eq!(classic_slash.status, 200);
	assert_eq!(classic_slash.text(), classic.text());

	let classic_index = get(port, "/classic/index.html");
	assert_eq!(classic_index.status, 200);
	assert_eq!(classic_index.text(), classic.text());

	let classic_css = get(port, "/classic/style.css");
	assert_eq!(classic_css.status, 200);
	assert_eq!(
		classic_css.text(),
		std::fs::read_to_string(root.join("classic/style.css")).unwrap()
	);

	let classic_js = get(port, "/classic/app.js");
	assert_eq!(classic_js.status, 200);
	assert_eq!(
		classic_js.text(),
		std::fs::read_to_string(root.join("classic/app.js")).unwrap()
	);

	let classic_missing = get(port, "/classic/nope.txt");
	assert_eq!(classic_missing.status, 404);

	let health = get(port, "/health");
	assert_eq!(health.status, 200);
	assert_eq!(health.text(), "ok");

	let missing = get(port, "/does-not-exist");
	assert_eq!(missing.status, 404);

	drop(server);
	remove_db_files(&db);
}

#[test]
fn malformed_requests_and_json_escaping() {
	let db = temp_db_path("wire");
	let server = Server::start(&db);
	let port = server.port();

	// Unknown endpoint and malformed bodies are rejected without crashing.
	api_raw(port, "no-such-endpoint", "x\r\n").assert_error(400, "bad_request");
	api_raw(port, "login", "only-one-field\r\n").assert_error(400, "bad_request");
	api_raw(port, "logout", "not-a-number\r\n").assert_error(400, "bad_request");
	api_raw(port, "post-tweet", "\r\n").assert_error(400, "bad_request");
	api_raw(port, "get-tweet", "1\r\n2\r\n3\r\n").assert_error(400, "bad_request");

	let username = "user\"name\\with\tchars";
	let token = signup_login(port, username, "pw").to_string();

	let text = "quote \" slash \\ unicode \u{2713} \u{1F600} and\r\nsecond line";
	let reply = api_raw(port, "post-tweet", &format!("{token}\r\n{text}\r\n"));
	assert_eq!(tweet_id(&reply), 1);

	let fetched = api(port, "get-tweet", &["1"]);
	assert_eq!(fetched.status, 200);
	let json = fetched.json();
	assert_eq!(json["username"], username);
	assert_eq!(json["text"], text);
	assert_eq!(json["likes"], 0);
	assert_eq!(json["replies"].as_array().unwrap().len(), 0);
	assert_eq!(
		fetched
			.header("content-length")
			.unwrap()
			.parse::<usize>()
			.unwrap(),
		fetched.body.len()
	);

	drop(server);
	remove_db_files(&db);
}

#[test]
fn starting_with_an_existing_schema_and_seed_data() {
	let db = temp_db_path("existing");
	// Simulate a database created by an older run: schema plus rows.
	seed_followers_only_account(&db, "legacy", "secret");
	{
		let mut conn = SqliteConnection::establish(db.to_str().unwrap()).unwrap();
		conn.batch_execute(
			"INSERT INTO follows (follower, followee) VALUES ('legacy', 'legacy');\
			 INSERT INTO posts (author, text, visibility, status, parent_id) \
			 VALUES ('legacy', 'old tweet', 'followers-only', 'live', NULL);",
		)
		.unwrap();
	}
	let server = Server::start(&db);
	let port = server.port();

	let login = api(port, "login", &["legacy", "secret"]);
	assert_eq!(login.status, 200);
	let token = login.json()["session_token"].as_str().unwrap().to_owned();
	let existing = api(port, "get-tweet", &[&token, "1"]);
	assert_eq!(existing.status, 200);
	assert_eq!(existing.json()["text"], "old tweet");
	assert_eq!(
		timeline(&api(port, "private-timeline", &[&token, "10"])),
		vec![1]
	);

	// New posts continue after existing ids and appear first.
	let posted = api(port, "post-tweet", &[&token, "new tweet"]);
	assert_eq!(tweet_id(&posted), 2);
	assert_eq!(
		timeline(&api(port, "private-timeline", &[&token, "10"])),
		vec![2, 1]
	);

	drop(server);
	remove_db_files(&db);
}
