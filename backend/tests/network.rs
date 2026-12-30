//! Network integration tests.  Each test spawns the real binary and talks to
//! it over a TCP socket, exactly like the frontends do.

use std::collections::BTreeSet;
use std::fs::File;
use std::io::{Read, Write};
use std::net::TcpStream;
use std::ops::Deref;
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

static TEMP_COUNTER: AtomicU64 = AtomicU64::new(0);

fn temp_path(tag: &str, extension: &str) -> PathBuf {
	let nanos = SystemTime::now()
		.duration_since(UNIX_EPOCH)
		.expect("time after epoch")
		.as_nanos();
	let serial = TEMP_COUNTER.fetch_add(1, Ordering::SeqCst);
	let mut path = std::env::temp_dir();
	path.push(format!(
		"formal-twitter-test-{tag}-{}-{nanos}-{serial}.{extension}",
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

/// Temp database cleaned up on both success and panic paths.
struct TempDb {
	path: PathBuf,
}

impl TempDb {
	fn new(tag: &str) -> Self {
		Self {
			path: temp_path(tag, "db"),
		}
	}
}

impl Deref for TempDb {
	type Target = Path;

	fn deref(&self) -> &Path {
		&self.path
	}
}

impl Drop for TempDb {
	fn drop(&mut self) {
		remove_db_files(&self.path);
	}
}

/// Temp directory cleaned up on both success and panic paths.
struct TempDir {
	path: PathBuf,
}

impl TempDir {
	fn new(tag: &str) -> Self {
		let path = temp_path(tag, "dir");
		std::fs::create_dir_all(&path).expect("create temp dir");
		Self { path }
	}

	fn path(&self) -> &Path {
		&self.path
	}
}

impl Deref for TempDir {
	type Target = Path;

	fn deref(&self) -> &Path {
		&self.path
	}
}

impl Drop for TempDir {
	fn drop(&mut self) {
		let _ = std::fs::remove_dir_all(&self.path);
	}
}

struct Server {
	child: Child,
	port: u16,
	port_file: PathBuf,
	log_file: PathBuf,
}

impl Server {
	fn start(db_path: &Path) -> Self {
		Self::start_with_env(db_path, &[])
	}

	fn start_with_env(db_path: &Path, extra_env: &[(&str, &str)]) -> Self {
		let port_file = temp_path("port", "txt");
		let log_file = temp_path("log", "txt");
		let _ = std::fs::remove_file(&port_file);
		let stderr = File::create(&log_file).expect("create server log file");
		let mut command = Command::new(env!("CARGO_BIN_EXE_formal-twitter"));
		command
			.env("ROCKET_ADDRESS", "127.0.0.1")
			.env("ROCKET_PORT", "0")
			.env("FORMAL_TWITTER_PORT_FILE", &port_file)
			.env("FORMAL_TWITTER_DB", db_path)
			.stdin(Stdio::null())
			.stdout(Stdio::null())
			.stderr(Stdio::from(stderr));
		for (key, value) in extra_env {
			command.env(key, value);
		}
		let child = command.spawn().expect("spawn formal-twitter");
		let mut server = Self {
			child,
			port: 0,
			port_file,
			log_file,
		};
		server.wait_until_ready();
		server
	}

	/// The server binds an ephemeral port (`ROCKET_PORT=0`) and the liftoff
	/// fairing writes the actual port to `FORMAL_TWITTER_PORT_FILE`, so there
	/// is no bind/drop TOCTOU race.
	fn wait_until_ready(&mut self) {
		let deadline = Instant::now() + Duration::from_secs(20);
		loop {
			if let Some(port) = std::fs::read_to_string(&self.port_file)
				.ok()
				.and_then(|text| text.trim().parse::<u16>().ok())
			{
				self.port = port;
				if try_health(port) {
					return;
				}
			}
			if let Some(status) = self.child.try_wait().expect("try_wait") {
				let log = std::fs::read_to_string(&self.log_file).unwrap_or_default();
				panic!("formal-twitter exited before becoming ready: {status}\nserver log:\n{log}");
			}
			if Instant::now() >= deadline {
				let _ = self.child.kill();
				let _ = self.child.wait();
				let log = std::fs::read_to_string(&self.log_file).unwrap_or_default();
				panic!("timed out waiting for formal-twitter\nserver log:\n{log}");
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
		let _ = std::fs::remove_file(&self.port_file);
		let _ = std::fs::remove_file(&self.log_file);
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

fn is_valid_http_date(value: &str) -> bool {
	const WEEKDAYS: [&str; 7] = ["Mon", "Tue", "Wed", "Thu", "Fri", "Sat", "Sun"];
	const MONTHS: [&str; 12] = [
		"Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec",
	];
	if value.len() != 29 || !value.is_ascii() {
		return false;
	}
	let bytes = value.as_bytes();
	let separators = [
		(3, b','),
		(4, b' '),
		(7, b' '),
		(11, b' '),
		(16, b' '),
		(19, b':'),
		(22, b':'),
		(25, b' '),
	];
	if separators
		.iter()
		.any(|(index, expected)| bytes[*index] != *expected)
	{
		return false;
	}
	if !WEEKDAYS.contains(&&value[0..3])
		|| !MONTHS.contains(&&value[8..11])
		|| &value[26..29] != "GMT"
	{
		return false;
	}
	let all_digits = |slice: &str| !slice.is_empty() && slice.bytes().all(|b| b.is_ascii_digit());
	for (start, end) in [(5, 7), (12, 16), (17, 19), (20, 22), (23, 25)] {
		if !all_digits(&value[start..end]) {
			return false;
		}
	}
	let day: u32 = value[5..7].parse().unwrap_or(0);
	let year: u32 = value[12..16].parse().unwrap_or(0);
	let hour: u32 = value[17..19].parse().unwrap_or(99);
	let minute: u32 = value[20..22].parse().unwrap_or(99);
	let second: u32 = value[23..25].parse().unwrap_or(99);
	(1..=31).contains(&day) && year >= 1970 && hour < 24 && minute < 60 && second < 60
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

	fn assert_date_header(&self) {
		let date = self.header("date");
		assert!(
			date.is_some_and(is_valid_http_date),
			"missing or invalid Date header: {date:?}"
		);
	}

	fn assert_content_length(&self) {
		let length = self.header("content-length");
		assert_eq!(
			length.and_then(|value| value.parse::<usize>().ok()),
			Some(self.body.len()),
			"Content-Length {length:?} disagrees with body length {}",
			self.body.len()
		);
	}

	fn assert_ok_empty(&self) {
		assert_eq!(self.status, 200, "body: {}", self.text());
		assert!(self.body.is_empty(), "body: {:?}", self.text());
		assert_eq!(self.header("content-length"), Some("0"));
		assert_eq!(self.header("content-type"), None);
		assert_eq!(self.header("cache-control"), None);
		self.assert_date_header();
	}

	fn assert_error(&self, status: u16, error: &str) {
		assert_eq!(self.status, status, "body: {}", self.text());
		assert_eq!(self.json()["error"], error);
		assert_eq!(self.header("content-type"), Some("application/json"));
		assert_eq!(self.header("cache-control"), None);
		self.assert_content_length();
		self.assert_date_header();
	}

	fn assert_json_headers(&self, no_store: bool) {
		assert_eq!(self.header("content-type"), Some("application/json"));
		assert_eq!(
			self.header("cache-control"),
			if no_store { Some("no-store") } else { None }
		);
		self.assert_content_length();
		self.assert_date_header();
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

/// Decodes an HTTP chunked body. This helper assumes well-formed chunk sizes
/// from Rocket's responses; malformed chunked input is not rejected here (the
/// tests only use it for server responses).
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

fn all_protected_endpoints_expired(port: u16, token: &str) {
	api(port, "post-tweet", &[token, "hello"]).assert_error(401, "session_expired");
	api(port, "post-reply", &[token, "hello", "1"]).assert_error(401, "session_expired");
	api(port, "delete-tweet", &[token, "1"]).assert_error(401, "session_expired");
	api(port, "like-tweet", &[token, "1"]).assert_error(401, "session_expired");
	api(port, "unlike-tweet", &[token, "1"]).assert_error(401, "session_expired");
	api(port, "follow-user", &[token, "bob"]).assert_error(401, "session_expired");
	api(port, "unfollow-user", &[token, "bob"]).assert_error(401, "session_expired");
	api(port, "private-timeline", &[token, "10"]).assert_error(401, "session_expired");
	api(port, "global-timeline", &[token, "10"]).assert_error(401, "session_expired");
	api(port, "get-tweet", &[token, "1"]).assert_error(401, "session_expired");
	api(port, "logout", &[token]).assert_error(401, "session_expired");
}

fn signup_login(port: u16, username: &str, password: &str) -> u64 {
	let signup = api(port, "signup", &[username, password]);
	signup.assert_ok_empty();
	let login = api(port, "login", &[username, password]);
	assert_eq!(login.status, 200, "login failed: {}", login.text());
	login.assert_json_headers(true);
	login.json()["session_token"]
		.as_str()
		.expect("session_token string")
		.parse()
		.expect("numeric session_token")
}

fn tweet_id(reply: &Reply) -> u64 {
	assert_eq!(reply.status, 200, "post failed: {}", reply.text());
	reply.assert_json_headers(false);
	reply.json()["tweet_id"]
		.as_str()
		.expect("tweet_id string")
		.parse()
		.expect("numeric tweet_id")
}

fn timeline(reply: &Reply) -> Vec<u64> {
	assert_eq!(reply.status, 200, "timeline failed: {}", reply.text());
	reply.assert_json_headers(true);
	reply.json()["timeline"]
		.as_array()
		.expect("timeline array")
		.iter()
		.map(|value| value.as_u64().expect("reply id is a number"))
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
	let db = TempDb::new("auth");
	let server = Server::start(&db);
	let port = server.port();

	let signup = api(port, "signup", &["alice", "pw"]);
	signup.assert_ok_empty();

	let duplicate = api(port, "signup", &["alice", "other"]);
	duplicate.assert_error(400, "signup_failed");

	let unknown = api(port, "login", &["nobody", "pw"]);
	unknown.assert_error(401, "login_failed");

	let wrong = api(port, "login", &["alice", "wrong"]);
	wrong.assert_error(401, "login_failed");

	let first = api(port, "login", &["alice", "pw"]);
	assert_eq!(first.status, 200);
	first.assert_json_headers(true);
	assert_eq!(first.json()["session_token"], Value::String("1".to_owned()));
	assert_eq!(first.json().as_object().unwrap().len(), 1);

	let second = api(port, "login", &["alice", "pw"]);
	second.assert_json_headers(true);
	assert_eq!(
		second.json()["session_token"],
		Value::String("2".to_owned())
	);

	let logout = api(port, "logout", &["1"]);
	logout.assert_ok_empty();

	all_protected_endpoints_expired(port, "1");
	all_protected_endpoints_expired(port, "999");
	timeline(&api(port, "private-timeline", &["2", "10"]));

	// A fresh login allocates a fresh session id, never reusing revoked id 1.
	let third = api(port, "login", &["alice", "pw"]);
	third.assert_json_headers(true);
	assert_eq!(third.json()["session_token"], Value::String("3".to_owned()));
	timeline(&api(port, "private-timeline", &["3", "10"]));

	// Signup does not create a session; bob can log in afterwards.
	api(port, "signup", &["bob", "pw"]).assert_ok_empty();
	let bob_login = api(port, "login", &["bob", "pw"]);
	bob_login.assert_json_headers(true);
	assert_eq!(
		bob_login.json()["session_token"],
		Value::String("4".to_owned())
	);

	drop(server);
	remove_db_files(&db);
}

#[test]
fn tweets_timelines_and_following() {
	let db = TempDb::new("timelines");
	let server = Server::start(&db);
	let port = server.port();

	let alice = signup_login(port, "alice", "pw");
	let bob = signup_login(port, "bob", "pw");

	let posted = api(port, "post-tweet", &[&alice.to_string(), "first"]);
	posted.assert_json_headers(false);
	assert_eq!(posted.json()["tweet_id"], Value::String("1".to_owned()));
	let second = api(port, "post-tweet", &[&bob.to_string(), "second"]);
	assert_eq!(tweet_id(&second), 2);

	let anonymous = api(port, "get-tweet", &["1"]);
	assert_eq!(anonymous.status, 200);
	anonymous.assert_json_headers(true);
	let json = anonymous.json();
	assert_eq!(json["username"], "alice");
	assert_eq!(json["text"], "first");
	assert_eq!(json["likes"], 0);
	assert_eq!(json["replies"].as_array().unwrap().len(), 0);

	let authenticated = api(port, "get-tweet", &[&bob.to_string(), "1"]);
	assert_eq!(authenticated.status, 200);
	authenticated.assert_json_headers(true);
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

	// Follow and unfollow are idempotent.
	api(port, "follow-user", &[&alice.to_string(), "bob"]).assert_ok_empty();
	api(port, "follow-user", &[&alice.to_string(), "bob"]).assert_ok_empty();
	assert_eq!(
		timeline(&api(port, "private-timeline", &[&alice.to_string(), "10"])),
		vec![2]
	);

	api(port, "follow-user", &[&alice.to_string(), "alice"]).assert_ok_empty();
	api(port, "follow-user", &[&alice.to_string(), "alice"]).assert_ok_empty();
	assert_eq!(
		timeline(&api(port, "private-timeline", &[&alice.to_string(), "10"])),
		vec![2, 1]
	);

	api(port, "unfollow-user", &[&alice.to_string(), "bob"]).assert_ok_empty();
	api(port, "unfollow-user", &[&alice.to_string(), "bob"]).assert_ok_empty();
	assert_eq!(
		timeline(&api(port, "private-timeline", &[&alice.to_string(), "10"])),
		vec![1]
	);

	api(port, "unfollow-user", &[&alice.to_string(), "alice"]).assert_ok_empty();
	api(port, "unfollow-user", &[&alice.to_string(), "alice"]).assert_ok_empty();
	assert!(timeline(&api(port, "private-timeline", &[&alice.to_string(), "10"])).is_empty());

	// Following/unfollowing a nonexistent account is allowed and idempotent.
	api(port, "follow-user", &[&alice.to_string(), "nobody"]).assert_ok_empty();
	api(port, "follow-user", &[&alice.to_string(), "nobody"]).assert_ok_empty();
	assert!(timeline(&api(port, "private-timeline", &[&alice.to_string(), "10"])).is_empty());
	api(port, "unfollow-user", &[&alice.to_string(), "nobody"]).assert_ok_empty();
	api(port, "unfollow-user", &[&alice.to_string(), "nobody"]).assert_ok_empty();
	assert!(timeline(&api(port, "private-timeline", &[&alice.to_string(), "10"])).is_empty());

	api(port, "follow-user", &["999", "bob"]).assert_error(401, "session_expired");
	api(port, "unfollow-user", &["999", "bob"]).assert_error(401, "session_expired");
	api(port, "global-timeline", &["999", "10"]).assert_error(401, "session_expired");

	drop(server);
	remove_db_files(&db);
}

#[test]
fn replies_likes_and_deletes() {
	let db = TempDb::new("actions");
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
	parent_view.assert_json_headers(true);
	assert_eq!(tweet_replies(&parent_view), vec![2]);
	let reply_view = api(port, "get-tweet", &["2"]);
	reply_view.assert_json_headers(true);
	assert_eq!(reply_view.json()["username"], "bob");
	assert_eq!(reply_view.json()["text"], "reply");
	assert_eq!(tweet_replies(&reply_view), vec![3]);
	let nested_view = api(port, "get-tweet", &["3"]);
	nested_view.assert_json_headers(true);
	assert_eq!(nested_view.json()["text"], "nested");
	assert!(tweet_replies(&nested_view).is_empty());

	// Replies can be deleted by their author, and repeated deletion succeeds.
	let doomed = api(port, "post-reply", &[&bob_t, "doomed", "1"]);
	assert_eq!(tweet_id(&doomed), 4);
	let parent_with_doomed = api(port, "get-tweet", &["1"]);
	assert_eq!(tweet_replies(&parent_with_doomed), vec![4, 2]);
	api(port, "delete-tweet", &[&bob_t, "4"]).assert_ok_empty();
	api(port, "get-tweet", &["4"]).assert_error(401, "session_expired");
	api(port, "get-tweet", &[&bob_t, "4"]).assert_error(403, "access_denied");
	api(port, "delete-tweet", &[&bob_t, "4"]).assert_ok_empty();
	assert_eq!(tweet_replies(&api(port, "get-tweet", &["1"])), vec![4, 2]);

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
	api(port, "unlike-tweet", &[&bob_t, "1"]).assert_error(403, "access_denied");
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
	let db = TempDb::new("visibility");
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
	api(port, "like-tweet", &[&carol, "1"]).assert_error(403, "access_denied");
	api(port, "like-tweet", &[&bob, "1"]).assert_error(403, "access_denied");
	api(port, "unlike-tweet", &[&bob, "1"]).assert_error(403, "access_denied");
	assert!(timeline(&api(port, "global-timeline", &["10"])).is_empty());
	assert!(timeline(&api(port, "global-timeline", &[&bob, "10"])).is_empty());
	assert!(timeline(&api(port, "global-timeline", &[&carol, "10"])).is_empty());

	api(port, "follow-user", &[&carol, "carol"]).assert_ok_empty();
	let own = api(port, "get-tweet", &[&carol, "1"]);
	assert_eq!(own.status, 200);
	own.assert_json_headers(true);
	assert_eq!(own.json()["text"], "secret");
	assert_eq!(
		timeline(&api(port, "global-timeline", &[&carol, "10"])),
		vec![1]
	);
	assert_eq!(
		timeline(&api(port, "private-timeline", &[&carol, "10"])),
		vec![1]
	);
	api(port, "like-tweet", &[&carol, "1"]).assert_ok_empty();
	assert_eq!(tweet_likes(&api(port, "get-tweet", &[&carol, "1"])), 1);
	api(port, "unlike-tweet", &[&carol, "1"]).assert_ok_empty();
	assert_eq!(tweet_likes(&api(port, "get-tweet", &[&carol, "1"])), 0);

	api(port, "follow-user", &[&bob, "carol"]).assert_ok_empty();
	let bob_view = api(port, "get-tweet", &[&bob, "1"]);
	assert_eq!(bob_view.status, 200);
	bob_view.assert_json_headers(true);
	assert_eq!(
		timeline(&api(port, "global-timeline", &[&bob, "10"])),
		vec![1]
	);
	assert_eq!(
		timeline(&api(port, "private-timeline", &[&bob, "10"])),
		vec![1]
	);
	// Liking/unliking a followers-only post after gaining follow access.
	api(port, "like-tweet", &[&bob, "1"]).assert_ok_empty();
	api(port, "like-tweet", &[&bob, "1"]).assert_ok_empty();
	assert_eq!(tweet_likes(&api(port, "get-tweet", &[&bob, "1"])), 1);
	api(port, "unlike-tweet", &[&bob, "1"]).assert_ok_empty();
	api(port, "unlike-tweet", &[&bob, "1"]).assert_ok_empty();
	assert_eq!(tweet_likes(&api(port, "get-tweet", &[&bob, "1"])), 0);

	// Losing follow access also loses read/like access.
	api(port, "unfollow-user", &[&bob, "carol"]).assert_ok_empty();
	api(port, "get-tweet", &[&bob, "1"]).assert_error(403, "access_denied");
	api(port, "like-tweet", &[&bob, "1"]).assert_error(403, "access_denied");
	api(port, "unlike-tweet", &[&bob, "1"]).assert_error(403, "access_denied");
	api(port, "follow-user", &[&bob, "carol"]).assert_ok_empty();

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

	// Deleting a followers-only post revokes like/unlike/reply/read access.
	api(port, "delete-tweet", &[&carol, "1"]).assert_ok_empty();
	api(port, "get-tweet", &[&carol, "1"]).assert_error(403, "access_denied");
	api(port, "like-tweet", &[&carol, "1"]).assert_error(403, "access_denied");
	api(port, "unlike-tweet", &[&carol, "1"]).assert_error(403, "access_denied");
	api(port, "like-tweet", &[&bob, "1"]).assert_error(403, "access_denied");
	api(port, "post-reply", &[&bob, "late", "1"]).assert_error(403, "access_denied");
	assert_eq!(
		timeline(&api(port, "private-timeline", &[&carol, "10"])),
		vec![2]
	);

	drop(server);
	remove_db_files(&db);
}

#[test]
fn reentrant_database_and_restart() {
	let db = TempDb::new("restart");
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
		assert_eq!(
			tweet_id(&api(port, "post-reply", &[&alice_t, "second reply", "1"])),
			3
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
		persisted.assert_json_headers(true);

		let parent = api(port, "get-tweet", &["1"]);
		assert_eq!(parent.json()["text"], "persisted");
		assert_eq!(tweet_likes(&parent), 1);
		// Multiple replies reload in newest-first order.
		assert_eq!(tweet_replies(&parent), vec![3, 2]);
		let reply = api(port, "get-tweet", &["2"]);
		assert_eq!(reply.json()["username"], "bob");
		assert_eq!(reply.json()["text"], "persisted reply");
		let second_reply = api(port, "get-tweet", &["3"]);
		assert_eq!(second_reply.json()["username"], "alice");
		assert_eq!(second_reply.json()["text"], "second reply");

		api(port, "signup", &["alice", "different"]).assert_error(400, "signup_failed");
		let login = api(port, "login", &["alice", "pw"]);
		assert_eq!(login.status, 200);
		login.assert_json_headers(true);
		assert_eq!(login.json()["session_token"], Value::String("3".to_owned()));

		// The persisted session tokens 1 (alice) and 2 (bob) still work.
		assert_eq!(
			tweet_id(&api(port, "post-tweet", &["1", "after restart"])),
			4
		);
		assert_eq!(
			timeline(&api(port, "global-timeline", &["10"])),
			vec![4, 3, 2, 1]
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
		// A second restart also sees the logout, reply order and the new post.
		let server = Server::start(&db);
		let port = server.port();
		api(port, "private-timeline", &["1", "10"]).assert_error(401, "session_expired");
		let parent = api(port, "get-tweet", &["1"]);
		assert_eq!(tweet_replies(&parent), vec![3, 2]);
		assert_eq!(
			timeline(&api(port, "global-timeline", &["10"])),
			vec![4, 3, 2, 1]
		);
		let login = api(port, "login", &["alice", "pw"]);
		login.assert_json_headers(true);
		assert_eq!(login.json()["session_token"], Value::String("4".to_owned()));
	}

	remove_db_files(&db);
}

#[test]
fn frontend_static_files() {
	let db = TempDb::new("frontend");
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

	// Static responses carry exact-length bodies, dates and no-cache headers.
	for file in [&index, &css, &js, &classic, &classic_css, &classic_js] {
		file.assert_date_header();
		file.assert_content_length();
		assert_eq!(file.header("cache-control"), Some("no-cache"));
	}

	// Minimal static frontend contract checks (no JS runtime in scope).
	assert!(index.text().contains("app.js") && index.text().contains("style.css"));
	assert!(
		classic.text().contains("/classic/app.js") && classic.text().contains("/classic/style.css")
	);
	assert!(js.text().contains("/api/") && classic_js.text().contains("/api/"));
	assert!(classic_js.text().contains("private-timeline"));

	// Path traversal attempts must never serve files outside the frontend.
	for path in [
		"/classic/../../backend/Cargo.toml",
		"/classic/%2e%2e/backend/Cargo.toml",
		"/classic/..%2fbackend%2fCargo.toml",
		"/classic/../Cargo.toml",
	] {
		let reply = get(port, path);
		assert!(
			(400..500).contains(&reply.status),
			"path traversal {path} returned {}",
			reply.status
		);
		assert!(!reply.text().contains("[package]"));
	}

	let health = get(port, "/health");
	assert_eq!(health.status, 200);
	assert_eq!(health.text(), "ok");

	let missing = get(port, "/does-not-exist");
	assert_eq!(missing.status, 404);

	drop(server);
	remove_db_files(&db);
}

#[test]
fn frontend_env_override() {
	let frontend = TempDir::new("frontend-override");
	std::fs::create_dir_all(frontend.path().join("modern")).expect("create modern dir");
	std::fs::create_dir_all(frontend.path().join("classic")).expect("create classic dir");
	std::fs::write(frontend.path().join("modern/index.html"), "custom modern")
		.expect("write modern index");
	std::fs::write(frontend.path().join("classic/index.html"), "custom classic")
		.expect("write classic index");
	let db = TempDb::new("frontend-env");
	let server = Server::start_with_env(
		&db,
		&[(
			"FORMAL_TWITTER_FRONTEND",
			frontend.to_str().expect("utf8 dir"),
		)],
	);
	let port = server.port();

	let modern = get(port, "/");
	assert_eq!(modern.status, 200);
	assert_eq!(modern.text(), "custom modern");
	let classic = get(port, "/classic");
	assert_eq!(classic.status, 200);
	assert_eq!(classic.text(), "custom classic");
	let missing_asset = get(port, "/style.css");
	assert_eq!(missing_asset.status, 404);

	drop(server);
	remove_db_files(&db);
}

#[test]
fn malformed_requests_and_json_escaping() {
	let db = TempDb::new("wire");
	let server = Server::start(&db);
	let port = server.port();

	// Unknown endpoint and malformed bodies are rejected without crashing.
	api_raw(port, "no-such-endpoint", "x\r\n").assert_error(400, "bad_request");
	api_raw(port, "login", "only-one-field\r\n").assert_error(400, "bad_request");
	api_raw(port, "logout", "not-a-number\r\n").assert_error(400, "bad_request");
	api_raw(port, "post-tweet", "\r\n").assert_error(400, "bad_request");
	api_raw(port, "post-reply", "1\r\nbody\r\nnot-a-number\r\n").assert_error(400, "bad_request");
	api_raw(port, "get-tweet", "1\r\n2\r\n3\r\n").assert_error(400, "bad_request");
	api_raw(port, "global-timeline", "1\r\n2\r\n3\r\n").assert_error(400, "bad_request");

	let username = "user\"name\\with\tchars";
	let token = signup_login(port, username, "pw").to_string();

	let text = "quote \" slash \\ unicode \u{2713} \u{1F600} and\r\nsecond line";
	let reply = api_raw(port, "post-tweet", &format!("{token}\r\n{text}\r\n"));
	assert_eq!(tweet_id(&reply), 1);

	let fetched = api(port, "get-tweet", &["1"]);
	assert_eq!(fetched.status, 200);
	fetched.assert_json_headers(true);
	let json = fetched.json();
	assert_eq!(json["username"], username);
	assert_eq!(json["text"], text);
	assert_eq!(json["likes"], 0);
	assert_eq!(json["replies"].as_array().unwrap().len(), 0);

	// CRLF-bearing reply text round-trips through post-reply.
	let reply_text = "first reply line\r\nsecond reply line";
	let reply_posted = api(port, "post-reply", &[&token, reply_text, "1"]);
	assert_eq!(tweet_id(&reply_posted), 2);
	let reply_fetched = api(port, "get-tweet", &["2"]);
	assert_eq!(reply_fetched.status, 200);
	reply_fetched.assert_json_headers(true);
	assert_eq!(reply_fetched.json()["text"], reply_text);

	drop(server);
	remove_db_files(&db);
}

#[test]
fn starting_with_an_existing_schema_and_seed_data() {
	let db = TempDb::new("existing");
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
	login.assert_json_headers(true);
	let token = login.json()["session_token"].as_str().unwrap().to_owned();
	let existing = api(port, "get-tweet", &[&token, "1"]);
	assert_eq!(existing.status, 200);
	existing.assert_json_headers(true);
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

#[test]
fn storage_failure_returns_internal_error_and_rolls_back() {
	let db = TempDb::new("storage-failure");
	let server = Server::start(&db);
	let port = server.port();
	let token = signup_login(port, "alice", "pw").to_string();

	let first = api(port, "post-tweet", &[&token, "stable"]);
	assert_eq!(tweet_id(&first), 1);

	{
		let mut conn = SqliteConnection::establish(db.to_str().unwrap()).expect("open sqlite");
		conn.batch_execute(
			"CREATE TRIGGER fail_boom BEFORE INSERT ON posts \
			 WHEN NEW.text = 'boom' \
			 BEGIN SELECT RAISE(ABORT, 'boom'); END;",
		)
		.expect("create failure trigger");
	}

	api(port, "post-tweet", &[&token, "boom"]).assert_error(500, "internal");
	let unchanged = api(port, "get-tweet", &["1"]);
	assert_eq!(unchanged.status, 200);
	assert_eq!(unchanged.json()["text"], "stable");
	assert_eq!(timeline(&api(port, "global-timeline", &["10"])), vec![1]);

	{
		let mut conn = SqliteConnection::establish(db.to_str().unwrap()).expect("open sqlite");
		conn.batch_execute("DROP TRIGGER fail_boom;")
			.expect("drop failure trigger");
	}
	let retried = api(port, "post-tweet", &[&token, "after failure"]);
	assert_eq!(tweet_id(&retried), 2);
	assert_eq!(timeline(&api(port, "global-timeline", &["10"])), vec![2, 1]);

	drop(server);
	remove_db_files(&db);
}

#[test]
fn concurrent_requests_are_serialized() {
	let db = TempDb::new("concurrent");
	let server = Server::start(&db);
	let port = server.port();
	let owner = signup_login(port, "owner", "pw").to_string();
	let shared = tweet_id(&api(port, "post-tweet", &[&owner, "shared"]));
	assert_eq!(shared, 1);

	let threads = 8usize;
	let mut handles = Vec::new();
	for index in 0..threads {
		handles.push(std::thread::spawn(move || {
			let username = format!("thread{index}");
			let token = signup_login(port, &username, "pw").to_string();
			let pid = tweet_id(&api(
				port,
				"post-tweet",
				&[&token, &format!("post {index}")],
			));
			api(port, "like-tweet", &[&token, &shared.to_string()]).assert_ok_empty();
			api(port, "follow-user", &[&token, "owner"]).assert_ok_empty();
			pid
		}));
	}
	let ids: Vec<u64> = handles
		.into_iter()
		.map(|handle| handle.join().expect("worker thread finished"))
		.collect();
	let unique: BTreeSet<u64> = ids.iter().copied().collect();
	assert_eq!(unique.len(), threads);

	let shared_view = api(port, "get-tweet", &["1"]);
	assert_eq!(shared_view.status, 200);
	assert_eq!(tweet_likes(&shared_view), threads as u64);
	let timeline_ids = timeline(&api(port, "global-timeline", &["100"]));
	assert_eq!(timeline_ids.len(), 1 + threads);
	assert!(timeline_ids.contains(&shared));
	for id in ids {
		assert!(timeline_ids.contains(&id));
	}

	drop(server);
	remove_db_files(&db);
}
