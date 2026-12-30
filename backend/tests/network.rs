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

fn days_from_civil(year: i64, month: u32, day: u32) -> i64 {
	let year = if month <= 2 { year - 1 } else { year };
	let era = if year >= 0 { year } else { year - 399 } / 400;
	let yoe = year - era * 400;
	let month_index = (if month > 2 { month - 3 } else { month + 9 }) as i64;
	let doy = (153 * month_index + 2) / 5 + i64::from(day) - 1;
	let doe = yoe * 365 + yoe / 4 - yoe / 100 + doy;
	era * 146_097 + doe - 719_468
}

/// Parses an RFC 1123 date header and returns its UTC epoch seconds.  It also
/// checks that the weekday and day-of-month are internally consistent.
fn parse_http_date(value: &str) -> Option<i64> {
	const WEEKDAYS: [&str; 7] = ["Sun", "Mon", "Tue", "Wed", "Thu", "Fri", "Sat"];
	const MONTHS: [&str; 12] = [
		"Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec",
	];
	if value.len() != 29 || !value.is_ascii() {
		return None;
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
		return None;
	}
	let weekday = WEEKDAYS.iter().position(|name| *name == &value[0..3])?;
	let month = MONTHS.iter().position(|name| *name == &value[8..11])? as u32 + 1;
	if &value[26..29] != "GMT" {
		return None;
	}
	let all_digits = |slice: &str| !slice.is_empty() && slice.bytes().all(|b| b.is_ascii_digit());
	for (start, end) in [(5, 7), (12, 16), (17, 19), (20, 22), (23, 25)] {
		if !all_digits(&value[start..end]) {
			return None;
		}
	}
	let day: u32 = value[5..7].parse().ok()?;
	let year: i64 = value[12..16].parse().ok()?;
	let hour: u32 = value[17..19].parse().ok()?;
	let minute: u32 = value[20..22].parse().ok()?;
	let second: u32 = value[23..25].parse().ok()?;
	let leap = (year % 4 == 0 && year % 100 != 0) || year % 400 == 0;
	let max_day = match month {
		1 | 3 | 5 | 7 | 8 | 10 | 12 => 31,
		4 | 6 | 9 | 11 => 30,
		2 if leap => 29,
		2 => 28,
		_ => return None,
	};
	if !(1..=max_day).contains(&day) || year < 1970 || hour >= 24 || minute >= 60 || second >= 60 {
		return None;
	}
	let days = days_from_civil(year, month, day);
	if (days + 4).rem_euclid(7) as usize != weekday {
		return None;
	}
	Some(days * 86_400 + i64::from(hour) * 3_600 + i64::from(minute) * 60 + i64::from(second))
}

#[derive(Debug)]
struct Reply {
	status: u16,
	reason: String,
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
		let parsed = date.and_then(parse_http_date);
		assert!(parsed.is_some(), "missing or invalid Date header: {date:?}");
		let now = SystemTime::now()
			.duration_since(UNIX_EPOCH)
			.expect("time after epoch")
			.as_secs() as i64;
		let header_time = parsed.expect("Date header parsed above");
		assert!(
			(now - header_time).abs() <= 300,
			"Date header {date:?} is not close to current UTC time"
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
		assert_eq!(self.reason, "OK");
		assert!(self.body.is_empty(), "body: {:?}", self.text());
		assert_eq!(self.header("content-length"), Some("0"));
		assert_eq!(self.header("content-type"), None);
		assert_eq!(self.header("cache-control"), None);
		self.assert_date_header();
	}

	fn assert_error(&self, status: u16, error: &str) {
		assert_eq!(self.status, status, "body: {}", self.text());
		let reason = match status {
			400 => "Bad Request",
			401 => "Unauthorized",
			403 => "Forbidden",
			500 => "Internal Server Error",
			_ => panic!("unexpected error status {status}"),
		};
		assert_eq!(self.reason, reason);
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
	let mut status_parts = status_line.splitn(3, ' ');
	let protocol = status_parts.next().unwrap_or("");
	assert_eq!(protocol, "HTTP/1.1", "bad status line: {status_line}");
	let status: u16 = status_parts
		.next()
		.unwrap_or_else(|| panic!("bad status line: {status_line}"))
		.parse()
		.expect("numeric status");
	let reason = status_parts.next().unwrap_or("").to_owned();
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
		reason,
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

fn session_token(reply: &Reply) -> u64 {
	assert_eq!(reply.status, 200, "login failed: {}", reply.text());
	assert_eq!(reply.reason, "OK");
	reply.assert_json_headers(true);
	reply.json()["session_token"]
		.as_str()
		.expect("session_token string")
		.parse()
		.expect("numeric session_token")
}

fn signup_login(port: u16, username: &str, password: &str) -> u64 {
	let signup = api(port, "signup", &[username, password]);
	signup.assert_ok_empty();
	session_token(&api(port, "login", &[username, password]))
}

fn tweet_id(reply: &Reply) -> u64 {
	assert_eq!(reply.status, 200, "post failed: {}", reply.text());
	assert_eq!(reply.reason, "OK");
	reply.assert_json_headers(false);
	reply.json()["tweet_id"]
		.as_str()
		.expect("tweet_id string")
		.parse()
		.expect("numeric tweet_id")
}

fn timeline(reply: &Reply) -> Vec<u64> {
	assert_eq!(reply.status, 200, "timeline failed: {}", reply.text());
	assert_eq!(reply.reason, "OK");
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
	assert_eq!(first.json().as_object().unwrap().len(), 1);
	let first_token = session_token(&first);

	let second = api(port, "login", &["alice", "pw"]);
	let second_token = session_token(&second);
	assert_ne!(first_token, second_token);

	let first_token_text = first_token.to_string();
	let logout = api(port, "logout", &[&first_token_text]);
	logout.assert_ok_empty();

	let unused_token = u64::MAX.to_string();
	all_protected_endpoints_expired(port, &first_token_text);
	all_protected_endpoints_expired(port, &unused_token);
	timeline(&api(
		port,
		"private-timeline",
		&[&second_token.to_string(), "10"],
	));

	// A fresh login allocates a fresh session id, never reusing a revoked id.
	let third = api(port, "login", &["alice", "pw"]);
	let third_token = session_token(&third);
	assert_ne!(third_token, first_token);
	assert_ne!(third_token, second_token);
	timeline(&api(
		port,
		"private-timeline",
		&[&third_token.to_string(), "10"],
	));

	// Signup does not create a session; bob can log in afterwards.
	api(port, "signup", &["bob", "pw"]).assert_ok_empty();
	let bob_login = api(port, "login", &["bob", "pw"]);
	let bob_token = session_token(&bob_login);
	assert_ne!(bob_token, first_token);
	assert_ne!(bob_token, second_token);
	assert_ne!(bob_token, third_token);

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
	let alice_t = alice.to_string();
	let bob_t = bob.to_string();

	let posted = api(port, "post-tweet", &[&alice_t, "first"]);
	posted.assert_json_headers(false);
	let alice_post = tweet_id(&posted);
	let second = api(port, "post-tweet", &[&bob_t, "second"]);
	let bob_post = tweet_id(&second);
	assert_ne!(alice_post, bob_post);

	let missing_id = u64::MAX.to_string();
	let anonymous = api(port, "get-tweet", &[&alice_post.to_string()]);
	assert_eq!(anonymous.status, 200);
	anonymous.assert_json_headers(true);
	let json = anonymous.json();
	assert_eq!(json["username"], "alice");
	assert_eq!(json["text"], "first");
	assert_eq!(json["likes"], 0);
	assert_eq!(json["replies"].as_array().unwrap().len(), 0);

	let authenticated = api(port, "get-tweet", &[&bob_t, &alice_post.to_string()]);
	assert_eq!(authenticated.status, 200);
	authenticated.assert_json_headers(true);
	assert_eq!(authenticated.json()["text"], "first");

	api(port, "get-tweet", &[&missing_id]).assert_error(401, "session_expired");
	api(port, "get-tweet", &[&bob_t, &missing_id]).assert_error(403, "access_denied");

	assert_eq!(
		timeline(&api(port, "global-timeline", &["10"])),
		vec![bob_post, alice_post]
	);
	assert_eq!(
		timeline(&api(port, "global-timeline", &[&alice_t, "1"])),
		vec![bob_post]
	);
	assert_eq!(
		timeline(&api(port, "global-timeline", &[&alice_t, "0"])),
		Vec::<u64>::new()
	);
	assert_eq!(
		timeline(&api(port, "global-timeline", &["0"])),
		Vec::<u64>::new()
	);

	// Without following anyone, the personal timeline is empty (the spec
	// filters by followed authors, not by own authorship).
	assert!(timeline(&api(port, "private-timeline", &[&alice_t, "10"])).is_empty());

	// Follow and unfollow are idempotent.
	api(port, "follow-user", &[&alice_t, "bob"]).assert_ok_empty();
	api(port, "follow-user", &[&alice_t, "bob"]).assert_ok_empty();
	assert_eq!(
		timeline(&api(port, "private-timeline", &[&alice_t, "10"])),
		vec![bob_post]
	);

	api(port, "follow-user", &[&alice_t, "alice"]).assert_ok_empty();
	api(port, "follow-user", &[&alice_t, "alice"]).assert_ok_empty();
	assert_eq!(
		timeline(&api(port, "private-timeline", &[&alice_t, "10"])),
		vec![bob_post, alice_post]
	);

	api(port, "unfollow-user", &[&alice_t, "bob"]).assert_ok_empty();
	api(port, "unfollow-user", &[&alice_t, "bob"]).assert_ok_empty();
	assert_eq!(
		timeline(&api(port, "private-timeline", &[&alice_t, "10"])),
		vec![alice_post]
	);

	api(port, "unfollow-user", &[&alice_t, "alice"]).assert_ok_empty();
	api(port, "unfollow-user", &[&alice_t, "alice"]).assert_ok_empty();
	assert!(timeline(&api(port, "private-timeline", &[&alice_t, "10"])).is_empty());

	// Following/unfollowing a nonexistent account is allowed and idempotent.
	api(port, "follow-user", &[&alice_t, "nobody"]).assert_ok_empty();
	api(port, "follow-user", &[&alice_t, "nobody"]).assert_ok_empty();
	assert!(timeline(&api(port, "private-timeline", &[&alice_t, "10"])).is_empty());
	api(port, "unfollow-user", &[&alice_t, "nobody"]).assert_ok_empty();
	api(port, "unfollow-user", &[&alice_t, "nobody"]).assert_ok_empty();
	assert!(timeline(&api(port, "private-timeline", &[&alice_t, "10"])).is_empty());

	let unused_token = u64::MAX.to_string();
	api(port, "follow-user", &[&unused_token, "bob"]).assert_error(401, "session_expired");
	api(port, "unfollow-user", &[&unused_token, "bob"]).assert_error(401, "session_expired");
	api(port, "global-timeline", &[&unused_token, "10"]).assert_error(401, "session_expired");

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
	let missing_id = u64::MAX.to_string();

	let parent = api(port, "post-tweet", &[&alice_t, "parent"]);
	let parent_id = tweet_id(&parent);
	let parent_id_s = parent_id.to_string();

	let reply = api(port, "post-reply", &[&bob_t, "reply", &parent_id_s]);
	let reply_id = tweet_id(&reply);
	let reply_id_s = reply_id.to_string();
	let nested = api(port, "post-reply", &[&bob_t, "nested", &reply_id_s]);
	let nested_id = tweet_id(&nested);
	let nested_id_s = nested_id.to_string();
	assert_ne!(parent_id, reply_id);
	assert_ne!(reply_id, nested_id);

	let parent_view = api(port, "get-tweet", &[&parent_id_s]);
	parent_view.assert_json_headers(true);
	assert_eq!(tweet_replies(&parent_view), vec![reply_id]);
	let reply_view = api(port, "get-tweet", &[&reply_id_s]);
	reply_view.assert_json_headers(true);
	assert_eq!(reply_view.json()["username"], "bob");
	assert_eq!(reply_view.json()["text"], "reply");
	assert_eq!(tweet_replies(&reply_view), vec![nested_id]);
	let nested_view = api(port, "get-tweet", &[&nested_id_s]);
	nested_view.assert_json_headers(true);
	assert_eq!(nested_view.json()["text"], "nested");
	assert!(tweet_replies(&nested_view).is_empty());

	// Replies can be deleted by their author, and repeated deletion succeeds.
	let doomed = api(port, "post-reply", &[&bob_t, "doomed", &parent_id_s]);
	let doomed_id = tweet_id(&doomed);
	let doomed_id_s = doomed_id.to_string();
	let parent_with_doomed = api(port, "get-tweet", &[&parent_id_s]);
	assert_eq!(
		tweet_replies(&parent_with_doomed),
		vec![doomed_id, reply_id]
	);
	api(port, "delete-tweet", &[&bob_t, &doomed_id_s]).assert_ok_empty();
	api(port, "get-tweet", &[&doomed_id_s]).assert_error(401, "session_expired");
	api(port, "get-tweet", &[&bob_t, &doomed_id_s]).assert_error(403, "access_denied");
	api(port, "delete-tweet", &[&bob_t, &doomed_id_s]).assert_ok_empty();
	assert_eq!(
		tweet_replies(&api(port, "get-tweet", &[&parent_id_s])),
		vec![doomed_id, reply_id]
	);

	api(port, "post-reply", &[&bob_t, "orphan", &missing_id]).assert_error(403, "access_denied");
	api(port, "post-reply", &[&missing_id, "orphan", &parent_id_s])
		.assert_error(401, "session_expired");

	api(port, "like-tweet", &[&bob_t, &parent_id_s]).assert_ok_empty();
	assert_eq!(tweet_likes(&api(port, "get-tweet", &[&parent_id_s])), 1);
	api(port, "like-tweet", &[&bob_t, &parent_id_s]).assert_ok_empty();
	assert_eq!(tweet_likes(&api(port, "get-tweet", &[&parent_id_s])), 1);
	api(port, "like-tweet", &[&alice_t, &parent_id_s]).assert_ok_empty();
	assert_eq!(tweet_likes(&api(port, "get-tweet", &[&parent_id_s])), 2);
	api(port, "unlike-tweet", &[&alice_t, &parent_id_s]).assert_ok_empty();
	assert_eq!(tweet_likes(&api(port, "get-tweet", &[&parent_id_s])), 1);
	api(port, "unlike-tweet", &[&alice_t, &parent_id_s]).assert_ok_empty();
	assert_eq!(tweet_likes(&api(port, "get-tweet", &[&parent_id_s])), 1);
	api(port, "unlike-tweet", &[&bob_t, &parent_id_s]).assert_ok_empty();
	assert_eq!(tweet_likes(&api(port, "get-tweet", &[&parent_id_s])), 0);
	api(port, "unlike-tweet", &[&bob_t, &parent_id_s]).assert_ok_empty();
	assert_eq!(tweet_likes(&api(port, "get-tweet", &[&parent_id_s])), 0);

	api(port, "like-tweet", &[&bob_t, &missing_id]).assert_error(403, "access_denied");
	api(port, "unlike-tweet", &[&bob_t, &missing_id]).assert_error(403, "access_denied");
	api(port, "like-tweet", &[&missing_id, &parent_id_s]).assert_error(401, "session_expired");

	// Bob may not delete Alice's post.
	api(port, "delete-tweet", &[&bob_t, &parent_id_s]).assert_error(403, "access_denied");
	assert_eq!(api(port, "get-tweet", &[&parent_id_s]).status, 200);

	api(port, "delete-tweet", &[&alice_t, &parent_id_s]).assert_ok_empty();
	api(port, "get-tweet", &[&parent_id_s]).assert_error(401, "session_expired");
	api(port, "get-tweet", &[&bob_t, &parent_id_s]).assert_error(403, "access_denied");
	api(port, "like-tweet", &[&bob_t, &parent_id_s]).assert_error(403, "access_denied");
	api(port, "unlike-tweet", &[&bob_t, &parent_id_s]).assert_error(403, "access_denied");
	api(port, "post-reply", &[&bob_t, "late", &parent_id_s]).assert_error(403, "access_denied");
	api(port, "delete-tweet", &[&bob_t, &parent_id_s]).assert_error(403, "access_denied");

	// Replying to a deleted parent is denied; the earlier public replies stay
	// readable.
	let live_reply = api(port, "get-tweet", &[&reply_id_s]);
	assert_eq!(live_reply.status, 200);
	live_reply.assert_json_headers(true);
	assert_eq!(
		timeline(&api(port, "global-timeline", &["10"])),
		vec![nested_id, reply_id]
	);

	// Deleting one's own already-deleted post is still a success per spec.
	api(port, "delete-tweet", &[&alice_t, &parent_id_s]).assert_ok_empty();
	api(port, "delete-tweet", &[&alice_t, &missing_id]).assert_error(403, "access_denied");
	api(port, "delete-tweet", &[&missing_id, &reply_id_s]).assert_error(401, "session_expired");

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
	let carol = session_token(&carol_login).to_string();
	let bob = signup_login(port, "bob", "pw").to_string();

	let secret = api(port, "post-tweet", &[&carol, "secret"]);
	let secret_id = tweet_id(&secret);
	let secret_id_s = secret_id.to_string();

	api(port, "get-tweet", &[&secret_id_s]).assert_error(401, "session_expired");
	api(port, "get-tweet", &[&carol, &secret_id_s]).assert_error(403, "access_denied");
	api(port, "get-tweet", &[&bob, &secret_id_s]).assert_error(403, "access_denied");
	api(port, "like-tweet", &[&carol, &secret_id_s]).assert_error(403, "access_denied");
	api(port, "like-tweet", &[&bob, &secret_id_s]).assert_error(403, "access_denied");
	api(port, "unlike-tweet", &[&bob, &secret_id_s]).assert_error(403, "access_denied");
	assert!(timeline(&api(port, "global-timeline", &["10"])).is_empty());
	assert!(timeline(&api(port, "global-timeline", &[&bob, "10"])).is_empty());
	assert!(timeline(&api(port, "global-timeline", &[&carol, "10"])).is_empty());

	api(port, "follow-user", &[&carol, "carol"]).assert_ok_empty();
	let own = api(port, "get-tweet", &[&carol, &secret_id_s]);
	assert_eq!(own.status, 200);
	own.assert_json_headers(true);
	assert_eq!(own.json()["text"], "secret");
	assert_eq!(
		timeline(&api(port, "global-timeline", &[&carol, "10"])),
		vec![secret_id]
	);
	assert_eq!(
		timeline(&api(port, "private-timeline", &[&carol, "10"])),
		vec![secret_id]
	);
	api(port, "like-tweet", &[&carol, &secret_id_s]).assert_ok_empty();
	assert_eq!(
		tweet_likes(&api(port, "get-tweet", &[&carol, &secret_id_s])),
		1
	);
	api(port, "unlike-tweet", &[&carol, &secret_id_s]).assert_ok_empty();
	assert_eq!(
		tweet_likes(&api(port, "get-tweet", &[&carol, &secret_id_s])),
		0
	);

	api(port, "follow-user", &[&bob, "carol"]).assert_ok_empty();
	let bob_view = api(port, "get-tweet", &[&bob, &secret_id_s]);
	assert_eq!(bob_view.status, 200);
	bob_view.assert_json_headers(true);
	assert_eq!(
		timeline(&api(port, "global-timeline", &[&bob, "10"])),
		vec![secret_id]
	);
	assert_eq!(
		timeline(&api(port, "private-timeline", &[&bob, "10"])),
		vec![secret_id]
	);
	// Liking/unliking a followers-only post after gaining follow access.
	api(port, "like-tweet", &[&bob, &secret_id_s]).assert_ok_empty();
	api(port, "like-tweet", &[&bob, &secret_id_s]).assert_ok_empty();
	assert_eq!(
		tweet_likes(&api(port, "get-tweet", &[&bob, &secret_id_s])),
		1
	);
	api(port, "unlike-tweet", &[&bob, &secret_id_s]).assert_ok_empty();
	api(port, "unlike-tweet", &[&bob, &secret_id_s]).assert_ok_empty();
	assert_eq!(
		tweet_likes(&api(port, "get-tweet", &[&bob, &secret_id_s])),
		0
	);

	// Losing follow access also loses read/like access.
	api(port, "unfollow-user", &[&bob, "carol"]).assert_ok_empty();
	api(port, "get-tweet", &[&bob, &secret_id_s]).assert_error(403, "access_denied");
	api(port, "like-tweet", &[&bob, &secret_id_s]).assert_error(403, "access_denied");
	api(port, "unlike-tweet", &[&bob, &secret_id_s]).assert_error(403, "access_denied");
	api(port, "follow-user", &[&bob, "carol"]).assert_ok_empty();

	// A reply to a followers-only post is itself followers-only, even though
	// Bob's account defaults to everyone.
	let reply = api(port, "post-reply", &[&bob, "reply to secret", &secret_id_s]);
	let reply_id = tweet_id(&reply);
	let reply_id_s = reply_id.to_string();
	api(port, "get-tweet", &[&reply_id_s]).assert_error(401, "session_expired");
	api(port, "get-tweet", &[&bob, &reply_id_s]).assert_error(403, "access_denied");
	api(port, "get-tweet", &[&carol, &reply_id_s]).assert_error(403, "access_denied");

	api(port, "follow-user", &[&bob, "bob"]).assert_ok_empty();
	assert_eq!(api(port, "get-tweet", &[&bob, &reply_id_s]).status, 200);

	api(port, "follow-user", &[&carol, "bob"]).assert_ok_empty();
	assert_eq!(api(port, "get-tweet", &[&carol, &reply_id_s]).status, 200);
	assert_eq!(
		timeline(&api(port, "private-timeline", &[&carol, "10"])),
		vec![reply_id, secret_id]
	);

	// Deleting a followers-only post revokes like/unlike/reply/read access.
	api(port, "delete-tweet", &[&carol, &secret_id_s]).assert_ok_empty();
	api(port, "get-tweet", &[&carol, &secret_id_s]).assert_error(403, "access_denied");
	api(port, "like-tweet", &[&carol, &secret_id_s]).assert_error(403, "access_denied");
	api(port, "unlike-tweet", &[&carol, &secret_id_s]).assert_error(403, "access_denied");
	api(port, "like-tweet", &[&bob, &secret_id_s]).assert_error(403, "access_denied");
	api(port, "post-reply", &[&bob, "late", &secret_id_s]).assert_error(403, "access_denied");
	assert_eq!(
		timeline(&api(port, "private-timeline", &[&carol, "10"])),
		vec![reply_id]
	);

	drop(server);
	remove_db_files(&db);
}

#[test]
fn reentrant_database_and_restart() {
	let db = TempDb::new("restart");
	let (alice_token, bob_token, parent_id, reply_id, second_reply_id) = {
		let server = Server::start(&db);
		let port = server.port();
		let alice = signup_login(port, "alice", "pw");
		let bob = signup_login(port, "bob", "pw");
		let alice_t = alice.to_string();
		let bob_t = bob.to_string();

		let parent = api(port, "post-tweet", &[&alice_t, "persisted"]);
		let parent_id = tweet_id(&parent);
		let parent_id_s = parent_id.to_string();
		let reply = api(
			port,
			"post-reply",
			&[&bob_t, "persisted reply", &parent_id_s],
		);
		let reply_id = tweet_id(&reply);
		let second = api(
			port,
			"post-reply",
			&[&alice_t, "second reply", &parent_id_s],
		);
		let second_reply_id = tweet_id(&second);
		assert_ne!(parent_id, reply_id);
		assert_ne!(reply_id, second_reply_id);
		api(port, "like-tweet", &[&bob_t, &parent_id_s]).assert_ok_empty();
		api(port, "follow-user", &[&alice_t, "bob"]).assert_ok_empty();
		(alice, bob, parent_id, reply_id, second_reply_id)
	};

	let (login_token_after_restart, after_restart_id) = {
		let server = Server::start(&db);
		let port = server.port();
		let alice_t = alice_token.to_string();
		let bob_t = bob_token.to_string();
		let parent_s = parent_id.to_string();
		let reply_s = reply_id.to_string();
		let second_reply_s = second_reply_id.to_string();

		// Sessions persisted across the restart.
		let persisted = api(port, "get-tweet", &[&alice_t, &parent_s]);
		assert_eq!(persisted.status, 200);
		persisted.assert_json_headers(true);

		let parent = api(port, "get-tweet", &[&parent_s]);
		assert_eq!(parent.json()["text"], "persisted");
		assert_eq!(tweet_likes(&parent), 1);
		// Multiple replies reload in newest-first order.
		assert_eq!(tweet_replies(&parent), vec![second_reply_id, reply_id]);
		let reply = api(port, "get-tweet", &[&reply_s]);
		assert_eq!(reply.json()["username"], "bob");
		assert_eq!(reply.json()["text"], "persisted reply");
		let second_reply = api(port, "get-tweet", &[&second_reply_s]);
		assert_eq!(second_reply.json()["username"], "alice");
		assert_eq!(second_reply.json()["text"], "second reply");

		api(port, "signup", &["alice", "different"]).assert_error(400, "signup_failed");
		let login = api(port, "login", &["alice", "pw"]);
		let login_token = session_token(&login);
		assert_ne!(login_token, alice_token);
		assert_ne!(login_token, bob_token);

		// The persisted session tokens still work.
		let after_restart = api(port, "post-tweet", &[&alice_t, "after restart"]);
		let after_restart_id = tweet_id(&after_restart);
		assert!(![parent_id, reply_id, second_reply_id].contains(&after_restart_id));
		assert_eq!(
			timeline(&api(port, "global-timeline", &["10"])),
			vec![after_restart_id, second_reply_id, reply_id, parent_id]
		);
		assert_eq!(
			timeline(&api(port, "private-timeline", &[&alice_t, "10"])),
			vec![reply_id]
		);
		assert_eq!(
			timeline(&api(port, "private-timeline", &[&bob_t, "10"])),
			Vec::<u64>::new()
		);

		api(port, "logout", &[&alice_t]).assert_ok_empty();
		api(port, "private-timeline", &[&alice_t, "10"]).assert_error(401, "session_expired");
		timeline(&api(port, "private-timeline", &[&bob_t, "10"]));
		(login_token, after_restart_id)
	};

	{
		// A second restart also sees the logout, reply order and the new post.
		let server = Server::start(&db);
		let port = server.port();
		let alice_t = alice_token.to_string();
		let parent_s = parent_id.to_string();
		api(port, "private-timeline", &[&alice_t, "10"]).assert_error(401, "session_expired");
		let parent = api(port, "get-tweet", &[&parent_s]);
		assert_eq!(tweet_replies(&parent), vec![second_reply_id, reply_id]);
		assert_eq!(
			timeline(&api(port, "global-timeline", &["10"])),
			vec![after_restart_id, second_reply_id, reply_id, parent_id]
		);
		let login = api(port, "login", &["alice", "pw"]);
		let login_token = session_token(&login);
		assert_ne!(login_token, login_token_after_restart);
		assert_ne!(login_token, alice_token);
		assert_ne!(login_token, bob_token);
	}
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
		classic_css.header("content-type"),
		Some("text/css; charset=utf-8")
	);
	assert_eq!(
		classic_css.text(),
		std::fs::read_to_string(root.join("classic/style.css")).unwrap()
	);

	let classic_js = get(port, "/classic/app.js");
	assert_eq!(classic_js.status, 200);
	assert!(
		classic_js
			.header("content-type")
			.unwrap()
			.contains("javascript")
	);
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
	let parent_id = tweet_id(&reply);
	let parent_id_s = parent_id.to_string();

	let fetched = api(port, "get-tweet", &[&parent_id_s]);
	assert_eq!(fetched.status, 200);
	fetched.assert_json_headers(true);
	let json = fetched.json();
	assert_eq!(json["username"], username);
	assert_eq!(json["text"], text);
	assert_eq!(json["likes"], 0);
	assert_eq!(json["replies"].as_array().unwrap().len(), 0);

	// CRLF-bearing reply text round-trips through post-reply.
	let reply_text = "first reply line\r\nsecond reply line";
	let reply_posted = api(port, "post-reply", &[&token, reply_text, &parent_id_s]);
	let reply_id = tweet_id(&reply_posted);
	assert_ne!(reply_id, parent_id);
	let reply_fetched = api(port, "get-tweet", &[&reply_id.to_string()]);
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
			 VALUES ('legacy', 'old tweet', 'followers-only', 'live', NULL);\
			 INSERT INTO posts (author, text, visibility, status, parent_id) \
			 VALUES ('legacy', 'old reply', 'followers-only', 'live', 1);\
			 INSERT INTO posts (author, text, visibility, status, parent_id) \
			 VALUES ('legacy', 'deleted tweet', 'everyone', 'deleted', NULL);\
			 INSERT INTO likes (post_id, username) VALUES (1, 'legacy');\
			 INSERT INTO sessions (id, username, status) \
			 VALUES (5, 'legacy', 'revoked');",
		)
		.unwrap();
	}
	let server = Server::start(&db);
	let port = server.port();

	let login = api(port, "login", &["legacy", "secret"]);
	assert_eq!(login.status, 200);
	login.assert_json_headers(true);
	let token_id = session_token(&login);
	assert_ne!(token_id, 5);
	let token = token_id.to_string();
	let existing_id = 1u64;
	let reply_id = 2u64;
	let deleted_id = 3u64;
	let existing_id_s = existing_id.to_string();
	let reply_id_s = reply_id.to_string();
	let deleted_id_s = deleted_id.to_string();
	let existing = api(port, "get-tweet", &[&token, &existing_id_s]);
	assert_eq!(existing.status, 200);
	existing.assert_json_headers(true);
	assert_eq!(existing.json()["text"], "old tweet");
	assert_eq!(tweet_likes(&existing), 1);
	assert_eq!(tweet_replies(&existing), vec![reply_id]);
	let reply = api(port, "get-tweet", &[&token, &reply_id_s]);
	assert_eq!(reply.status, 200);
	assert_eq!(reply.json()["text"], "old reply");
	api(port, "get-tweet", &[&deleted_id_s]).assert_error(401, "session_expired");
	api(port, "get-tweet", &[&token, &deleted_id_s]).assert_error(403, "access_denied");
	assert_eq!(
		timeline(&api(port, "private-timeline", &[&token, "10"])),
		vec![reply_id, existing_id]
	);

	// New posts continue after existing ids and appear first.
	let posted = api(port, "post-tweet", &[&token, "new tweet"]);
	let new_id = tweet_id(&posted);
	assert!(![existing_id, reply_id, deleted_id].contains(&new_id));
	assert_eq!(
		timeline(&api(port, "private-timeline", &[&token, "10"])),
		vec![new_id, reply_id, existing_id]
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
	let first_id = tweet_id(&first);
	let first_id_s = first_id.to_string();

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
	let unchanged = api(port, "get-tweet", &[&first_id_s]);
	assert_eq!(unchanged.status, 200);
	assert_eq!(unchanged.json()["text"], "stable");
	assert_eq!(
		timeline(&api(port, "global-timeline", &["10"])),
		vec![first_id]
	);

	{
		let mut conn = SqliteConnection::establish(db.to_str().unwrap()).expect("open sqlite");
		conn.batch_execute("DROP TRIGGER fail_boom;")
			.expect("drop failure trigger");
	}
	let retried = api(port, "post-tweet", &[&token, "after failure"]);
	let retried_id = tweet_id(&retried);
	assert_ne!(retried_id, first_id);
	assert_eq!(
		timeline(&api(port, "global-timeline", &["10"])),
		vec![retried_id, first_id]
	);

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

	let shared_view = api(port, "get-tweet", &[&shared.to_string()]);
	assert_eq!(shared_view.status, 200);
	shared_view.assert_json_headers(true);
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
