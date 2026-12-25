use std::fs;
use std::io::{Read, Write};
use std::net::TcpStream;
use std::path::PathBuf;
use std::sync::{Arc, Barrier};
use std::thread;
use std::time::Duration;

use formal_twitter::accounts::{Account, AccountStore, SqliteAccountStore};
use formal_twitter::server::{ServerConfig, start_server};
use formal_twitter::visibility::Visibility;

const SIGNUP_FAILED_BODY: &[u8] = b"{\"error\": \"signup_failed\"}";
const MALFORMED_BODY: &[u8] = b"{\"error\": \"malformed_request\"}";

struct TempDatabase {
	dir: PathBuf,
}

impl TempDatabase {
	fn new(label: &str) -> Self {
		let dir = std::env::temp_dir().join(format!(
			"formal-twitter-network-{label}-{}-{}",
			std::process::id(),
			std::thread::current().name().unwrap_or("test")
		));
		let _ = fs::remove_dir_all(&dir);
		fs::create_dir_all(&dir).expect("create temporary database directory");
		Self { dir }
	}

	fn path(&self) -> PathBuf {
		self.dir.join("twitter.sqlite3")
	}
}

impl Drop for TempDatabase {
	fn drop(&mut self) {
		let _ = fs::remove_dir_all(&self.dir);
	}
}

struct RawResponse {
	status: u16,
	content_type: Option<String>,
	body: Vec<u8>,
}

fn send_raw(port: u16, method: &str, path: &str, body: &[u8]) -> RawResponse {
	let mut stream = TcpStream::connect(("127.0.0.1", port)).expect("connect to test server");
	stream
		.set_read_timeout(Some(Duration::from_secs(10)))
		.expect("set read timeout");
	stream
		.set_write_timeout(Some(Duration::from_secs(10)))
		.expect("set write timeout");

	let head = format!(
		"{method} {path} HTTP/1.1\r\nHost: 127.0.0.1\r\nContent-Type: text/plain; charset=utf-8\r\nContent-Length: {}\r\nConnection: close\r\n\r\n",
		body.len()
	);
	stream
		.write_all(head.as_bytes())
		.expect("write request headers");
	stream.write_all(body).expect("write request body");
	stream.flush().expect("flush request");

	let mut raw = Vec::new();
	stream.read_to_end(&mut raw).expect("read raw response");
	parse_raw_response(&raw)
}

fn parse_raw_response(raw: &[u8]) -> RawResponse {
	let header_end = raw
		.windows(4)
		.position(|window| window == b"\r\n\r\n")
		.expect("HTTP response header terminator");
	let header = std::str::from_utf8(&raw[..header_end]).expect("UTF-8 HTTP headers");
	let body = raw[header_end + 4..].to_vec();

	let mut lines = header.split("\r\n");
	let status = lines
		.next()
		.expect("status line")
		.split_whitespace()
		.nth(1)
		.expect("status code")
		.parse()
		.expect("numeric status code");
	let content_type = lines.find_map(|line| {
		let (name, value) = line.split_once(':')?;
		if name.eq_ignore_ascii_case("content-type") {
			Some(value.trim().to_owned())
		} else {
			None
		}
	});

	RawResponse {
		status,
		content_type,
		body,
	}
}

fn assert_ok_empty(response: &RawResponse) {
	assert_eq!(response.status, 200);
	assert!(response.body.is_empty());
}

fn assert_signup_failed(response: &RawResponse) {
	assert_eq!(response.status, 400);
	assert_eq!(response.content_type.as_deref(), Some("application/json"));
	assert_eq!(response.body.as_slice(), SIGNUP_FAILED_BODY);
}

fn assert_malformed(response: &RawResponse) {
	assert_eq!(response.status, 400);
	assert_eq!(response.content_type.as_deref(), Some("application/json"));
	assert_eq!(response.body.as_slice(), MALFORMED_BODY);
}

#[test]
fn signup_network_success_duplicate_and_malformed_requests() {
	let temp = TempDatabase::new("basic");
	let handle = start_server(ServerConfig {
		database_path: temp.path(),
		port: 0,
	})
	.expect("start server");
	let port = handle.port();

	let created = send_raw(port, "POST", "/api/signup", b"alice\nsecret\n");
	assert_ok_empty(&created);

	let duplicate = send_raw(port, "POST", "/api/signup", b"alice\nother\n");
	assert_signup_failed(&duplicate);

	let malformed_bodies: [(&[u8], &str); 3] = [
		(b"malformed_line_count\n", "malformed_line_count"),
		(b"malformed_framing\npassword", "malformed_framing"),
		(b"malformed_utf8\n\xFF\n", "malformed_utf8"),
	];
	for (body, username) in malformed_bodies {
		let malformed = send_raw(port, "POST", "/api/signup", body);
		assert_malformed(&malformed);

		let body = format!("{username}\npassword\n");
		let created = send_raw(port, "POST", "/api/signup", body.as_bytes());
		assert_ok_empty(&created);
	}

	handle.shutdown();
}

#[test]
fn signup_network_oversized_body_is_malformed_and_creates_no_account() {
	let temp = TempDatabase::new("oversized");
	let handle = start_server(ServerConfig {
		database_path: temp.path(),
		port: 0,
	})
	.expect("start server");
	let port = handle.port();

	let mut body = b"oversized\n".to_vec();
	body.resize(16 * 1024 * 1024 + 1, b'x');
	let response = send_raw(port, "POST", "/api/signup", &body);
	assert_malformed(&response);

	let created = send_raw(port, "POST", "/api/signup", b"oversized\nsecret\n");
	assert_ok_empty(&created);
	handle.shutdown();
}

#[test]
fn signup_network_concurrent_signups_yield_one_success_and_one_duplicate() {
	let temp = TempDatabase::new("concurrent");
	let handle = start_server(ServerConfig {
		database_path: temp.path(),
		port: 0,
	})
	.expect("start server");
	let port = handle.port();
	let barrier = Arc::new(Barrier::new(2));

	let mut responses: Vec<RawResponse> = thread::scope(|scope| {
		let mut workers = Vec::new();
		for password in ["first", "second"] {
			let barrier = Arc::clone(&barrier);
			workers.push(scope.spawn(move || {
				let body = format!("race_user\n{password}\n");
				barrier.wait();
				send_raw(port, "POST", "/api/signup", body.as_bytes())
			}));
		}
		workers
			.into_iter()
			.map(|worker| worker.join().expect("client thread"))
			.collect()
	});
	responses.sort_by_key(|response| response.status);

	assert_eq!(responses.len(), 2);
	assert_eq!(responses[0].status, 200);
	assert!(responses[0].body.is_empty());
	assert_eq!(responses[1].status, 400);
	assert_eq!(
		responses[1].content_type.as_deref(),
		Some("application/json")
	);
	assert_eq!(responses[1].body.as_slice(), SIGNUP_FAILED_BODY);

	handle.shutdown();

	let store = SqliteAccountStore::open(temp.path()).expect("reopen database after concurrency");
	let stored = store
		.account_at("race_user")
		.expect("load concurrent account")
		.expect("winning account persisted");
	assert!(
		stored.password == "first" || stored.password == "second",
		"stored password must be one of the racing submissions"
	);
	assert_eq!(stored.default_visibility, Visibility::Everyone);
}

#[test]
fn signup_network_restart_same_database_keeps_account_and_rejects_duplicate() {
	let temp = TempDatabase::new("restart");
	let database_path = temp.path();

	{
		let handle = start_server(ServerConfig {
			database_path: database_path.clone(),
			port: 0,
		})
		.expect("start first server");
		let created = send_raw(
			handle.port(),
			"POST",
			"/api/signup",
			b"durable\nfirst-pass\n",
		);
		assert_ok_empty(&created);
		handle.shutdown();
	}

	{
		let store = SqliteAccountStore::open(&database_path).expect("open persisted database");
		assert_eq!(
			store.account_at("durable"),
			Ok(Some(Account {
				password: "first-pass".to_owned(),
				default_visibility: Visibility::Everyone,
			}))
		);
	}

	{
		let handle = start_server(ServerConfig {
			database_path: database_path.clone(),
			port: 0,
		})
		.expect("restart server on same database");
		let duplicate = send_raw(
			handle.port(),
			"POST",
			"/api/signup",
			b"durable\nsecond-pass\n",
		);
		assert_signup_failed(&duplicate);
		handle.shutdown();
	}

	{
		let store = SqliteAccountStore::open(&database_path).expect("reopen persisted database");
		assert_eq!(
			store.account_at("durable"),
			Ok(Some(Account {
				password: "first-pass".to_owned(),
				default_visibility: Visibility::Everyone,
			}))
		);
	}
}
