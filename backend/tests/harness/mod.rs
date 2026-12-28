//! Reusable network integration-test harness.
//!
//! [`Server`] launches the backend binary (`formal-twitter`) as a subprocess
//! against a temporary SQLite database, waits for readiness by polling the
//! `GET /` frontend route, and exposes a minimal zero-dependency HTTP/1.1
//! client ([`Server::get`] / [`Server::post`]) for integration tests. Every
//! future network test file reuses it via `mod harness;` (a directory under
//! `tests/` is shared code, not a test binary of its own).
//!
//! - [`Server::start`] creates a fresh, unique temp database (pid + counter,
//!   mirroring the `temp_db` pattern in `src/web.rs`) and removes the owned
//!   directory (including WAL `-wal`/`-shm` files) on drop.
//! - [`Server::start_with_path`] attaches to an existing database file, which
//!   the harness does *not* own — this is what restart/persistence tests build
//!   on: [`Server::stop`], then `start_with_path` on the same path.
//! - [`seed_session`] seeds an account and a session directly via
//!   `formal_twitter::db::establish` + `users::register` (the same pattern as
//!   the unit tests in `src/web.rs`). SQLite is single-writer, so seed before
//!   issuing any request that writes — in practice, right after `start` (or
//!   `stop`) and before the test's first HTTP request.
//! - [`seed_self_follow`] seeds the `World.follows` self-row
//!   (`follows username username ≡ true`) directly via `establish` +
//!   `follows::table`, so the user's own posts are readable through their
//!   personal timeline; seed it right after [`seed_session`].
//!
//! Each test gets its own port and database, so tests parallelize safely.
//!
//! Spec content: none new — the harness adds no spec functionality, so there
//! is nothing to prove about it in `ImplProofs.agda`. The smoke tests in
//! `tests/network.rs` exercise only behavior already covered by existing
//! proofs: `post-tweet-created-maps-to-tweet-id` and
//! `post-tweet-expired-maps-to-session-expired` (the `POST /api/post-tweet`
//! outcomes) and `published-post-survives-restart` (reentrant startup
//! preserves the stored `World`).

// Every test binary includes this module but uses only part of it (e.g. the
// timeline tests never restart the server), so items unused in a given binary
// are expected; clippy's dead_code lint fires on that subset.
#![allow(dead_code)]

use std::io::{Read, Write};
use std::net::{SocketAddr, TcpListener, TcpStream};
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::thread;
use std::time::{Duration, Instant};

use diesel::prelude::*;
use formal_twitter::db::establish;
use formal_twitter::schema::{follows, sessions};
use formal_twitter::sessions::SessionStatus;
use formal_twitter::users::register;

/// The loopback address the server binds to (passed to Rocket as
/// `ROCKET_ADDRESS`).
const HOST: &str = "127.0.0.1";
/// How long [`Server::launch`] waits for the server to answer `GET /`.
const READY_TIMEOUT: Duration = Duration::from_secs(30);
/// Poll interval of the readiness loop.
const POLL_INTERVAL: Duration = Duration::from_millis(50);
/// Socket read/write timeout for the harness's client side, so a half-open
/// connection cannot hang a test.
const IO_TIMEOUT: Duration = Duration::from_secs(10);

/// A backend server running as a subprocess against a SQLite database, with
/// a minimal HTTP/1.1 client.
///
/// RAII: dropping the [`Server`] kills the child and (for [`Server::start`])
/// removes the owned temp directory. [`Server::stop`] stops the child without
/// dropping it, which restart tests use before
/// [`Server::start_with_path`] on the same database.
pub struct Server {
	child: Child,
	db_path: PathBuf,
	addr: SocketAddr,
	/// The temp directory [`Server::start`] created, removed on drop; `None`
	/// for [`Server::start_with_path`], whose caller owns the database.
	owned_dir: Option<PathBuf>,
}

impl Server {
	/// Starts the server against a fresh, unique temp database, which the
	/// server owns and removes on drop.
	pub fn start() -> Server {
		// Unique per invocation (pid + counter), mirroring the `temp_db`
		// pattern in `src/web.rs`: parallel test threads and repeated runs
		// never collide with a leftover database.
		static COUNTER: AtomicU64 = AtomicU64::new(0);
		let n = COUNTER.fetch_add(1, Ordering::SeqCst);
		let dir =
			std::env::temp_dir().join(format!("formal-twitter-harness-{}-{n}", std::process::id()));
		std::fs::create_dir_all(&dir).expect("create temp dir");
		Server::launch(dir.join("test.db"), Some(dir))
	}

	/// Starts the server against an existing database file, which the harness
	/// does *not* own (the caller is responsible for it). This is what enables
	/// the restart/persistence tests: `stop`, then `start_with_path` on the
	/// same path — the reentrant startup preserves the stored data.
	pub fn start_with_path(db_path: &Path) -> Server {
		Server::launch(db_path.to_path_buf(), None)
	}

	/// The database file the server runs against (for [`seed_session`] and
	/// for restart tests).
	pub fn db_path(&self) -> &Path {
		&self.db_path
	}

	/// `GET path` over a fresh connection.
	pub fn get(&self, path: &str) -> Response {
		self.request("GET", path, &[], "")
	}

	/// `POST path` with the given content type and body over a fresh
	/// connection.
	pub fn post(&self, path: &str, content_type: &str, body: &str) -> Response {
		self.request(
			"POST",
			path,
			&[
				("Content-Type", content_type.to_string()),
				("Content-Length", body.len().to_string()),
			],
			body,
		)
	}

	/// Stops the server (kill + wait). For restart tests: `stop`, then
	/// [`Server::start_with_path`] on the same database.
	pub fn stop(&mut self) {
		let _ = self.child.kill();
		let _ = self.child.wait();
	}

	fn request(
		&self,
		method: &str,
		path: &str,
		headers: &[(&str, String)],
		body: &str,
	) -> Response {
		let stream = TcpStream::connect(self.addr)
			.unwrap_or_else(|e| panic!("connect to {}: {e}", self.addr));
		self.exchange(stream, method, path, headers, body)
			.unwrap_or_else(|e| panic!("{method} {path}: {e}"))
	}

	/// Sends one HTTP/1.1 request over the given stream (`Connection: close`,
	/// so one connection per request) and reads the response to end-of-stream.
	fn exchange(
		&self,
		mut stream: TcpStream,
		method: &str,
		path: &str,
		headers: &[(&str, String)],
		body: &str,
	) -> std::io::Result<Response> {
		stream.set_read_timeout(Some(IO_TIMEOUT))?;
		stream.set_write_timeout(Some(IO_TIMEOUT))?;
		let mut request = String::new();
		request.push_str(method);
		request.push(' ');
		request.push_str(path);
		request.push_str(" HTTP/1.1\r\n");
		request.push_str(&format!("Host: {HOST}\r\n"));
		for (name, value) in headers {
			request.push_str(name);
			request.push_str(": ");
			request.push_str(value);
			request.push_str("\r\n");
		}
		request.push_str("Connection: close\r\n\r\n");
		request.push_str(body);
		stream.write_all(request.as_bytes())?;
		stream.flush()?;
		let mut raw = Vec::new();
		stream.read_to_end(&mut raw)?;
		parse_response(&raw)
	}

	/// Spawns the child and waits until it answers `GET /`.
	fn launch(db_path: PathBuf, owned_dir: Option<PathBuf>) -> Server {
		let port = free_port();
		let addr = format!("{HOST}:{port}")
			.parse::<SocketAddr>()
			.expect("parse the loopback address");
		let child = Command::new(env!("CARGO_BIN_EXE_formal-twitter"))
			.env("TWITTER_DB", &db_path)
			.env("ROCKET_ADDRESS", HOST)
			.env("ROCKET_PORT", port.to_string())
			// Keep `cargo test` output clean; failures surface via the exit
			// status (the readiness loop) or the readiness timeout.
			.stdin(Stdio::null())
			.stdout(Stdio::null())
			.stderr(Stdio::null())
			.spawn()
			.expect("spawn the backend binary");
		let mut server = Server {
			child,
			db_path,
			addr,
			owned_dir,
		};
		server.wait_ready();
		server
	}

	/// Polls `GET /` until the server answers or the deadline passes. On each
	/// failed attempt the child's exit status is checked: if the process died
	/// early (bad database path, port race), the test fails fast with the exit
	/// status instead of spinning until the timeout.
	fn wait_ready(&mut self) {
		let deadline = Instant::now() + READY_TIMEOUT;
		loop {
			let ready = TcpStream::connect(self.addr)
				.ok()
				.and_then(|stream| self.exchange(stream, "GET", "/", &[], "").ok())
				.is_some();
			if ready {
				return;
			}
			if let Ok(Some(status)) = self.child.try_wait() {
				panic!("the server exited before becoming ready: {status}");
			}
			if Instant::now() >= deadline {
				panic!(
					"the server did not become ready within {READY_TIMEOUT:?} on {}",
					self.addr
				);
			}
			thread::sleep(POLL_INTERVAL);
		}
	}
}

impl Drop for Server {
	fn drop(&mut self) {
		// `stop` may already have reaped the child; killing a reaped child is
		// a no-op error here.
		let _ = self.child.kill();
		let _ = self.child.wait();
		if let Some(dir) = &self.owned_dir {
			// Removes the database file together with its `-wal`/`-shm` files.
			let _ = std::fs::remove_dir_all(dir);
		}
	}
}

/// A parsed HTTP/1.1 response.
pub struct Response {
	pub status: u16,
	/// Header names are lowercased.
	pub headers: Vec<(String, String)>,
	pub body: String,
}

impl Response {
	pub fn status_code(&self) -> u16 {
		self.status
	}

	pub fn body_str(&self) -> &str {
		&self.body
	}

	/// Looks a header up by (lowercased) name.
	pub fn header(&self, name: &str) -> Option<&str> {
		self.headers
			.iter()
			.find(|(header, _)| header == name)
			.map(|(_, value)| value.as_str())
	}
}

/// A free port: bind the loopback on port 0, read the assigned port, and drop
/// the listener. The tiny TOCTOU window is covered by the readiness loop's
/// early-exit detection: if another process grabs the port in between, the
/// child exits and the test fails fast with its exit status.
fn free_port() -> u16 {
	let listener = TcpListener::bind((HOST, 0)).expect("bind an ephemeral port");
	listener.local_addr().expect("local address").port()
}

/// Parses a full HTTP/1.1 response (read to end-of-stream; the harness always
/// sends `Connection: close`, so the server closes after the response).
/// Handles `Content-Length` bodies and — defensively — `Transfer-Encoding:
/// chunked`. Returns [`Err`] on input that is not a well-formed response (an
/// empty read, no header/body separator, or an unparseable status line), so
/// the readiness loop can treat a half-started server as "not ready".
fn parse_response(raw: &[u8]) -> std::io::Result<Response> {
	let invalid =
		|message: &str| std::io::Error::new(std::io::ErrorKind::InvalidData, message.to_string());
	let Some(sep) = raw.windows(4).position(|window| window == b"\r\n\r\n") else {
		return Err(invalid("no header/body separator in the response"));
	};
	let (head, body_bytes) = raw.split_at(sep + 4);
	let head = String::from_utf8_lossy(head);
	let mut lines = head.split("\r\n");
	let status_line = match lines.next() {
		Some(line) => line,
		None => return Err(invalid("no status line")),
	};
	let status: u16 = match status_line
		.split_whitespace()
		.nth(1)
		.and_then(|code| code.parse().ok())
	{
		Some(status) => status,
		None => return Err(invalid("unparseable status line")),
	};
	let mut headers = Vec::new();
	for line in lines {
		if line.is_empty() {
			continue;
		}
		if let Some((name, value)) = line.split_once(':') {
			headers.push((name.trim().to_lowercase(), value.trim().to_string()));
		}
	}
	let chunked = headers
		.iter()
		.any(|(name, value)| name == "transfer-encoding" && value.eq_ignore_ascii_case("chunked"));
	let body = if chunked {
		dechunk(body_bytes)
	} else {
		String::from_utf8_lossy(body_bytes).into_owned()
	};
	Ok(Response {
		status,
		headers,
		body,
	})
}

/// Decodes a `Transfer-Encoding: chunked` body: `<hex-size>\r\n<data>\r\n`
/// chunks terminated by a zero-size chunk. Chunk extensions (`;...`) carry no
/// data and are ignored.
fn dechunk(bytes: &[u8]) -> String {
	let mut out = Vec::new();
	let mut rest = bytes;
	loop {
		let line_end = rest
			.windows(2)
			.position(|window| window == b"\r\n")
			.unwrap_or(rest.len());
		let size_line = std::str::from_utf8(&rest[..line_end]).unwrap_or("");
		let size = usize::from_str_radix(size_line.split(';').next().unwrap_or("").trim(), 16)
			.unwrap_or(0);
		rest = rest.get(line_end.min(rest.len())..).unwrap_or(&[]);
		if size == 0 {
			break;
		}
		// Skip the CRLF that terminates the size line.
		if rest.len() >= 2 {
			rest = &rest[2..];
		}
		let end = size.min(rest.len());
		out.extend_from_slice(&rest[..end]);
		rest = &rest[end..];
		// Skip the CRLF that terminates the chunk data.
		if rest.len() >= 2 {
			rest = &rest[2..];
		}
	}
	String::from_utf8_lossy(&out).into_owned()
}

/// Seeds the database at `db_path` with `username` (registered with the
/// default `everyone` visibility) and a session with the given id and status
/// (`active` ⇒ `active`, otherwise `revoked`).
///
/// Built on `formal_twitter::db::establish` + `users::register` — the same
/// pattern as the unit tests in `src/web.rs`. SQLite is single-writer: call
/// this before issuing any request that writes — in practice, right after
/// [`Server::start`] (or after [`Server::stop`]) and before the test's first
/// HTTP request; the harness opens its own connection, and no other
/// connection holds a write lock at that point.
pub fn seed_session(db_path: &Path, username: &str, session_id: i64, active: bool) {
	let mut conn = establish(db_path).expect("establish the database for seeding");
	register(&mut conn, username, "secret").expect("register the account");
	diesel::insert_into(sessions::table)
		.values((
			sessions::id.eq(session_id),
			sessions::username.eq(username),
			sessions::status.eq(if active {
				SessionStatus::Active
			} else {
				SessionStatus::Revoked
			}),
		))
		.execute(&mut conn)
		.expect("seed the session");
}

/// Seeds the `World.follows` self-row (`follows username username ≡ true`)
/// directly in the database, before the test's first HTTP write (SQLite is
/// single-writer — see [`seed_session`]).
///
/// The personal timeline lists a post only when the session user follows its
/// author (`follows-post-author`, `spec/Twitter.agda:364`), and a user's own
/// tweet is readable only if that user follows themselves. `register` does not
/// create such a row: `Step.create-account` (`spec/Twitter.agda:468`) constrains
/// `World.follows` only for pairs of users other than the new username. The
/// self-follow is legal — `Step.follow-user` (`spec/Twitter.agda:653`) only
/// requires that the follower have a valid session — so seeding it directly is
/// spec-compliant and needs no production change.
pub fn seed_self_follow(db_path: &Path, username: &str) {
	let mut conn = establish(db_path).expect("establish the database for seeding");
	diesel::insert_into(follows::table)
		.values((
			follows::follower.eq(username),
			follows::followee.eq(username),
		))
		.execute(&mut conn)
		.expect("seed the self-follow");
}
