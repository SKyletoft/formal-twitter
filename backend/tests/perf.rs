//! Performance tests: spawn the real server and measure end-to-end
//! request latency through the HTTP interface. Bounds are deliberately
//! loose (a slow shared CI box must not flake); the printed averages
//! guide optimisation work.

use std::collections::HashSet;
use std::io::{Read, Write};
use std::net::{Shutdown, TcpListener, TcpStream};
use std::process::{Child, Command, Stdio};
use std::time::{Duration, Instant};

use diesel::Connection;
use diesel::RunQueryDsl;
use diesel::sql_query;
use diesel::sqlite::SqliteConnection;

#[derive(diesel::QueryableByName)]
struct CountRow {
	#[diesel(sql_type = diesel::sql_types::BigInt)]
	n: i64,
}

const BIN: &str = env!("CARGO_BIN_EXE_formal-twitter");

struct Server {
	child: Child,
	port: u16,
	db_path: String,
}

impl Server {
	fn start() -> Server {
		// The port probe has an inherent TOCTOU race — the port can be taken
		// between the probe bind and the child binding it — so retry on a
		// fresh port if the server dies before serving.
		for _ in 0..3 {
			let listener = TcpListener::bind("127.0.0.1:0").unwrap();
			let port = listener.local_addr().unwrap().port();
			drop(listener);
			let db_path = format!("/tmp/formal-twitter-perf-{}.sqlite", port);
			for suffix in ["", "-wal", "-shm"] {
				let _ = std::fs::remove_file(format!("{db_path}{suffix}"));
			}
			let child = Command::new(BIN)
				.arg("--db")
				.arg(&db_path)
				.arg("--port")
				.arg(port.to_string())
				.arg("--frontend")
				.arg("/tmp/formal-twitter-perf-no-frontend")
				.stdout(Stdio::null())
				.stderr(Stdio::null())
				.spawn()
				.expect("spawn server");
			let mut server = Server {
				child,
				port,
				db_path,
			};
			// A bare TCP connect only proves the listener exists; probe with
			// a real request (as the integration suite does) so the server
			// is actually serving before the first measurement.
			let deadline = Instant::now() + Duration::from_secs(20);
			loop {
				if probe_ready(server.port) {
					return server;
				}
				// The server died before serving: retry on a fresh port
				// (the Drop impl cleans up the files).
				if server.child.try_wait().ok().flatten().is_some() {
					break;
				}
				assert!(Instant::now() < deadline, "server never became ready");
				std::thread::sleep(Duration::from_millis(50));
			}
		}
		panic!("perf server never became ready on any attempted port");
	}

	fn post(&self, path: &str, body: &str) -> (u16, String) {
		let mut stream = TcpStream::connect(("127.0.0.1", self.port)).unwrap();
		stream
			.set_read_timeout(Some(Duration::from_secs(30)))
			.unwrap();
		let request = format!(
			"POST /api/{path} HTTP/1.1\r\nHost: 127.0.0.1\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{}",
			body.len(),
			body
		);
		stream.write_all(request.as_bytes()).unwrap();
		let mut raw = Vec::new();
		stream.read_to_end(&mut raw).unwrap();
		let _ = stream.shutdown(Shutdown::Both);
		let text = String::from_utf8_lossy(&raw).into_owned();
		let status = text
			.lines()
			.next()
			.and_then(|line| line.split(' ').nth(1))
			.and_then(|s| s.parse().ok())
			.unwrap_or(0);
		let body = text
			.split_once("\r\n\r\n")
			.map(|(_, b)| b)
			.unwrap_or("")
			.to_string();
		(status, body)
	}
}

impl Drop for Server {
	fn drop(&mut self) {
		let _ = self.child.kill();
		let _ = self.child.wait();
		for suffix in ["", "-wal", "-shm"] {
			let _ = std::fs::remove_file(format!("{}{}", self.db_path, suffix));
		}
	}
}

fn crlf(lines: &[&str]) -> String {
	let mut s = lines.join("\r\n");
	s.push_str("\r\n");
	s
}

/// Parse a string-valued JSON field from a flat response body.
fn json_str(body: &str, key: &str) -> String {
	let needle = format!("\"{key}\":\"");
	body.split_once(&needle)
		.unwrap_or_else(|| panic!("field {key} missing from {body}"))
		.1
		.split('"')
		.next()
		.unwrap()
		.to_string()
}

/// Run a scalar `SELECT COUNT(*) AS n ...` against a server database through
/// a fresh connection, proving the row was committed to disk.
fn db_count(db_path: &str, sql: &str) -> i64 {
	let mut conn = SqliteConnection::establish(db_path).expect("open server db for assertion");
	sql_query("PRAGMA busy_timeout = 5000")
		.execute(&mut conn)
		.expect("set busy_timeout");
	sql_query(sql)
		.get_result::<CountRow>(&mut conn)
		.unwrap_or_else(|e| panic!("query failed ({e}): {sql}"))
		.n
}

/// One readiness probe: a real HTTP request whose transient IO errors
/// (reset/refused while the server is coming up) count as "not ready".
/// Any complete HTTP response proves the server is serving.
fn probe_ready(port: u16) -> bool {
	let Ok(mut stream) = TcpStream::connect(("127.0.0.1", port)) else {
		return false;
	};
	let _ = stream.set_read_timeout(Some(Duration::from_secs(10)));
	let request = "POST /api/post-tweet HTTP/1.1\r\nHost: 127.0.0.1\r\nContent-Length: 0\r\nConnection: close\r\n\r\n";
	if stream.write_all(request.as_bytes()).is_err() {
		return false;
	}
	let mut raw = Vec::new();
	if stream.read_to_end(&mut raw).is_err() {
		return false;
	}
	let _ = stream.shutdown(Shutdown::Both);
	raw.starts_with(b"HTTP/1.1 ")
}

/// Writes must reach the database before they are served: every timed
/// post-tweet is immediately followed by an anonymous get-tweet read-back
/// that must observe the new tweet, and every write is confirmed in the
/// database through a separate connection before the next request starts.
#[test]
fn write_then_read_throughput() {
	const N: u32 = 200;
	let server = Server::start();

	assert_eq!(server.post("signup", &crlf(&["perf", "pw"])).0, 200);
	let (_, body) = server.post("login", &crlf(&["perf", "pw"]));
	let token = json_str(&body, "session_token");

	let mut writes = Duration::ZERO;
	let mut readbacks = Duration::ZERO;
	for i in 0..N {
		let text = format!("perf tweet {i}");
		let start = Instant::now();
		let (status, body) = server.post("post-tweet", &crlf(&[&token, &text]));
		writes += start.elapsed();
		assert_eq!(status, 200, "post {i}");
		let pid = json_str(&body, "tweet_id");

		// The response is only allowed after the commit: a separate SQLite
		// connection must see the row right now.
		assert_eq!(
			db_count(
				&server.db_path,
				&format!("SELECT COUNT(*) AS n FROM posts WHERE id = '{pid}'"),
			),
			1,
			"post {i} was served before it was committed"
		);

		let start = Instant::now();
		let (status, read_body) = server.post("get-tweet", &crlf(&[&pid]));
		readbacks += start.elapsed();
		assert_eq!(status, 200, "read back {i}");
		assert!(
			read_body.contains(&text),
			"read back wrong tweet {i}: {read_body}"
		);
	}

	let start = Instant::now();
	for _ in 0..N {
		assert_eq!(
			server.post("global-timeline", &crlf(&[&token, "10"])).0,
			200
		);
	}
	let reads = start.elapsed();

	let write_ms = writes.as_secs_f64() * 1000.0 / N as f64;
	let readback_ms = readbacks.as_secs_f64() * 1000.0 / N as f64;
	let read_ms = reads.as_secs_f64() * 1000.0 / N as f64;
	eprintln!("perf: {N} writes in {writes:?} ({write_ms:.2} ms/req)");
	eprintln!("perf: {N} read-backs in {readbacks:?} ({readback_ms:.2} ms/req)");
	eprintln!("perf: {N} reads in {reads:?} ({read_ms:.2} ms/req)");

	// Loose bounds: generous headroom so shared/slow machines do not
	// flake, but tight enough to catch a pathological regression
	// (e.g. an N^2 query or a cache thrash).
	assert!(
		write_ms < 250.0,
		"write latency regressed: {write_ms:.2} ms/req"
	);
	assert!(
		readback_ms < 250.0,
		"read-back latency regressed: {readback_ms:.2} ms/req"
	);
	assert!(
		read_ms < 250.0,
		"read latency regressed: {read_ms:.2} ms/req"
	);
}

/// A burst of concurrent clients must not deadlock or corrupt state:
/// the database stays consistent and every request completes. Each client
/// gets its own account, so the burst exercises concurrent writes across
/// accounts, not just one session row.
#[test]
fn concurrent_clients() {
	const CLIENTS: u32 = 8;
	const PER_CLIENT: u32 = 25;
	static SHOWN: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
	let server = Server::start();

	let tokens: Vec<String> = (0..CLIENTS)
		.map(|c| {
			let user = format!("burst{c}");
			assert_eq!(server.post("signup", &crlf(&[&user, "pw"])).0, 200);
			let (_, body) = server.post("login", &crlf(&[&user, "pw"]));
			json_str(&body, "session_token")
		})
		.collect();

	let start = Instant::now();
	let mut handles = Vec::new();
	for c in 0..CLIENTS {
		let port = server.port;
		let token = tokens[c as usize].clone();
		handles.push(std::thread::spawn(move || {
			let mut ok = 0;
			let mut ids = Vec::new();
			for i in 0..PER_CLIENT {
				let text = format!("burst {c}-{i}");
				let mut stream = match TcpStream::connect(("127.0.0.1", port)) {
					Ok(s) => s,
					Err(_) => continue,
				};
				stream.set_read_timeout(Some(Duration::from_secs(30))).unwrap();
				let body = crlf(&[&token, &text]);
				let request = format!(
					"POST /api/post-tweet HTTP/1.1\r\nHost: 127.0.0.1\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{}",
					body.len(),
					body
				);
				if stream.write_all(request.as_bytes()).is_err() {
					continue;
				}
				let mut raw = Vec::new();
				if stream.read_to_end(&mut raw).is_err() {
					continue;
				}
				let response = String::from_utf8_lossy(&raw).into_owned();
				if response.starts_with("HTTP/1.1 200") {
					let response_body = response
						.split_once("\r\n\r\n")
						.map(|(_, b)| b)
						.unwrap_or("");
					let id = json_str(response_body, "tweet_id");
					if !id.is_empty() {
						ids.push(id);
						ok += 1;
					}
				} else if !SHOWN.fetch_or(true, std::sync::atomic::Ordering::Relaxed) {
					eprintln!("perf: non-200 response:\n{response}");
				}
			}
			(ok, ids)
		}));
	}
	let mut total_ok = 0;
	let mut ids = HashSet::new();
	for h in handles {
		let (ok, thread_ids) = h.join().unwrap();
		total_ok += ok;
		ids.extend(thread_ids);
	}
	let elapsed = start.elapsed();
	eprintln!(
		"perf: {total_ok}/{} concurrent posts in {elapsed:?}",
		CLIENTS * PER_CLIENT
	);
	let expected = (CLIENTS * PER_CLIENT) as usize;
	assert_eq!(total_ok, expected);
	assert_eq!(ids.len(), expected, "duplicate tweet ids across the burst");
	assert_eq!(
		db_count(&server.db_path, "SELECT COUNT(*) AS n FROM posts"),
		expected as i64,
		"every burst post must be committed exactly once"
	);
}

/// Average milliseconds per request over `iters` requests; every request
/// must succeed.
fn avg_ms(iters: u32, mut f: impl FnMut() -> u16) -> f64 {
	let start = Instant::now();
	for _ in 0..iters {
		assert_eq!(f(), 200, "request failed during latency measurement");
	}
	start.elapsed().as_secs_f64() * 1000.0 / iters as f64
}

/// Seed `n` posts straight into the posts table. The crate is a binary, so
/// tests reach it over HTTP or raw SQL — this seeds far faster than the API
/// (the server is already running; WAL plus busy_timeout make the concurrent
/// write safe). Distribution pins the timeline query plans:
///  * only the *oldest* 100 posts are public — an anonymous timeline read
///    without the (visibility, status, seq) index must scan almost the whole
///    table to find its 20 matches, so the bound catches a missing index;
///  * 10% of posts are deleted;
///  * authors cycle a0..a19 so a reader following a1..a3 has a dense
///    personal timeline.
fn seed_posts(db_path: &str, n: u32) {
	let mut conn = SqliteConnection::establish(db_path).expect("open db for seeding");
	sql_query("PRAGMA busy_timeout = 5000")
		.execute(&mut conn)
		.expect("set busy_timeout");
	const CHUNK: u32 = 500;
	for start in (0..n).step_by(CHUNK as usize) {
		let end = (start + CHUNK).min(n);
		let mut rows = String::new();
		for i in start..end {
			if !rows.is_empty() {
				rows.push(',');
			}
			// visibility: 0 = everyone (only i < 100), 1 = followers-only;
			// status: 1 = deleted (every 10th post).
			let visibility = u32::from(i >= 100);
			let status = u32::from(i % 10 == 3);
			rows.push_str(&format!(
				"('{i}','a{}','tweet {i}',{visibility},{status},NULL,{i})",
				i % 20
			));
		}
		sql_query(format!(
			"INSERT INTO posts (id, author, text, visibility, status, parent, seq) VALUES {rows}"
		))
		.execute(&mut conn)
		.expect("seed posts");
	}
}

/// Timeline latency at 60k posts: the read paths must stay flat in the size
/// of the posts table. Two algorithmic bounds, calibrated from measurement
/// (indexed path ~0.3 ms/req including the HTTP floor; a full scan of the
/// table costs ~8 ms at this size) so the regression fails on any machine
/// and the indexed read passes with wide headroom:
///  * the anonymous global timeline — public posts are the *oldest* 100, so
///    without idx_posts_public the read scans almost the whole table;
///  * the ghost follower's personal timeline — an empty result set; without
///    idx_posts_author the read scans the whole table (a reader following
///    nobody is common, so this is the realistic regression catcher).
#[test]
fn timeline_scale_latency() {
	const POSTS: u32 = 60_000;
	const BOUND_MS: f64 = 5.0;
	const ITERS: u32 = 50;
	let server = Server::start();

	for user in ["r1", "r2"] {
		assert_eq!(server.post("signup", &crlf(&[user, "pw"])).0, 200);
	}
	let token = |user: &str| -> String {
		let (_, body) = server.post("login", &crlf(&[user, "pw"]));
		json_str(&body, "session_token")
	};
	let t1 = token("r1");
	let t2 = token("r2");
	// r1 follows three real authors (dense timeline); r2 follows a ghost
	// (empty timeline — the full-scan case).
	for followee in ["a1", "a2", "a3"] {
		assert_eq!(
			server
				.post("follow-user", &crlf(&[t1.as_str(), followee]))
				.0,
			200
		);
	}
	assert_eq!(
		server.post("follow-user", &crlf(&[t2.as_str(), "ghost"])).0,
		200
	);

	seed_posts(&server.db_path, POSTS);

	let anon = avg_ms(ITERS, || server.post("global-timeline", &crlf(&["20"])).0);
	let dense = avg_ms(ITERS, || {
		server
			.post("private-timeline", &crlf(&[t1.as_str(), "20"]))
			.0
	});
	let ghost = avg_ms(ITERS, || {
		server
			.post("private-timeline", &crlf(&[t2.as_str(), "20"]))
			.0
	});
	eprintln!(
		"perf: @ {POSTS} posts — anon {anon:.3} ms, dense personal {dense:.3} ms, ghost personal {ghost:.3} ms per req"
	);

	assert!(
		anon < BOUND_MS,
		"anon global timeline scans the posts table: {anon:.2} ms/req"
	);
	// Loose bound: catches gross regressions (N+1 queries, lock contention).
	assert!(
		dense < 25.0,
		"personal timeline regressed: {dense:.2} ms/req"
	);
	assert!(
		ghost < BOUND_MS,
		"ghost personal timeline scans the posts table: {ghost:.2} ms/req"
	);

	// Write-before-read at scale: the new post (signup default visibility is
	// everyone) must sit at the front of the anonymous global timeline
	// immediately.
	let (_, body) = server.post("post-tweet", &crlf(&[t1.as_str(), "scale check"]));
	let pid = json_str(&body, "tweet_id");
	let (_, body) = server.post("global-timeline", &crlf(&["20"]));
	assert!(
		body.contains(&pid),
		"fresh post missing from the global timeline"
	);
}
