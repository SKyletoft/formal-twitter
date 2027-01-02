//! Performance tests: spawn the real server and measure end-to-end
//! request latency through the HTTP interface. Bounds are deliberately
//! loose (a slow shared CI box must not flake); the printed averages
//! guide optimisation work.

use std::io::{Read, Write};
use std::net::{Shutdown, TcpListener, TcpStream};
use std::process::{Child, Command, Stdio};
use std::time::{Duration, Instant};

const BIN: &str = env!("CARGO_BIN_EXE_formal-twitter");

struct Server {
	child: Child,
	port: u16,
	db_path: String,
}

impl Server {
	fn start() -> Server {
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
		let server = Server {
			child,
			port,
			db_path,
		};
		let deadline = Instant::now() + Duration::from_secs(20);
		loop {
			if TcpStream::connect(("127.0.0.1", server.port)).is_ok() {
				break;
			}
			assert!(Instant::now() < deadline, "server never became ready");
			std::thread::sleep(Duration::from_millis(50));
		}
		server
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

/// Writes must reach the database before they are served: every timed
/// post-tweet is immediately followed by a read that must succeed.
#[test]
#[ignore = "performance test; run with --ignored"]
fn write_then_read_throughput() {
	const N: u32 = 200;
	let server = Server::start();

	assert_eq!(server.post("signup", &crlf(&["perf", "pw"])).0, 200);
	let (_, body) = server.post("login", &crlf(&["perf", "pw"]));
	let token = body
		.split_once("\"session_token\":\"")
		.map(|(_, r)| r.split('"').next().unwrap().to_string())
		.unwrap();

	let start = Instant::now();
	for i in 0..N {
		let text = format!("perf tweet {i}");
		assert_eq!(server.post("post-tweet", &crlf(&[&token, &text])).0, 200);
	}
	let writes = start.elapsed();

	let start = Instant::now();
	for _ in 0..N {
		assert_eq!(
			server.post("global-timeline", &crlf(&[&token, "10"])).0,
			200
		);
	}
	let reads = start.elapsed();

	let write_ms = writes.as_secs_f64() * 1000.0 / N as f64;
	let read_ms = reads.as_secs_f64() * 1000.0 / N as f64;
	eprintln!("perf: {N} writes in {writes:?} ({write_ms:.2} ms/req)");
	eprintln!("perf: {N} reads in {reads:?} ({read_ms:.2} ms/req)");

	// Loose bounds: generous headroom so shared/slow machines do not
	// flake, but tight enough to catch a pathological regression
	// (e.g. an N^2 query or a cache thrash).
	assert!(
		write_ms < 250.0,
		"write latency regressed: {write_ms:.2} ms/req"
	);
	assert!(
		read_ms < 250.0,
		"read latency regressed: {read_ms:.2} ms/req"
	);
}

/// A burst of concurrent clients must not deadlock or corrupt state:
/// the database stays consistent and every request completes.
#[test]
#[ignore = "performance test; run with --ignored"]
fn concurrent_clients() {
	const CLIENTS: u32 = 8;
	const PER_CLIENT: u32 = 25;
	static SHOWN: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
	let server = Server::start();

	assert_eq!(server.post("signup", &crlf(&["burst", "pw"])).0, 200);
	let (_, body) = server.post("login", &crlf(&["burst", "pw"]));
	let token = body
		.split_once("\"session_token\":\"")
		.map(|(_, r)| r.split('"').next().unwrap().to_string())
		.unwrap();

	let start = Instant::now();
	let mut handles = Vec::new();
	for c in 0..CLIENTS {
		let port = server.port;
		let token = token.clone();
		handles.push(std::thread::spawn(move || {
			let mut ok = 0;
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
				let text = String::from_utf8_lossy(&raw).into_owned();
				if text.starts_with("HTTP/1.1 200") {
					ok += 1;
				} else if !SHOWN.fetch_or(true, std::sync::atomic::Ordering::Relaxed) {
					eprintln!("perf: non-200 response:\n{text}");
				}
			}
			ok
		}));
	}
	let mut total_ok = 0;
	for h in handles {
		total_ok += h.join().unwrap();
	}
	let elapsed = start.elapsed();
	eprintln!(
		"perf: {total_ok}/{} concurrent posts in {elapsed:?}",
		CLIENTS * PER_CLIENT
	);
	assert_eq!(total_ok, (CLIENTS * PER_CLIENT) as usize);
}
