use std::io::{Read, Write};
use std::net::{TcpListener, TcpStream};
use std::path::PathBuf;
use std::process::{Child, Command, Stdio};
use std::time::{Duration, Instant};

struct Server {
	child: Child,
}

impl Drop for Server {
	fn drop(&mut self) {
		let _ = self.child.kill();
		let _ = self.child.wait();
	}
}

fn free_port() -> u16 {
	let listener = TcpListener::bind("127.0.0.1:0").expect("ephemeral port binds");
	listener.local_addr().expect("local addr").port()
}

fn start_server(database: &PathBuf, port: u16) -> Server {
	let child = Command::new(env!("CARGO_BIN_EXE_formal-twitter"))
		.env("DATABASE_URL", database)
		.env("ROCKET_ADDRESS", "127.0.0.1")
		.env("ROCKET_PORT", port.to_string())
		.env("ROCKET_LOG_LEVEL", "off")
		.stdout(Stdio::null())
		.stderr(Stdio::null())
		.spawn()
		.expect("server starts");
	let mut server = Server { child };
	let deadline = Instant::now() + Duration::from_secs(10);
	loop {
		if let Ok(stream) = TcpStream::connect(("127.0.0.1", port)) {
			drop(stream);
			return server;
		}
		assert!(
			Instant::now() < deadline,
			"server did not listen on port {port}"
		);
		if let Ok(Some(status)) = server.child.try_wait() {
			panic!("server exited early with {status}");
		}
		std::thread::sleep(Duration::from_millis(20));
	}
}

fn request(port: u16) -> String {
	let mut stream = TcpStream::connect(("127.0.0.1", port)).expect("client connects");
	stream
		.write_all(b"GET / HTTP/1.1\r\nHost: 127.0.0.1\r\nConnection: close\r\n\r\n")
		.expect("request writes");
	let mut response = String::new();
	stream
		.read_to_string(&mut response)
		.expect("response reads");
	response
}

// Matches `migration-up-idempotent` by observing that the server can start
// against an existing persistent database file.
#[test]
fn server_starts_over_network_and_reuses_existing_database() {
	let database = std::env::temp_dir().join(format!(
		"formal-twitter-network-{}-{}.db",
		std::process::id(),
		free_port()
	));
	let _ = std::fs::remove_file(&database);

	for _ in 0..2 {
		let port = free_port();
		let _server = start_server(&database, port);
		let response = request(port);
		assert!(
			response.starts_with("HTTP/1.1 404"),
			"unexpected response: {response:?}"
		);
	}

	let _ = std::fs::remove_file(&database);
}
