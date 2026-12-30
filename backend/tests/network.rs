//! Runs the real server and talks to it over TCP, sending requests exactly as
//! `to-request` in `spec/Interface.agda` frames them.

use std::{
	env, fs,
	io::{Read, Write},
	net::{TcpListener, TcpStream},
	path::{Path, PathBuf},
	process::{Child, Command, Stdio},
	sync::atomic::{AtomicU32, Ordering},
	thread,
	time::{Duration, Instant},
};

use quickcheck::{Arbitrary, Gen};
use serde_json::{Value, json};

/// A directory for one test's database, removed at the end.
struct TempDir(PathBuf);

impl TempDir {
	fn new() -> Self {
		static COUNT: AtomicU32 = AtomicU32::new(0);
		let n = COUNT.fetch_add(1, Ordering::Relaxed);
		let dir = env::temp_dir().join(format!("formal-twitter-{}-{n}", std::process::id()));
		fs::create_dir_all(&dir).unwrap();
		Self(dir)
	}
}

impl Drop for TempDir {
	fn drop(&mut self) {
		let _ = fs::remove_dir_all(&self.0);
	}
}

struct Server {
	process: Child,
	port: u16,
}

impl Drop for Server {
	/// SIGKILL: the server gets no chance to tidy up.
	fn drop(&mut self) {
		let _ = self.process.kill();
		let _ = self.process.wait();
	}
}

struct Reply {
	head: String,
	body: String,
}

impl Reply {
	fn status(&self) -> &str {
		self.head
			.lines()
			.next()
			.unwrap()
			.strip_prefix("HTTP/1.1 ")
			.unwrap()
	}

	fn header(&self, name: &str) -> Option<&str> {
		self.head.lines().find_map(|line| {
			let (key, value) = line.split_once(": ")?;
			key.eq_ignore_ascii_case(name).then_some(value)
		})
	}

	#[track_caller]
	fn is(&self, status: &str, body: &str) {
		assert_eq!((self.status(), &*self.body), (status, body));
	}

	#[track_caller]
	fn is_ok(&self) {
		self.is("200 OK", "");
	}

	#[track_caller]
	fn is_denied(&self) {
		self.is("403 Forbidden", r#"{"error": "access_denied"}"#);
	}

	#[track_caller]
	fn is_expired(&self) {
		self.is("401 Unauthorized", r#"{"error": "session_expired"}"#);
	}

	#[track_caller]
	fn json(&self) -> Value {
		assert_eq!(self.status(), "200 OK", "{}", self.body);
		serde_json::from_str(&self.body).unwrap()
	}
}

impl Server {
	fn start(db: &Path) -> Self {
		Self::start_with_timeout(db, "86400")
	}

	fn start_with_timeout(db: &Path, seconds: &str) -> Self {
		// Another process may grab the free port before the server does.
		for _ in 0..5 {
			let free = TcpListener::bind("127.0.0.1:0").unwrap();
			let port = free.local_addr().unwrap().port();
			drop(free);
			let process = Command::new(env!("CARGO_BIN_EXE_formal-twitter"))
				.env("FORMAL_TWITTER_DB", db)
				.env("FORMAL_TWITTER_SESSION_TIMEOUT", seconds)
				.env("ROCKET_ADDRESS", "127.0.0.1")
				.env("ROCKET_PORT", port.to_string())
				.env("ROCKET_LOG_LEVEL", "off")
				.stdout(Stdio::null())
				.spawn()
				.unwrap();
			let mut server = Self { process, port };
			let deadline = Instant::now() + Duration::from_secs(20);
			while Instant::now() < deadline && server.process.try_wait().unwrap().is_none() {
				if TcpStream::connect(("127.0.0.1", port)).is_ok() {
					return server;
				}
				thread::sleep(Duration::from_millis(10));
			}
		}
		panic!("the server does not start");
	}

	fn send(&self, request: &str) -> Reply {
		let mut stream = TcpStream::connect(("127.0.0.1", self.port)).unwrap();
		stream
			.set_read_timeout(Some(Duration::from_secs(20)))
			.unwrap();
		stream.write_all(request.as_bytes()).unwrap();
		let mut reply = vec![];
		let mut byte = [0];
		while !reply.ends_with(b"\r\n\r\n") {
			stream.read_exact(&mut byte).unwrap();
			reply.push(byte[0]);
		}
		let mut reply = Reply {
			head: String::from_utf8(reply).unwrap(),
			body: String::new(),
		};
		let length = reply.header("Content-Length").unwrap().parse().unwrap();
		let mut body = vec![0; length];
		stream.read_exact(&mut body).unwrap();
		reply.body = String::from_utf8(body).unwrap();
		reply
	}

	fn post_raw(&self, endpoint: &str, body: &str) -> Reply {
		self.send(&format!(
			"POST /api/{endpoint} HTTP/1.1\r\n\
			Host: localhost\r\n\
			Accept: application/json\r\n\
			Content-Type: text/plain; charset=utf-8\r\n\
			Content-Length: {}\r\n\r\n{body}",
			body.len()
		))
	}

	fn post(&self, endpoint: &str, fields: &[&str]) -> Reply {
		let body: String = fields.iter().map(|field| format!("{field}\r\n")).collect();
		self.post_raw(endpoint, &body)
	}

	/// Signs up and logs in, returning the token.
	fn join(&self, user: &str) -> String {
		self.post("signup", &[user, "hunter2"]).is_ok();
		self.login(user)
	}

	fn login(&self, user: &str) -> String {
		string(&self.post("login", &[user, "hunter2"]).json()["session_token"])
	}

	fn tweet(&self, token: &str, text: &str) -> String {
		string(&self.post("post-tweet", &[token, text]).json()["tweet_id"])
	}

	fn reply(&self, token: &str, text: &str, parent: &str) -> String {
		string(&self.post("post-reply", &[token, text, parent]).json()["tweet_id"])
	}

	#[track_caller]
	fn timeline(&self, endpoint: &str, fields: &[&str], expected: &[&str]) {
		self.post(endpoint, fields).is(
			"200 OK",
			&format!(r#"{{"timeline": [{}]}}"#, expected.join(", ")),
		);
	}
}

fn string(value: &Value) -> String {
	value.as_str().unwrap().to_owned()
}

fn with_server(test: impl FnOnce(&Server)) {
	let dir = TempDir::new();
	test(&Server::start(&dir.0.join("test.db")));
}

#[test]
fn accounts_and_sessions() {
	with_server(|s| {
		s.post("signup", &["alice", "hunter2"]).is_ok();
		let taken = r#"{"error": "signup_failed"}"#;
		s.post("signup", &["alice", "other"])
			.is("400 Bad Request", taken);

		let failed = r#"{"error": "login_failed"}"#;
		s.post("login", &["alice", "wrong"])
			.is("401 Unauthorized", failed);
		s.post("login", &["nobody", "hunter2"])
			.is("401 Unauthorized", failed);

		let (first, second) = (s.login("alice"), s.login("alice"));
		assert_ne!(first, second);
		s.post("logout", &[&first]).is_ok();
		s.post("logout", &[&first]).is_expired();
		s.post("post-tweet", &[&first, "hi"]).is_expired();
		s.tweet(&second, "still here");
	});
}

#[test]
fn every_endpoint_checks_the_session() {
	with_server(|s| {
		let alice = s.join("alice");
		let id = s.tweet(&alice, "hi");
		// The last one does not fit in any integer type.
		for token in ["0", "1234567890", &"9".repeat(60)] {
			s.post("post-tweet", &[token, "text"]).is_expired();
			s.post("post-reply", &[token, "text", &id]).is_expired();
			s.post("delete-tweet", &[token, &id]).is_expired();
			s.post("like-tweet", &[token, &id]).is_expired();
			s.post("unlike-tweet", &[token, &id]).is_expired();
			s.post("follow-user", &[token, "alice"]).is_expired();
			s.post("unfollow-user", &[token, "alice"]).is_expired();
			s.post("get-tweet", &[token, &id]).is_expired();
			s.post("global-timeline", &[token, "10"]).is_expired();
			s.post("private-timeline", &[token, "10"]).is_expired();
			s.post("logout", &[token]).is_expired();
		}
	});
}

#[test]
fn tweets_replies_and_likes() {
	with_server(|s| {
		let (alice, bob) = (s.join("alice"), s.join("bob"));
		let id = s.tweet(&alice, "hello");
		s.post("like-tweet", &[&alice, &id]).is_ok();
		s.post("like-tweet", &[&bob, &id]).is_ok();
		s.post("like-tweet", &[&bob, &id]).is_ok();
		let first = s.reply(&bob, "first", &id);
		let second = s.reply(&alice, "second", &id);

		let expected = format!(
			r#"{{"username": "alice", "text": "hello", "likes": 2, "replies": [{second}, {first}]}}"#
		);
		s.post("get-tweet", &[&id]).is("200 OK", &expected);
		s.post("get-tweet", &[&bob, &id]).is("200 OK", &expected);

		s.post("unlike-tweet", &[&bob, &id]).is_ok();
		s.post("unlike-tweet", &[&bob, &id]).is_ok();
		assert_eq!(s.post("get-tweet", &[&id]).json()["likes"], json!(1));
	});
}

#[test]
fn missing_and_deleted_tweets() {
	with_server(|s| {
		let (alice, bob) = (s.join("alice"), s.join("bob"));
		let id = s.tweet(&alice, "oops");
		s.post("delete-tweet", &[&bob, &id]).is_denied();
		s.post("delete-tweet", &[&alice, &id]).is_ok();
		s.timeline("global-timeline", &["10"], &[]);
		for id in [&id, "999", &"9".repeat(60)] {
			s.post("get-tweet", &[&alice, id]).is_denied();
			s.post("like-tweet", &[&alice, id]).is_denied();
			s.post("unlike-tweet", &[&alice, id]).is_denied();
			s.post("post-reply", &[&alice, "text", id]).is_denied();
			// Without a session, failed-access is the only step there is.
			s.post("get-tweet", &[id]).is_expired();
		}
		s.post("delete-tweet", &[&alice, "999"]).is_denied();
	});
}

#[test]
fn timelines() {
	with_server(|s| {
		let (alice, bob) = (s.join("alice"), s.join("bob"));
		let a = s.tweet(&alice, "a");
		let b = s.tweet(&bob, "b");
		let c = s.reply(&alice, "c", &b);
		s.timeline("global-timeline", &["10"], &[&c, &b, &a]);
		s.timeline("global-timeline", &["2"], &[&c, &b]);
		s.timeline("global-timeline", &[&bob, "2"], &[&c, &b]);
		s.timeline("global-timeline", &["0"], &[]);
		s.timeline("global-timeline", &[&"9".repeat(60)], &[&c, &b, &a]);

		s.timeline("private-timeline", &[&bob, "10"], &[]);
		s.post("follow-user", &[&bob, "alice"]).is_ok();
		s.post("follow-user", &[&bob, "not registered"]).is_ok();
		s.timeline("private-timeline", &[&bob, "10"], &[&c, &a]);
		s.timeline("private-timeline", &[&bob, "1"], &[&c]);
		s.post("unfollow-user", &[&bob, "alice"]).is_ok();
		s.timeline("private-timeline", &[&bob, "10"], &[]);
	});
}

#[test]
fn responses_have_the_specified_headers() {
	with_server(|s| {
		let check = |reply: &Reply, content_type, cache_control| {
			assert_eq!(reply.header("Content-Type"), content_type);
			assert_eq!(reply.header("Cache-Control"), cache_control);
			assert!(reply.header("Date").is_some());
		};
		let json = Some("application/json");
		let no_store = Some("no-store");
		let ok = s.post("signup", &["alice", "hunter2"]);
		check(&ok, None, None);
		assert_eq!(ok.header("Content-Length"), Some("0"));
		let login = s.post("login", &["alice", "hunter2"]);
		check(&login, json, no_store);
		let alice = string(&login.json()["session_token"]);
		check(&s.post("post-tweet", &[&alice, "hi"]), json, None);
		check(&s.post("get-tweet", &["1"]), json, no_store);
		check(&s.post("global-timeline", &["1"]), json, no_store);
		check(&s.post("get-tweet", &["2"]), json, None);
	});
}

#[test]
fn any_text_survives_the_round_trip() {
	with_server(|s| {
		let mut g = Gen::new(40);
		let alice = s.join("alice");
		for i in 0..60 {
			// Usernames are a field of their own line.
			let user = format!("{i}{}", String::arbitrary(&mut g).replace('\r', ""));
			let text = Vec::<String>::arbitrary(&mut g).join("\r\n") + "\"\\\0\u{1F}é🦀";
			let token = s.join(&user);
			let id = s.tweet(&token, &text);
			let reply = s.reply(&token, &text, &id);
			for id in [&id, &reply] {
				let tweet = s.post("get-tweet", &[&alice, id]).json();
				assert_eq!(tweet["username"], json!(user));
				assert_eq!(tweet["text"], json!(text));
			}
		}
	});
}

#[test]
fn malformed_requests_are_rejected() {
	with_server(|s| {
		let alice = s.join("alice");
		let bad = |reply: Reply| assert_eq!(reply.status(), "400 Bad Request");
		bad(s.post_raw("logout", &alice)); // unterminated
		bad(s.post("logout", &["-1"]));
		bad(s.post("logout", &[""]));
		bad(s.post("post-tweet", &[&alice]));
		bad(s.post("post-reply", &[&alice, "1"]));
		bad(s.post("get-tweet", &["one"]));
		bad(s.post("get-tweet", &[&alice, "1", "2"]));
		bad(s.post("global-timeline", &[&alice, "+1"]));
		bad(s.post("login", &["alice"]));
		assert_eq!(s.post("nonsense", &[]).status(), "404 Not Found");
		let huge = "x".repeat(2 << 20);
		let length = huge.len();
		let head = "POST /api/post-tweet HTTP/1.1\r\nHost: localhost\r\n";
		// Only the part up to the limit is sent, so that nothing is left unread.
		let request = format!(
			"{head}Content-Length: {length}\r\n\r\n{}",
			&huge[..=1 << 20]
		);
		assert_eq!(s.send(&request).status(), "413 Payload Too Large");
		s.tweet(&alice, "unharmed");
	});
}

#[test]
fn frontends_are_served() {
	with_server(|s| {
		let get = |path: &str| s.send(&format!("GET {path} HTTP/1.1\r\nHost: localhost\r\n\r\n"));
		assert_eq!(get("/").header("Location"), Some("/modern/index.html"));
		for ui in ["classic", "modern"] {
			let index = get(&format!("/{ui}/index.html"));
			assert_eq!(index.status(), "200 OK");
			assert!(index.body.contains("<title>"));
			assert_eq!(get(&format!("/{ui}/app.js")).status(), "200 OK");
			assert_eq!(get(&format!("/{ui}/style.css")).status(), "200 OK");
		}
		assert_eq!(get("/modern/secret").status(), "404 Not Found");
	});
}

#[test]
fn state_survives_being_killed() {
	let dir = TempDir::new();
	let db = dir.0.join("test.db");
	let server = Server::start(&db);
	let (alice, bob) = (server.join("alice"), server.join("bob"));
	let id = server.tweet(&alice, "durable");
	server.post("like-tweet", &[&bob, &id]).is_ok();
	server.post("follow-user", &[&bob, "alice"]).is_ok();
	server.post("logout", &[&alice]).is_ok();
	drop(server);

	let server = Server::start(&db);
	server
		.post("signup", &["alice", "x"])
		.is("400 Bad Request", r#"{"error": "signup_failed"}"#);
	server.post("logout", &[&alice]).is_expired();
	server.timeline("private-timeline", &[&bob, "10"], &[&id]);
	assert_eq!(server.post("get-tweet", &[&id]).json()["likes"], json!(1));
	assert_ne!(server.tweet(&bob, "new"), id);
}

#[test]
fn servers_can_share_a_database() {
	let dir = TempDir::new();
	let db = dir.0.join("test.db");
	let servers = [Server::start(&db), Server::start(&db)];
	let alice = servers[0].join("alice");
	let mut ids: Vec<String> = thread::scope(|scope| {
		let clients: Vec<_> = (0..8)
			.map(|i| {
				let (server, alice) = (&servers[i % 2], &alice);
				scope.spawn(move || {
					let tweet = |n: i32| server.tweet(alice, &n.to_string());
					(0..10).map(tweet).collect::<Vec<_>>()
				})
			})
			.collect();
		clients
			.into_iter()
			.flat_map(|client| client.join().unwrap())
			.collect()
	});
	ids.sort_by_key(|id| std::cmp::Reverse(id.parse::<u64>().unwrap()));
	let expected: Vec<_> = ids.iter().map(String::as_str).collect();
	for server in &servers {
		server.timeline("global-timeline", &["1000"], &expected);
	}
}

#[test]
fn followers_only_accounts_in_an_existing_database() {
	let dir = TempDir::new();
	let db = dir.0.join("test.db");
	drop(Server::start(&db));
	// The API has no way to set this, but the specification has the notion.
	let mut conn =
		<diesel::SqliteConnection as diesel::Connection>::establish(db.to_str().unwrap()).unwrap();
	diesel::connection::SimpleConnection::batch_execute(
		&mut conn,
		"INSERT INTO accounts VALUES ('alice', 'hunter2', TRUE)",
	)
	.unwrap();
	drop(conn);

	let s = Server::start(&db);
	let (alice, bob, eve) = (s.login("alice"), s.join("bob"), s.join("eve"));
	s.post("follow-user", &[&bob, "alice"]).is_ok();
	let id = s.tweet(&alice, "secret");
	// The reply of a public account to it is just as private.
	let reply = s.reply(&bob, "psst", &id);
	s.post("follow-user", &[&eve, "nobody"]).is_ok();
	for id in [&id, &reply] {
		s.post("get-tweet", &[&eve, id]).is_denied();
		s.post("like-tweet", &[&eve, id]).is_denied();
		s.post("get-tweet", &[id]).is_expired();
	}
	assert_eq!(s.post("get-tweet", &[&bob, &id]).json()["text"], "secret");
	s.timeline("global-timeline", &["10"], &[]);
	s.timeline("global-timeline", &[&eve, "10"], &[]);
	s.timeline("global-timeline", &[&bob, "10"], &[&id]);
}

#[test]
fn sessions_time_out() {
	let dir = TempDir::new();
	let db = dir.0.join("test.db");
	let server = Server::start_with_timeout(&db, "2");
	let alice = server.join("alice");
	let deadline = Instant::now() + Duration::from_secs(20);
	while server.post("global-timeline", &[&alice, "1"]).status() == "200 OK" {
		assert!(Instant::now() < deadline, "the session never times out");
		thread::sleep(Duration::from_millis(100));
	}
	server.post("global-timeline", &[&alice, "1"]).is_expired();
	server
		.post("signup", &["alice", "x"])
		.is("400 Bad Request", r#"{"error": "signup_failed"}"#);
}
