//! Network integration tests for the authentication flow: signup, login and
//! logout over the wire, against a persistent database file.
//!
//! Every request goes out on the local Rocket client as the spec's
//! `to-request` (`Interface.agda:52`) body — the endpoint's lines joined by
//! `unlines-crlf` — and comes back as the JSON of the [`Outcome`] the
//! `Step` constructor `spec/Twitter.agda` prescribes. The flow runs over a
//! database *file* that is opened, migrated and served by one server
//! instance, closed, and reopened by another: the state the flow leaves
//! behind must live in the file, not in the connection (`db::connect` is
//! reentrant and never touches stored data, which is what makes a restart
//! observable).
//!
//! # What is wired here, and why
//!
//! `server::rocket()` mounts the thirteen routes but answers the *parsed
//! command* only — executing it against the database is a separate task
//! (`src/server.rs:28-30`). This crate therefore mounts the same routes over
//! the same production pieces, with the execution stage the wired server
//! will get: [`server::rebuild`] rebuilds the raw request, the production
//! [`parse_action`] decodes it, `Command::from` applies `from-input`
//! (`Interface.agda:346`), and the production [`step::step`] runs the
//! command on a `Mutex<SqliteConnection>` opened from the file. Nothing here
//! reimplements parsing or stepping. The answer on the wire is the spec's
//! own: [`wire_of`] is the `to-output ∘ to-response` equation of
//! `Interface.agda` — the status and JSON body `to-response` prescribes for
//! each `Outcome` — and [`Wire`] answers with it. The route table and the
//! parse-error mapping are mirrored from `server.rs`; the parity test
//! `the_mirrored_routes_are_the_production_routes` pins them against the
//! production `server::rocket()`, so the mirror cannot drift from it.
//!
//! # Proofs
//!
//! The wire half of the pipeline is `backend/ImplProofs.agda` section 9 (the
//! body parse) and section 10 (`wd-signup`, `wd-login`, `wd-logout`: the
//! signup and login bodies decode to `register`/`authenticate`, the logout
//! body to `revoke-token`); the step half is section 8 (`t-register-fresh`,
//! `t-register-duplicate`, `t-login-success`, `t-login-failed`, `t-logout`,
//! `t-access-inert`), and the flow-level invariants the properties below
//! check — a failed step leaves the world untouched, a revoked id stays
//! revoked and keeps answering `expired`, an issued session id was unused
//! before the step (`wf-fresh` and its preservation lemmas) — are section 11
//! (`wf-*`). The restart checks are transport contracts of the reentrancy
//! the loop requires (`boot-dbⁿ-idem`, `boot-preserves-data` in section 1),
//! not spec `∀`s.
//!
//! Session ids start at one: `AUTOINCREMENT` counts from one, so the model's
//! `next_sid` mirrors the stored ids one for one.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, OnceLock};

use diesel::QueryableByName;
use diesel::prelude::*;
use diesel::sql_query;
use diesel::sql_types::{Integer, Text};
use diesel::sqlite::SqliteConnection;
use quickcheck::{Arbitrary, Gen, quickcheck};
use rocket::data::{Data, ToByteUnit};
use rocket::http::{Header, Status};
use rocket::local::asynchronous::Client;
use rocket::request::Request;
use rocket::response::{Responder, Response};
use rocket::serde::json::Json;
use rocket::serde::json::{Value, serde_json};
use rocket::{Build, Rocket, State, routes};

use formal_twitter::db::connect;
use formal_twitter::request::{Action, LoginToken, ParseError, parse_action};
use formal_twitter::server::{self, ApiError, Raw};
use formal_twitter::step::{self, Command, Outcome};

/// The spec's postulated `unlines-crlf`, mirrored: a CRLF after every line.
fn unlines_crlf(lines: &[String]) -> String {
	let mut s = String::new();
	for line in lines {
		s.push_str(line);
		s.push_str("\r\n");
	}
	s
}

/// The body lines per endpoint, exactly the lists `to-request` of
/// `Interface.agda:52` joins (the mirror in `tests/server.rs`): the auth
/// flow only posts the four endpoints it needs.
fn body_lines(a: &Action) -> (&'static str, Vec<String>) {
	let n = |x: i32| x.to_string();
	match a {
		Action::PostTweet(..)
		| Action::PostReply(..)
		| Action::DeleteTweet(..)
		| Action::Like(..)
		| Action::Unlike(..)
		| Action::Follow(..)
		| Action::Unfollow(..)
		| Action::GetTweet(..)
		| Action::GlobalTimeline(..) => panic!("the auth flow posts none of these: {a:?}"),
		Action::PrivateTimeline(tk, len) => ("private-timeline", vec![n(tk.0), n(*len as i32)]),
		Action::Login(u, p) => ("login", vec![u.clone(), p.clone()]),
		Action::Logout(tk) => ("logout", vec![n(tk.0)]),
		Action::Signup(u, p) => ("signup", vec![u.clone(), p.clone()]),
	}
}

/// A database file that removes itself (and its WAL sidecars) on drop.
/// Integration tests are separate crates and cannot see the crate's
/// `#[cfg(test)]` `testutil::TempDb`, so this is a deliberate copy.
struct TempDb {
	path: PathBuf,
}

impl TempDb {
	fn new(tag: &str) -> Self {
		static COUNTER: AtomicUsize = AtomicUsize::new(0);
		let n = COUNTER.fetch_add(1, Ordering::SeqCst);
		let path = std::env::temp_dir().join(format!(
			"formal-twitter-{tag}-{}-{n}.sqlite3",
			std::process::id()
		));
		let _ = std::fs::remove_file(&path);
		Self { path }
	}
}

impl Drop for TempDb {
	fn drop(&mut self) {
		let _ = std::fs::remove_file(&self.path);
		let _ = std::fs::remove_file(with_suffix(&self.path, "-wal"));
		let _ = std::fs::remove_file(with_suffix(&self.path, "-shm"));
	}
}

fn with_suffix(path: &Path, suffix: &str) -> PathBuf {
	let mut s = path.as_os_str().to_os_string();
	s.push(suffix);
	PathBuf::from(s)
}

// ---------------------------------------------------------------------------
// The server under test: the auth flow's routes, executing on a file database
// ---------------------------------------------------------------------------

/// The status and JSON body `to-output ∘ to-response` of `Interface.agda`
/// prescribes for an [`Outcome`]: `success` is `ok` (200 and no body at
/// all), the failures answer the error bodies of `to-response` under their
/// own status, and the issued session and the timelines answer the JSON
/// objects `to-response` spells out — the session token as a quoted string,
/// exactly as `"{\"session_token\": \"" ++ show tk ++ "\"}"` writes it.
fn wire_of(outcome: &Outcome) -> (Status, Option<Value>) {
	match outcome {
		Outcome::Success => (Status::Ok, None),
		Outcome::Denied => (
			Status::Forbidden,
			Some(serde_json::json!({ "error": "access_denied" })),
		),
		Outcome::Expired => (
			Status::Unauthorized,
			Some(serde_json::json!({ "error": "session_expired" })),
		),
		Outcome::LoginFailed => (
			Status::Unauthorized,
			Some(serde_json::json!({ "error": "login_failed" })),
		),
		Outcome::SignupFailed => (
			Status::BadRequest,
			Some(serde_json::json!({ "error": "signup_failed" })),
		),
		Outcome::IssuedSession(sid) => (
			Status::Ok,
			Some(serde_json::json!({ "session_token": sid.to_string() })),
		),
		Outcome::ReturnedTimeline(xs) => (Status::Ok, Some(serde_json::json!({ "timeline": xs }))),
		Outcome::CreatedPost(pid) => (
			Status::Ok,
			Some(serde_json::json!({ "tweet_id": pid.to_string() })),
		),
		Outcome::ReturnedPost {
			author,
			text,
			likes,
			replies,
		} => (
			Status::Ok,
			Some(serde_json::json!({
				"username": author,
				"text": text,
				"likes": likes,
				"replies": replies,
			})),
		),
	}
}

/// The responder that answers with the wire contract: the status and the
/// JSON body [`wire_of`] prescribes, or no body at all for `ok`. The local
/// client reads the body back with `into_json`, which is `None` exactly for
/// the bodyless `ok` — the `Content-Length: 0` the spec writes is what the
/// server sends for it.
struct Wire {
	status: Status,
	body: Option<Value>,
}

impl<'r> Responder<'r, 'static> for Wire {
	fn respond_to(self, req: &'r Request<'_>) -> rocket::response::Result<'static> {
		match self.body {
			None => Response::build().status(self.status).ok(),
			Some(body) => (self.status, Json(body)).respond_to(req),
		}
	}
}

/// The status and JSON body a [`ParseError`] maps to, mirroring
/// `server.rs`: an unknown route is a 404, every other rejection a 400.
fn parse_error_response(e: ParseError) -> (Status, Json<ApiError>) {
	let (status, error, message) = match e {
		ParseError::BadRoute => (
			Status::NotFound,
			"BadRoute",
			"the route or method is not one of the thirteen API endpoints",
		),
		ParseError::MissingContentLength => (
			Status::BadRequest,
			"MissingContentLength",
			"the request has no Content-Length header",
		),
		ParseError::BadContentLength => (
			Status::BadRequest,
			"BadContentLength",
			"the body does not match the advertised Content-Length",
		),
		ParseError::TruncatedBody => (
			Status::BadRequest,
			"TruncatedBody",
			"the request ends before the advertised body",
		),
		ParseError::WrongFieldCount => (
			Status::BadRequest,
			"WrongFieldCount",
			"the body does not have the field count the endpoint expects",
		),
		ParseError::BadNumber => (
			Status::BadRequest,
			"BadNumber",
			"a numeric field is not a canonical decimal within the i32 bound",
		),
	};
	(status, Json(ApiError { error, message }))
}

/// One request: rebuild the raw text, parse it, run the command on the
/// database, and answer with the wire the outcome maps to. The connection is
/// locked for the synchronous step only — never across an `await`.
async fn execute(
	raw: Raw<'_>,
	data: Data<'_>,
	conn: &State<Arc<Mutex<SqliteConnection>>>,
) -> Result<Wire, (Status, Json<ApiError>)> {
	let req = raw.0;
	let uri = req.uri();
	let target = match uri.query() {
		Some(query) => format!("{}?{}", uri.path().as_str(), query.as_str()),
		None => uri.path().as_str().to_string(),
	};
	let body = match data.open(1.mebibytes()).into_string().await {
		Ok(capped) if capped.is_complete() => capped.into_inner(),
		Ok(_) => {
			return Err((
				Status::PayloadTooLarge,
				Json(ApiError {
					error: "BodyTooLarge",
					message: "the request body exceeds the accepted limit",
				}),
			));
		}
		Err(_) => {
			return Err((
				Status::BadRequest,
				Json(ApiError {
					error: "InvalidBody",
					message: "the request body is not valid UTF-8",
				}),
			));
		}
	};
	let request = server::rebuild(req.method(), &target, req.headers(), &body);
	let action = match parse_action(&request) {
		Ok(action) => action,
		Err(e) => return Err(parse_error_response(e)),
	};
	let outcome = {
		let mut conn = conn.lock().unwrap_or_else(|e| e.into_inner());
		match step::step(&mut conn, Command::from(action)) {
			Ok(outcome) => outcome,
			Err(e) => {
				eprintln!("the step failed: {e}");
				return Err((
					Status::InternalServerError,
					Json(ApiError {
						error: "StepFailed",
						message: "the database rejected the step",
					}),
				));
			}
		}
	};
	let (status, body) = wire_of(&outcome);
	Ok(Wire { status, body })
}

macro_rules! api_route {
	($name:ident, $route:literal) => {
		#[rocket::post($route, data = "<data>")]
		async fn $name(
			raw: Raw<'_>,
			data: Data<'_>,
			conn: &State<Arc<Mutex<SqliteConnection>>>,
		) -> Result<Wire, (Status, Json<ApiError>)> {
			execute(raw, data, conn).await
		}
	};
}

api_route!(signup, "/api/signup");
api_route!(login, "/api/login");
api_route!(logout, "/api/logout");
api_route!(private_timeline, "/api/private-timeline");

/// The four endpoints the flow needs. `private-timeline` is here as the
/// *validity oracle*: an authenticated read answers a timeline exactly when
/// its session is `active` with an account behind it (`can-have-valid-session`),
/// and `expired` otherwise (`failed-access`).
fn auth_app() -> Rocket<Build> {
	rocket::build().mount("/", routes![signup, login, logout, private_timeline])
}

// ---------------------------------------------------------------------------
// The stored state, and the model of the spec it is compared against
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq, Eq)]
struct Stored {
	/// `accounts`: username → (password, `default-visibility`).
	accounts: BTreeMap<String, (String, i32)>,
	/// `sessions`: id → (username, revoked).
	sessions: BTreeMap<i32, (String, bool)>,
}

#[derive(QueryableByName)]
struct AccRow {
	#[diesel(sql_type = Text)]
	username: String,
	#[diesel(sql_type = Text)]
	password: String,
	#[diesel(sql_type = Integer)]
	default_visibility: i32,
}

#[derive(QueryableByName)]
struct SessRow {
	#[diesel(sql_type = Integer)]
	id: i32,
	#[diesel(sql_type = Text)]
	username: String,
	#[diesel(sql_type = Integer)]
	revoked: i32,
}

/// The stored state, read off the tables through a connection of its own —
/// what the reader sees is what the file holds, not what the server cached.
fn stored(conn: &mut SqliteConnection) -> Stored {
	let accounts: Vec<AccRow> =
		sql_query("SELECT username, password, default_visibility FROM accounts ORDER BY username")
			.load(conn)
			.expect("accounts are readable");
	let sessions: Vec<SessRow> =
		sql_query("SELECT id, username, revoked FROM sessions ORDER BY id")
			.load(conn)
			.expect("sessions are readable");
	Stored {
		accounts: accounts
			.into_iter()
			.map(|row| (row.username, (row.password, row.default_visibility)))
			.collect(),
		sessions: sessions
			.into_iter()
			.map(|row| (row.id, (row.username, row.revoked != 0)))
			.collect(),
	}
}

/// The model of the auth part of `spec/Twitter.agda`'s `Step`: an account is
/// a username and its password (stored with `everyone` visibility), a
/// session is an id, its user and its revoked flag, and ids are handed out by
/// a counter. Written from the `Step` constructors, not from the code.
#[derive(Clone, Debug, Default)]
struct AuthModel {
	accounts: BTreeMap<String, String>,
	sessions: BTreeMap<i32, (String, bool)>,
	next_sid: i32,
}

impl AuthModel {
	fn new() -> Self {
		Self {
			next_sid: 1,
			..Self::default()
		}
	}

	/// `can-have-valid-session`: the session is active and its user has an
	/// account.
	fn valid(&self, sid: i32) -> bool {
		self.sessions
			.get(&sid)
			.is_some_and(|(user, revoked)| !*revoked && self.accounts.contains_key(user))
	}

	/// `create-account` / `failed-create-account`.
	fn signup(&mut self, username: &str, password: &str) -> Outcome {
		if self.accounts.contains_key(username) {
			return Outcome::SignupFailed;
		}
		self.accounts
			.insert(username.to_string(), password.to_string());
		Outcome::Success
	}

	/// `login` / `failed-login-1` / `failed-login-2`.
	fn login(&mut self, username: &str, password: &str) -> Outcome {
		match self.accounts.get(username) {
			None => Outcome::LoginFailed,
			Some(stored) if stored != password => Outcome::LoginFailed,
			Some(_) => {
				let sid = self.next_sid;
				self.next_sid += 1;
				self.sessions.insert(sid, (username.to_string(), false));
				Outcome::IssuedSession(sid)
			}
		}
	}

	/// `logout` / `failed-access`: the row is kept and its flag flips.
	fn logout(&mut self, sid: i32) -> Outcome {
		match self.sessions.get_mut(&sid) {
			Some((_, revoked)) if !*revoked => {
				self.sessions.get_mut(&sid).unwrap().1 = true;
				Outcome::Success
			}
			_ => Outcome::Expired,
		}
	}

	/// The validity oracle: the flow publishes no post, so a valid session
	/// answers the empty timeline and an invalid one `expired`.
	fn read(&self, sid: i32) -> Outcome {
		if self.valid(sid) {
			Outcome::ReturnedTimeline(vec![])
		} else {
			Outcome::Expired
		}
	}

	fn stored(&self) -> Stored {
		Stored {
			accounts: self
				.accounts
				.iter()
				.map(|(u, p)| (u.clone(), (p.clone(), 0)))
				.collect(),
			sessions: self.sessions.clone(),
		}
	}
}

// ---------------------------------------------------------------------------
// One server instance over the file
// ---------------------------------------------------------------------------

/// A server instance over a persistent database file, with the local client
/// that dispatches to it and a reader connection of its own.
struct Flow {
	db: TempDb,
	client: Client,
	reader: Mutex<SqliteConnection>,
}

impl Flow {
	async fn launch(db: TempDb) -> Self {
		// Open (and migrate) the file before serving: reentrant, and the
		// state always starts from the existing database.
		let conn =
			connect(&db.path).unwrap_or_else(|e| panic!("cannot open {}: {e}", db.path.display()));
		let reader =
			connect(&db.path).unwrap_or_else(|e| panic!("cannot open {}: {e}", db.path.display()));
		let client = Client::tracked(auth_app().manage(Arc::new(Mutex::new(conn))))
			.await
			.expect("the local client cannot launch the flow server");
		Self {
			db,
			client,
			reader: Mutex::new(reader),
		}
	}

	async fn new(tag: &str) -> Self {
		Self::launch(TempDb::new(tag)).await
	}

	/// POST `body` to `/api/<route>`: the status and the JSON body. The
	/// local client does not synthesize `Content-Length`; a real client
	/// always sends it.
	async fn call(&self, route: &str, body: &str) -> (Status, Option<Value>) {
		let mut request = self.client.post(format!("/api/{route}"));
		request.add_header(Header::new("Content-Length", body.len().to_string()));
		let request = request.body(body);
		let response = request.dispatch().await;
		(response.status(), response.into_json::<Value>().await)
	}

	async fn signup(&self, username: &str, password: &str) -> (Status, Option<Value>) {
		let lines = vec![username.to_string(), password.to_string()];
		self.call("signup", &unlines_crlf(&lines)).await
	}

	async fn login(&self, username: &str, password: &str) -> (Status, Option<Value>) {
		let lines = vec![username.to_string(), password.to_string()];
		self.call("login", &unlines_crlf(&lines)).await
	}

	async fn logout(&self, sid: i32) -> (Status, Option<Value>) {
		let body = unlines_crlf(&[sid.to_string()]);
		self.call("logout", &body).await
	}

	async fn read(&self, sid: i32) -> (Status, Option<Value>) {
		let body = unlines_crlf(&[sid.to_string(), "10".to_string()]);
		self.call("private-timeline", &body).await
	}

	/// The stored state, through the reader connection.
	fn state(&self) -> Stored {
		let mut reader = self.reader.lock().unwrap_or_else(|e| e.into_inner());
		stored(&mut reader)
	}

	/// Shut the instance down, which closes its connection.
	async fn shutdown(self) {
		let rocket = self.client.terminate().await;
		drop(rocket);
	}

	/// Shut the instance down — which closes its connection — and serve the
	/// same file again from a fresh instance.
	async fn restart(self) -> Self {
		let rocket = self.client.terminate().await;
		drop(rocket);
		Self::launch(self.db).await
	}
}

/// Run a future on a dedicated runtime: the QuickCheck harness is synchronous
/// and the local client needs an async context.
fn run_sync<F: std::future::Future>(f: F) -> F::Output {
	static RUNTIME: OnceLock<rocket::tokio::runtime::Runtime> = OnceLock::new();
	RUNTIME
		.get_or_init(|| {
			rocket::tokio::runtime::Builder::new_multi_thread()
				.worker_threads(1)
				.enable_all()
				.build()
				.expect("cannot build the test runtime")
		})
		.block_on(f)
}

// ---------------------------------------------------------------------------
// The generated flow
// ---------------------------------------------------------------------------

/// The cast and the passwords the flow signs up and logs in with: a small
/// pool, so duplicates, wrong passwords and repeated logins all show up.
const USERS: [&str; 3] = ["alice", "bob", "carol"];
const PASSWORDS: [&str; 3] = ["pw0", "pw1", ""];

/// A session id the flow has issued, or one it has not (an out-of-range
/// index resolves to an unused id, the `failed-access` on `unused`).
fn sid_of(index: i32, sids: &[i32]) -> i32 {
	if index < 0 || index as usize >= sids.len() {
		9999
	} else {
		sids[index as usize]
	}
}

/// One step of the flow, with its session id as an index into the ids issued
/// so far.
#[derive(Clone, Debug)]
enum Cmd {
	Signup(usize, usize),
	Login(usize, usize),
	Logout(i32),
	Read(i32),
}

impl Cmd {
	fn to_action(&self, sids: &[i32]) -> Action {
		match self {
			Cmd::Signup(u, p) => Action::Signup(USERS[*u].to_string(), PASSWORDS[*p].to_string()),
			Cmd::Login(u, p) => Action::Login(USERS[*u].to_string(), PASSWORDS[*p].to_string()),
			Cmd::Logout(sid) => Action::Logout(LoginToken(sid_of(*sid, sids))),
			Cmd::Read(sid) => Action::PrivateTimeline(LoginToken(sid_of(*sid, sids)), 10),
		}
	}

	/// The same step through the model of the spec.
	fn apply(&self, model: &mut AuthModel, sids: &[i32]) -> Outcome {
		match self {
			Cmd::Signup(u, p) => model.signup(USERS[*u], PASSWORDS[*p]),
			Cmd::Login(u, p) => model.login(USERS[*u], PASSWORDS[*p]),
			Cmd::Logout(sid) => model.logout(sid_of(*sid, sids)),
			Cmd::Read(sid) => model.read(sid_of(*sid, sids)),
		}
	}
}

impl Arbitrary for Cmd {
	fn arbitrary(g: &mut Gen) -> Self {
		// Two thirds of the indices name an id the flow may have issued, the
		// rest an unused one.
		let sid = |g: &mut Gen| {
			if bool::arbitrary(g) {
				(i64::arbitrary(g).rem_euclid(6)) as i32 - 1
			} else {
				(usize::arbitrary(g) % 6) as i32
			}
		};
		match usize::arbitrary(g) % 4 {
			0 => Cmd::Signup(
				usize::arbitrary(g) % USERS.len(),
				usize::arbitrary(g) % PASSWORDS.len(),
			),
			1 => Cmd::Login(
				usize::arbitrary(g) % USERS.len(),
				usize::arbitrary(g) % PASSWORDS.len(),
			),
			2 => Cmd::Logout(sid(g)),
			_ => Cmd::Read(sid(g)),
		}
	}
}

/// A generated flow: the steps, and the point at which the database is
/// closed and reopened (`None` for a flow that never restarts).
#[derive(Clone, Debug)]
struct Scenario {
	actions: Vec<Cmd>,
	cut: Option<usize>,
}

impl Arbitrary for Scenario {
	fn arbitrary(g: &mut Gen) -> Self {
		let actions: Vec<Cmd> = (0..usize::arbitrary(g) % 12)
			.map(|_| Cmd::arbitrary(g))
			.collect();
		let cut = match actions.is_empty() {
			true => None,
			false => Some(usize::arbitrary(g) % actions.len()),
		};
		Scenario { actions, cut }
	}
}

// ---------------------------------------------------------------------------
// The lockstep runner
// ---------------------------------------------------------------------------

/// Drive a flow over the wire, one step at a time, and check every answer and
/// the stored state against the model. At `cut` the server instance is shut
/// down and a new one serves the same file, so everything after that point
/// runs on a database the flow has already left behind.
async fn run(sc: &Scenario, restart: bool) -> Result<(), String> {
	let mut flow = Flow::new("auth-flow").await;
	let mut model = AuthModel::new();
	let mut sids: Vec<i32> = Vec::new();

	for (i, cmd) in sc.actions.iter().enumerate() {
		if restart && sc.cut == Some(i) {
			flow = flow.restart().await;
			// The reopened file holds exactly what the flow stored: nothing
			// of it lived in the connection that just closed.
			let reopened = flow.state();
			if reopened != model.stored() {
				return Err(format!(
					"restart at {i}: the reopened database disagrees:\nstored {reopened:?}\nmodel {:?}",
					model.stored()
				));
			}
		}
		let action = cmd.to_action(&sids);
		let (route, lines) = body_lines(&action);
		let body = unlines_crlf(&lines);
		let before = flow.state();
		let expected = cmd.apply(&mut model, &sids);
		let ctx = format!("action {i} {cmd:?} over /api/{route}");
		let (status, json) = flow.call(route, &body).await;
		let (want_status, want_body) = wire_of(&expected);
		if status != want_status || json != want_body {
			return Err(format!(
				"{ctx}: answered {} {}, expected {} {}",
				status,
				render(&json),
				want_status,
				render(&want_body)
			));
		}
		// `login`'s premise `session-at before sid ≡ unused`: the id it
		// issues was not in the store before the step. Proof:
		// `wf-login-issues-unused` under the `wf-fresh` invariant.
		if let Outcome::IssuedSession(sid) = expected
			&& before.sessions.contains_key(&sid)
		{
			return Err(format!(
				"{ctx}: the session id {sid} was used before the step"
			));
		}
		if let Outcome::IssuedSession(sid) = expected {
			sids.push(sid);
		}
		// The stored world equals the modelled one after every step, which is
		// also what makes every `failed-*` constructor's "world unchanged"
		// clause hold: the model never changes it.
		let after = flow.state();
		if after != model.stored() {
			return Err(format!(
				"{ctx}: the worlds disagree after {expected:?}:\nstored {after:?}\nmodel {:?}",
				model.stored()
			));
		}
	}
	flow.shutdown().await;
	Ok(())
}

fn render(value: &Option<Value>) -> String {
	match value {
		Some(v) => v.to_string(),
		None => "no body".to_string(),
	}
}

// ---------------------------------------------------------------------------
// Properties (proofs in ImplProofs.agda sections 8, 10 and 11)
// ---------------------------------------------------------------------------

quickcheck! {
	/// The authentication flow over the wire: a random sequence of signup,
	/// login, logout and an authenticated read, dispatched over the local
	/// client to a server that executes on a database file. Every answer is
	/// the `Step` constructor the model prescribes, on the wire
	/// `to-output ∘ to-response` maps it to, every issued session id was
	/// unused before the step (`login`), the stored accounts and session
	/// rows equal the modelled ones after every step — so a `signup-failed`
	/// or a `login-failed` leaves the world unchanged, a revoked id stays
	/// used and invalid, and the read answers `expired` for every id that is
	/// not `active` with an account behind it (`failed-access`).
	/// Proofs: `wd-signup`, `wd-login`, `wd-logout`, `wd-private-timeline`
	/// (section 10) for the wire half, `t-register-fresh`,
	/// `t-register-duplicate`, `t-login-success`, `t-login-failed-no-account`,
	/// `t-login-failed`, `t-logout`, `t-access-inert` (section 8) and
	/// section 11: `wf-signup-failed-inert`, `wf-login-failed-inert`,
	/// `wf-login-wrong-inert`, the `wf-fresh` invariant with its three
	/// preservation lemmas, `wf-login-issues-unused`,
	/// `wf-login-next-unused`, `wf-logout-post`, `wf-logout-invalidates`,
	/// `wf-read-after-logout`, `wf-revoke-twice` for the steps.
	fn prop_auth_flow(sc: Scenario) -> bool {
		run_sync(run(&sc, false)).unwrap_or_else(|e| panic!("{e}"));
		true
	}

	/// The same flow with the database closed and reopened halfway: the new
	/// server instance reads the accounts and sessions the flow already left
	/// behind, and the rest of the sequence behaves exactly as if the restart
	/// had not happened. The reentrancy is the loop's contract
	/// (`boot-dbⁿ-idem`, `boot-preserves-data`, section 1); the steps after
	/// the restart are proved by the same lemmas as above.
	fn prop_auth_flow_restarts(sc: Scenario) -> bool {
		run_sync(run(&sc, true)).unwrap_or_else(|e| panic!("{e}"));
		true
	}
}

// ---------------------------------------------------------------------------
// Unit tests: the flow, endpoint by endpoint
// ---------------------------------------------------------------------------

/// The session id an `issued-session` answer carries: `to-response` quotes
/// the token, so the wire holds it as a JSON string.
fn issued_sid(json: &Option<Value>) -> i32 {
	json.as_ref()
		.expect("an issued session")
		.get("session_token")
		.expect("a session token")
		.as_str()
		.expect("a quoted session token")
		.parse()
		.expect("a session id")
}

#[rocket::async_test]
async fn signup_stores_the_account_and_a_duplicate_fails() {
	let flow = Flow::new("signup").await;
	// `create-account`: a fresh name is stored with `everyone` visibility,
	// and `to-output success = ok` answers 200 with no body at all.
	// Proof: `t-register-fresh` (section 8) on the `register` command
	// `wd-signup` decodes the body to.
	let (status, json) = flow.signup("alice", "pw").await;
	assert_eq!((status, json), (Status::Ok, None), "signup");
	let state = flow.state();
	assert_eq!(
		state.accounts,
		BTreeMap::from([("alice".to_string(), ("pw".to_string(), 0))])
	);
	assert!(state.sessions.is_empty());

	// `failed-create-account`: the duplicate answers `signup-failed` —
	// `to-output signup-failed = signup-error`, 400 with the error body —
	// and stores nothing. Proof: `t-register-duplicate`,
	// `wf-signup-failed-inert`.
	let (status, json) = flow.signup("alice", "other").await;
	assert_eq!(
		(status, json),
		(
			Status::BadRequest,
			Some(serde_json::json!({ "error": "signup_failed" }))
		),
		"duplicate signup"
	);
	assert_eq!(flow.state(), state);
	flow.shutdown().await;
}

#[rocket::async_test]
async fn login_issues_a_session_and_a_wrong_password_does_not() {
	let flow = Flow::new("login").await;
	flow.signup("alice", "pw").await;

	// `failed-login-1`: an unknown user — `to-output login-failed =
	// login-error`, 401 with the error body. Proof:
	// `t-login-failed-no-account`.
	let (status, json) = flow.login("bob", "pw").await;
	assert_eq!(
		(status, json),
		(
			Status::Unauthorized,
			Some(serde_json::json!({ "error": "login_failed" }))
		),
		"login unknown"
	);
	assert!(flow.state().sessions.is_empty());

	// `failed-login-2`: a wrong password. Proof: `t-login-failed`.
	let (status, json) = flow.login("alice", "nope").await;
	assert_eq!(
		(status, json),
		(
			Status::Unauthorized,
			Some(serde_json::json!({ "error": "login_failed" }))
		),
		"login wrong pw"
	);
	assert!(flow.state().sessions.is_empty());

	// `login`: a matching password issues a fresh session for that user —
	// `to-output (issued-session sid) = session-token sid`, the token as a
	// quoted string. Proof: `t-login-success`, `wf-login-issues-unused`,
	// `wf-login-next-unused`.
	let (status, json) = flow.login("alice", "pw").await;
	assert_eq!(
		(status, json),
		(
			Status::Ok,
			Some(serde_json::json!({ "session_token": "1" }))
		),
		"login"
	);
	let state = flow.state();
	assert_eq!(
		state.sessions,
		BTreeMap::from([(1, ("alice".to_string(), false))])
	);

	// The id is fresh: a second login for the same user gets the next one.
	let (status, json) = flow.login("alice", "pw").await;
	assert_eq!(
		(status, json),
		(
			Status::Ok,
			Some(serde_json::json!({ "session_token": "2" }))
		),
		"second login"
	);
	assert_eq!(flow.state().sessions.len(), 2);
	flow.shutdown().await;
}

#[rocket::async_test]
async fn a_valid_session_reads_the_private_timeline() {
	let flow = Flow::new("timeline").await;
	flow.signup("alice", "pw").await;
	let (_status, json) = flow.login("alice", "pw").await;
	let sid = issued_sid(&json);

	// The token the login issued is valid: an authenticated read answers a
	// timeline — `to-output (returned-timeline xs) = timeline xs`, 200 with
	// the JSON object. Proof: `can-have-valid-session` (spec) via
	// `t-access-inert` and `wd-private-timeline` for the body.
	let (status, json) = flow.read(sid).await;
	assert_eq!(
		(status, json),
		(Status::Ok, Some(serde_json::json!({ "timeline": [] }))),
		"private timeline"
	);
	flow.shutdown().await;
}

#[rocket::async_test]
async fn logout_revokes_the_session_and_it_stays_invalid() {
	let flow = Flow::new("logout").await;
	flow.signup("alice", "pw").await;
	let (_status, json) = flow.login("alice", "pw").await;
	let sid = issued_sid(&json);
	let before = flow.state();

	// `logout`: the row is kept and flips to `revoked`, and `success`
	// answers 200 with no body. Proof: `t-logout`, `wf-logout-post`.
	let (status, json) = flow.logout(sid).await;
	assert_eq!((status, json), (Status::Ok, None), "logout");
	let after = flow.state();
	assert_eq!(
		after.sessions,
		BTreeMap::from([(sid, ("alice".to_string(), true))])
	);
	assert_eq!(after.accounts, before.accounts);

	// `failed-access`: the revoked id no longer has a session behind it —
	// `to-output expired = outdated-login-token`, 401. Proof:
	// `wf-logout-invalidates`, `wf-read-after-logout`, `t-access-inert`.
	let (status, json) = flow.read(sid).await;
	assert_eq!(
		(status, json),
		(
			Status::Unauthorized,
			Some(serde_json::json!({ "error": "session_expired" }))
		),
		"read after logout"
	);

	// Logging out twice, and logging out an id that was never used, are both
	// `failed-access`. Proof: `wf-revoke-twice`, `t-access-inert`.
	let (status, json) = flow.logout(sid).await;
	assert_eq!(
		(status, json),
		(
			Status::Unauthorized,
			Some(serde_json::json!({ "error": "session_expired" }))
		),
		"logout twice"
	);
	let (status, json) = flow.logout(9999).await;
	assert_eq!(
		(status, json),
		(
			Status::Unauthorized,
			Some(serde_json::json!({ "error": "session_expired" }))
		),
		"logout unused"
	);
	assert_eq!(flow.state(), after);
	flow.shutdown().await;
}

#[rocket::async_test]
async fn a_password_with_crlf_survives_the_round_trip() {
	let flow = Flow::new("crlf").await;
	// The password line may itself contain CRLF: `unlines-crlf` puts a CRLF
	// after every line and the parser's remainder logic recovers the rest.
	// Proof: `rt-user-pass` (section 9), composed by `wd-signup`/`wd-login`
	// (section 10).
	let password = "a\r\nb";
	let (status, json) = flow.signup("alice", password).await;
	assert_eq!((status, json), (Status::Ok, None), "signup");
	assert_eq!(
		flow.state().accounts,
		BTreeMap::from([("alice".to_string(), (password.to_string(), 0))])
	);
	let (status, json) = flow.login("alice", password).await;
	assert_eq!(status, Status::Ok);
	assert!(
		json.as_ref()
			.is_some_and(|j| j.get("session_token").is_some()),
		"{json:?}"
	);
	flow.shutdown().await;
}

#[rocket::async_test]
async fn the_flow_survives_closing_and_reopening_the_database() {
	let flow = Flow::new("restart").await;
	flow.signup("alice", "pw").await;
	let (_status, json) = flow.login("alice", "pw").await;
	let sid = issued_sid(&json);
	let (status, json) = flow.logout(sid).await;
	assert_eq!((status, json), (Status::Ok, None), "logout");
	let stored = flow.state();

	// A second instance over the same file: the connection closed, the file
	// still holds everything. Proof: the reentrancy contract
	// (`boot-dbⁿ-idem`, `boot-preserves-data`, section 1); the steps below
	// are the section 8 lemmas again.
	let flow = flow.restart().await;
	assert_eq!(flow.state(), stored);

	// The account is still there, so a fresh login works and issues a new id.
	let (status, json) = flow.login("alice", "pw").await;
	let fresh = issued_sid(&json);
	assert_eq!(
		(status, json),
		(
			Status::Ok,
			Some(serde_json::json!({ "session_token": "2" }))
		),
		"login after restart"
	);
	// The revoked id stayed revoked across the restart.
	let (status, json) = flow.read(sid).await;
	assert_eq!(
		(status, json),
		(
			Status::Unauthorized,
			Some(serde_json::json!({ "error": "session_expired" }))
		),
		"read after restart"
	);
	// The new one is valid.
	let (status, json) = flow.read(fresh).await;
	assert_eq!(
		(status, json),
		(Status::Ok, Some(serde_json::json!({ "timeline": [] }))),
		"read the new session"
	);
	assert_eq!(flow.state().accounts.len(), 1);
	flow.shutdown().await;
}

#[rocket::async_test]
async fn a_duplicate_signup_still_fails_after_the_database_is_reopened() {
	let flow = Flow::new("signup-restart").await;
	flow.signup("alice", "pw").await;
	let stored = flow.state();

	// Close the instance and serve the same file again: the reopened
	// database holds exactly what the flow stored. Proof: the reentrancy
	// contract (`boot-dbⁿ-idem`, `boot-preserves-data`, section 1).
	let flow = flow.restart().await;
	assert_eq!(flow.state(), stored);

	// `failed-create-account` on the reopened database: the duplicate still
	// answers `signup-failed` — the account table the second instance reads
	// is the one the flow left behind, so the premise `username ∈ accounts`
	// holds across the restart, and nothing is stored. Proof:
	// `t-register-duplicate`, `wf-signup-failed-inert`.
	let (status, json) = flow.signup("alice", "other").await;
	assert_eq!(
		(status, json),
		(
			Status::BadRequest,
			Some(serde_json::json!({ "error": "signup_failed" }))
		),
		"duplicate signup after restart"
	);
	assert_eq!(flow.state(), stored);

	// A name the flow never used is still fresh after the restart. Proof:
	// `t-register-fresh`.
	let (status, json) = flow.signup("bob", "pw").await;
	assert_eq!(
		(status, json),
		(Status::Ok, None),
		"fresh signup after restart"
	);
	assert_eq!(flow.state().accounts.len(), 2);
	flow.shutdown().await;
}

#[rocket::async_test]
async fn a_malformed_logout_body_is_rejected() {
	let flow = Flow::new("bad-body").await;
	// Transport contracts, not spec `∀`s: `to-request` only emits a logout
	// body of exactly one canonical decimal token, and `Interface.agda`
	// defines no parsing of a malformed request. The signup and login bodies
	// cannot fail this way — the password is the remainder, so any line count
	// decodes — which is why the rejection is checked on logout instead.
	// Proof: section 9's `parseNum1` (the one token line) and its numeric
	// decode.
	let (status, json) = flow.call("logout", "1\r\n2\r\n").await;
	assert_eq!(status, Status::BadRequest);
	assert_eq!(
		json.expect("an error body")["error"],
		serde_json::json!("WrongFieldCount")
	);
	let (status, json) = flow.call("logout", "abc\r\n").await;
	assert_eq!(status, Status::BadRequest);
	assert_eq!(
		json.expect("an error body")["error"],
		serde_json::json!("BadNumber")
	);
	// Neither rejection stored anything.
	assert!(flow.state().accounts.is_empty());
	flow.shutdown().await;
}

#[rocket::async_test]
async fn the_mirrored_routes_are_the_production_routes() {
	// The mirror exists only because the wired server answers parsed
	// commands, not outcomes (`src/server.rs:28-30`). This test pins the
	// mirror against the production `server::rocket()`: the four endpoints
	// the flow uses are production routes answering the `Command`
	// `from-input` assigns, and a malformed body is rejected identically by
	// both — the same `parse_action` decision, the same `ApiError`. When
	// the execution task lands and the mirror's handlers are replaced by
	// the production ones, this test keeps passing.
	let flow = Flow::new("parity").await;
	let prod = Client::tracked(server::rocket())
		.await
		.expect("the local client cannot launch the production server");

	// The four endpoints, in the order the flow would use them: production
	// answers the parsed command, the mirror the outcome wire of the same
	// request over its own database.
	let mut model = AuthModel::new();
	let actions = [
		Action::Signup("alice".to_string(), "pw".to_string()),
		Action::Login("alice".to_string(), "pw".to_string()),
		Action::Logout(LoginToken(1)),
		Action::PrivateTimeline(LoginToken(1), 10),
	];
	for action in actions {
		let (route, lines) = body_lines(&action);
		let body = unlines_crlf(&lines);
		let mut prod_request = prod.post(format!("/api/{route}"));
		prod_request.add_header(Header::new("Content-Length", body.len().to_string()));
		let prod_response = prod_request.body(body.clone()).dispatch().await;
		assert_eq!(
			prod_response.status(),
			Status::Ok,
			"{action:?}: production does not route it"
		);
		assert_eq!(
			prod_response.into_json::<Value>().await,
			Some(
				serde_json::to_value(Command::from(action.clone()))
					.expect("the command serializes")
			),
			"{action:?}: production answers another command"
		);
		let expected = match &action {
			Action::Signup(u, p) => model.signup(u, p),
			Action::Login(u, p) => model.login(u, p),
			Action::Logout(LoginToken(sid)) => model.logout(*sid),
			Action::PrivateTimeline(LoginToken(sid), _) => model.read(*sid),
			_ => panic!("the parity test uses none of these: {action:?}"),
		};
		let (status, json) = flow.call(route, &body).await;
		let (want_status, want_body) = wire_of(&expected);
		assert_eq!(
			(status, json),
			(want_status, want_body),
			"{action:?}: the mirror answers another wire"
		);
	}

	// A malformed body: both apps answer the same parse rejection. The
	// signup and login bodies cannot fail this way — the password is the
	// remainder — so the rejection is checked on the token endpoints.
	for (route, body) in [
		("logout", "1\r\n2\r\n"),
		("logout", "abc\r\n"),
		("private-timeline", "1\r\n"),
	] {
		let mut prod_request = prod.post(format!("/api/{route}"));
		prod_request.add_header(Header::new("Content-Length", body.len().to_string()));
		let prod_response = prod_request.body(body).dispatch().await;
		let (status, json) = flow.call(route, body).await;
		assert_eq!(
			prod_response.status(),
			status,
			"{route} {body:?}: the statuses disagree"
		);
		assert_eq!(
			prod_response.into_json::<Value>().await,
			json,
			"{route} {body:?}: the error bodies disagree"
		);
	}
	flow.shutdown().await;
}
