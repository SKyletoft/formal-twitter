//! Rocket server startup wiring for the signup endpoint and future API routes.

use std::net::{IpAddr, Ipv4Addr};
use std::path::PathBuf;
use std::sync::Arc;
use std::sync::Mutex;
use std::sync::mpsc;
use std::time::Duration;

use rocket::data::{Data, ToByteUnit};
use rocket::fairing::AdHoc;
use rocket::http::Status;
use rocket::request::{FromRequest, Outcome, Request as RocketRequest};
use rocket::response::{Responder, Response};
use rocket::{State, response, routes};

use crate::accounts::{SqliteAccountStore, dispatch_register};
use crate::auth_validation::validate_signup;
use crate::database::Database;
use crate::http_error::{HttpError, HttpValidationError, InternalError, register_api_catchers};
use crate::interface::{Command, SpecResponse, from_input, to_output};
use crate::request_validation::{
	MalformedRequest, Request, SemanticError, ValidationError, decode_request,
	validate_request_shape,
};

/// Maximum request body size accepted by the signup endpoint.
const MAX_SIGNUP_BODY_BYTES: u64 = 16 * 1024 * 1024;

/// Configuration for starting the real HTTP server.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ServerConfig {
	pub database_path: PathBuf,
	/// Requested TCP port; `0` asks the operating system for an ephemeral port.
	pub port: u16,
}

/// Handle to a running server.
#[derive(Debug)]
pub struct ServerHandle {
	port: u16,
	shutdown_signal: rocket::Shutdown,
	rocket_thread: Option<std::thread::JoinHandle<()>>,
}

impl ServerHandle {
	/// Returns the actual bound TCP port.
	pub fn port(&self) -> u16 {
		self.port
	}

	/// Stops the server and releases its listening port and database state.
	pub fn shutdown(mut self) {
		self.shutdown_signal.notify();
		if let Some(thread) = self.rocket_thread.take() {
			let _ = thread.join();
		}
	}
}

struct EmptyOk;

impl<'r> Responder<'r, 'static> for EmptyOk {
	fn respond_to(self, _request: &'r RocketRequest<'_>) -> response::Result<'static> {
		Response::build().status(Status::Ok).ok()
	}
}

struct RequestMeta {
	method: String,
	path: String,
}

#[rocket::async_trait]
impl<'r> FromRequest<'r> for RequestMeta {
	type Error = std::convert::Infallible;

	async fn from_request(request: &'r RocketRequest<'_>) -> Outcome<Self, Self::Error> {
		Outcome::Success(Self {
			method: request.method().as_str().to_owned(),
			path: request.uri().to_string(),
		})
	}
}

fn malformed(cause: MalformedRequest) -> HttpError {
	HttpError::from(HttpValidationError::new(ValidationError::Malformed(cause)))
}

fn semantic(error: SemanticError) -> HttpError {
	HttpError::from(HttpValidationError::new(ValidationError::Semantic(error)))
}

#[rocket::post("/api/signup", data = "<body>")]
async fn signup(
	body: Data<'_>,
	meta: RequestMeta,
	store: &State<Arc<SqliteAccountStore>>,
) -> Result<EmptyOk, HttpError> {
	let capped = body
		.open(MAX_SIGNUP_BODY_BYTES.bytes())
		.into_bytes()
		.await
		.map_err(|_| malformed(MalformedRequest::InvalidFraming))?;
	if !capped.is_complete() {
		return Err(malformed(MalformedRequest::InvalidFraming));
	}
	let bytes = capped.into_inner();
	let world: &SqliteAccountStore = store.inner().as_ref();

	let request = decode_request(&meta.method, &meta.path, &bytes).map_err(malformed)?;
	validate_request_shape(&request).map_err(malformed)?;
	let Request::Signup(signup_request) = &request else {
		return Err(malformed(MalformedRequest::UnsupportedMethodOrRoute));
	};
	validate_signup(world, signup_request).map_err(semantic)?;
	let command = from_input(&request).map_err(malformed)?;
	let Command::Register { username, password } = command else {
		return Err(malformed(MalformedRequest::UnsupportedMethodOrRoute));
	};
	let result = dispatch_register(world, &username, &password)?;

	match to_output(&result) {
		SpecResponse::Ok => Ok(EmptyOk),
		SpecResponse::SignupError => Err(semantic(SemanticError::SignupFailed)),
		_ => Err(HttpError::Internal(InternalError::new())),
	}
}

/// Starts the real Rocket server against the configured persistent SQLite
/// database, wiring `POST /api/signup` and the stored account state.
pub fn start_server(config: ServerConfig) -> Result<ServerHandle, InternalError> {
	let database =
		Arc::new(Database::open(&config.database_path).map_err(|_| InternalError::new())?);
	let store = SqliteAccountStore::from_database(Arc::clone(&database));

	let rocket_config = rocket::Config {
		address: IpAddr::V4(Ipv4Addr::LOCALHOST),
		port: config.port,
		log_level: rocket::config::LogLevel::Off,
		shutdown: rocket::config::Shutdown {
			grace: 1,
			mercy: 1,
			..Default::default()
		},
		..Default::default()
	};

	let (started_tx, started_rx) = mpsc::channel();
	let liftoff_tx = Mutex::new(Some(started_tx.clone()));
	let report_port = AdHoc::on_liftoff("report-bound-port", move |rocket| {
		let tx = liftoff_tx.lock().ok().and_then(|mut guard| guard.take());
		if let Some(tx) = tx {
			let _ = tx.send(Ok((rocket.config().port, rocket.shutdown())));
		}
		Box::pin(async {})
	});

	let rocket = rocket::custom(rocket_config)
		.attach(report_port)
		.manage(Arc::new(store))
		.mount("/", routes![signup]);
	let rocket = register_api_catchers(rocket);

	let rocket_thread = std::thread::Builder::new()
		.name("formal-twitter-server".to_owned())
		.spawn(move || {
			rocket::execute(async move {
				match rocket.ignite().await {
					Ok(rocket) => {
						let _ = rocket.launch().await;
					}
					Err(_) => {
						let _ = started_tx.send(Err(()));
					}
				}
			});
		})
		.map_err(|_| InternalError::new())?;

	let started = started_rx
		.recv_timeout(Duration::from_secs(30))
		.map_err(|_| InternalError::new())?;
	match started {
		Ok((port, shutdown_signal)) => Ok(ServerHandle {
			port,
			shutdown_signal,
			rocket_thread: Some(rocket_thread),
		}),
		Err(()) => {
			let _ = rocket_thread.join();
			Err(InternalError::new())
		}
	}
}
