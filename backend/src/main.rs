//! A Twitter clone over HTTP, implementing `spec/Twitter.agda`.

use std::{
	env,
	error::Error,
	io::Cursor,
	sync::{Arc, Mutex},
	time::{Duration, SystemTime, UNIX_EPOCH},
};

use diesel::{QueryResult, SqliteConnection};
use rocket::{
	Data, Request, Response, State,
	data::ToByteUnit,
	fairing::AdHoc,
	get,
	http::{ContentType, Status},
	post,
	response::{Redirect, Responder},
	routes,
	tokio::{task, time},
};

mod spec;
mod store;
mod wire;

const DEFAULT_SESSION_TIMEOUT: i64 = 24 * 60 * 60;

type Db = Arc<Mutex<SqliteConnection>>;

struct ApiResponse(wire::Reply);

impl<'r> Responder<'r, 'static> for ApiResponse {
	fn respond_to(self, _: &'r Request<'_>) -> rocket::response::Result<'static> {
		let wire::Reply {
			status,
			body,
			cacheable,
		} = self.0;
		let mut response = Response::build();
		response.status(status);
		if !cacheable {
			response.raw_header("Cache-Control", "no-store");
		}
		if !body.is_empty() {
			response.header(ContentType::JSON);
		}
		response.sized_body(body.len(), Cursor::new(body)).ok()
	}
}

/// Runs `job` on the database without blocking the async runtime.
async fn with_db<T: Send + 'static>(
	db: &Db,
	job: impl FnOnce(&mut SqliteConnection) -> QueryResult<T> + Send + 'static,
) -> Result<T, Box<dyn Error + Send + Sync>> {
	let db = Arc::clone(db);
	let result = task::spawn_blocking(move || {
		let mut conn = db.lock().map_err(|e| e.to_string())?;
		job(&mut conn).map_err(|e| e.to_string())
	});
	Ok(result.await??)
}

#[post("/api/<endpoint>", data = "<body>")]
async fn api(endpoint: &str, body: Data<'_>, db: &State<Db>) -> Result<ApiResponse, Status> {
	let body = body
		.open(1.mebibytes())
		.into_string()
		.await
		.map_err(|_| Status::BadRequest)?;
	if !body.is_complete() {
		return Err(Status::PayloadTooLarge);
	}
	let command = wire::parse(endpoint, &body).map_err(|e| match e {
		wire::ParseError::UnknownEndpoint => Status::NotFound,
		wire::ParseError::Malformed => Status::BadRequest,
	})?;
	let outcome = with_db(db, move |conn| store::run(conn, &command))
		.await
		.map_err(|e| {
			rocket::error!("database: {e}");
			Status::InternalServerError
		})?;
	Ok(ApiResponse(wire::render(&outcome)))
}

#[get("/")]
fn index() -> Redirect {
	Redirect::to("/modern/index.html")
}

#[get("/<ui>")]
fn ui_index(ui: &str) -> Option<Redirect> {
	matches!(ui, "classic" | "modern").then(|| Redirect::to(format!("/{ui}/index.html")))
}

#[get("/<ui>/<file>")]
fn ui_file(ui: &str, file: &str) -> Option<(ContentType, &'static str)> {
	macro_rules! frontend {
		($path:literal) => {
			include_str!(concat!("../../frontend/", $path))
		};
	}
	Some(match (ui, file) {
		("classic", "index.html") => (ContentType::HTML, frontend!("classic/index.html")),
		("classic", "app.js") => (ContentType::JavaScript, frontend!("classic/app.js")),
		("classic", "style.css") => (ContentType::CSS, frontend!("classic/style.css")),
		("modern", "index.html") => (ContentType::HTML, frontend!("modern/index.html")),
		("modern", "app.js") => (ContentType::JavaScript, frontend!("modern/app.js")),
		("modern", "style.css") => (ContentType::CSS, frontend!("modern/style.css")),
		_ => return None,
	})
}

/// The specification's `time-passes` revokes every session at once.
async fn time_out_sessions(db: Db, period: i64) {
	let mut ticks = time::interval(Duration::from_secs(1));
	loop {
		ticks.tick().await;
		let now = SystemTime::now()
			.duration_since(UNIX_EPOCH)
			.map_or(0, |d| d.as_secs().cast_signed());
		if let Err(e) = with_db(&db, move |conn| store::time_out_if_due(conn, now, period)).await {
			rocket::error!("timing out sessions: {e}");
		}
	}
}

#[rocket::main]
async fn main() -> Result<(), Box<dyn Error>> {
	let path = env::var("FORMAL_TWITTER_DB").unwrap_or_else(|_| "formal-twitter.db".into());
	let period = match env::var("FORMAL_TWITTER_SESSION_TIMEOUT") {
		Ok(seconds) => seconds
			.parse()
			.map_err(|e| format!("FORMAL_TWITTER_SESSION_TIMEOUT: {e}"))?,
		Err(_) => DEFAULT_SESSION_TIMEOUT,
	};
	let db: Db = Arc::new(Mutex::new(store::open(&path)?));

	rocket::build()
		.manage(Arc::clone(&db))
		.mount("/", routes![api, index, ui_index, ui_file])
		.attach(AdHoc::on_liftoff("session timeout", move |_| {
			Box::pin(async move {
				rocket::tokio::spawn(time_out_sessions(db, period));
			})
		}))
		.launch()
		.await?;
	Ok(())
}
