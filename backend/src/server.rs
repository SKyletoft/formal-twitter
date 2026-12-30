//! Rocket routes: the thirteen `/api/...` endpoints and the two frontends.

use std::fs;
use std::io::Cursor;
use std::path::PathBuf;
use std::sync::{Mutex, MutexGuard};
use std::time::{SystemTime, UNIX_EPOCH};

use rocket::http::Status;
use rocket::request::Request;
use rocket::response::{Responder, Response};
use rocket::{State, get, post, routes};

use crate::store::Store;
use crate::wire::{ApiResponse, parse_request, render_response, to_output};

pub struct ApiState {
	pub store: Mutex<Store>,
	pub frontend: Option<PathBuf>,
}

impl ApiState {
	pub fn new(store: Store, frontend: Option<PathBuf>) -> Self {
		Self {
			store: Mutex::new(store),
			frontend,
		}
	}

	fn lock_store(&self) -> MutexGuard<'_, Store> {
		self.store
			.lock()
			.unwrap_or_else(|poisoned| poisoned.into_inner())
	}
}

pub fn locate_frontend() -> Option<PathBuf> {
	if let Ok(dir) = std::env::var("FORMAL_TWITTER_FRONTEND") {
		let candidate = PathBuf::from(dir);
		if candidate.join("modern/index.html").is_file() {
			return Some(candidate);
		}
	}

	let mut candidates = Vec::new();
	if let Ok(cwd) = std::env::current_dir() {
		candidates.push(cwd.join("frontend"));
		candidates.push(cwd.join("../frontend"));
	}
	if let Ok(exe) = std::env::current_exe()
		&& let Some(dir) = exe.parent()
	{
		candidates.push(dir.join("frontend"));
		candidates.push(dir.join("../frontend"));
		candidates.push(dir.join("../../frontend"));
		candidates.push(dir.join("../../../frontend"));
	}
	candidates.push(PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../frontend"));

	candidates.into_iter().find(|candidate| {
		candidate.join("modern/index.html").is_file()
			&& candidate.join("classic/index.html").is_file()
	})
}

fn weekday_name(days_since_epoch: i64) -> &'static str {
	const NAMES: [&str; 7] = ["Sun", "Mon", "Tue", "Wed", "Thu", "Fri", "Sat"];
	let index = (days_since_epoch + 4).rem_euclid(7) as usize;
	NAMES[index]
}

fn civil_from_days(days_since_epoch: i64) -> (i64, u32, u32) {
	let z = days_since_epoch + 719_468;
	let era = if z >= 0 { z } else { z - 146_096 } / 146_097;
	let doe = z - era * 146_097;
	let yoe = (doe - doe / 1_460 + doe / 36_524 - doe / 146_096) / 365;
	let year = yoe + era * 400;
	let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
	let mp = (5 * doy + 2) / 153;
	let day = (doy - (153 * mp + 2) / 5 + 1) as u32;
	let month = if mp < 10 { mp + 3 } else { mp - 9 } as u32;
	let year = if month <= 2 { year + 1 } else { year };
	(year, month, day)
}

pub fn http_date() -> String {
	let seconds = SystemTime::now()
		.duration_since(UNIX_EPOCH)
		.map_or(0, |duration| duration.as_secs());
	let days = (seconds / 86_400) as i64;
	let time_of_day = seconds % 86_400;
	let hour = time_of_day / 3_600;
	let minute = (time_of_day % 3_600) / 60;
	let second = time_of_day % 60;
	let (year, month, day) = civil_from_days(days);
	const MONTHS: [&str; 12] = [
		"Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec",
	];
	format!(
		"{}, {:02} {} {:04} {:02}:{:02}:{:02} GMT",
		weekday_name(days),
		day,
		MONTHS[(month - 1) as usize],
		year,
		hour,
		minute,
		second
	)
}

fn status_for(code: u16) -> Status {
	Status::new(code)
}

pub struct WireResponse(pub Response<'static>);

impl<'r> Responder<'r, 'static> for WireResponse {
	fn respond_to(self, _request: &'r Request<'_>) -> rocket::response::Result<'static> {
		Ok(self.0)
	}
}

fn rocket_response(response: &ApiResponse) -> WireResponse {
	let rendered = render_response(response);
	let mut out = Response::new();
	out.set_status(status_for(rendered.status_code));
	out.set_raw_header("Date", http_date());
	if rendered.cache_no_store {
		out.set_raw_header("Cache-Control", "no-store");
	}
	if let Some(content_type) = rendered.content_type {
		out.set_raw_header("Content-Type", content_type);
	}
	let body = rendered.body.into_bytes();
	out.set_sized_body(body.len(), Cursor::new(body));
	WireResponse(out)
}

#[post("/api/<endpoint>", data = "<body>")]
fn api(endpoint: &str, body: String, state: &State<ApiState>) -> WireResponse {
	let response: ApiResponse = match parse_request(endpoint, &body) {
		Ok(command) => {
			let mut store = state.lock_store();
			match store.apply(command) {
				Ok(result) => to_output(&result),
				Err(error) => {
					eprintln!("storage error: {error}");
					ApiResponse::InternalError
				}
			}
		}
		Err(_) => ApiResponse::BadRequest,
	};
	rocket_response(&response)
}

fn serve_file(state: &State<ApiState>, relative: &str, content_type: &'static str) -> WireResponse {
	let Some(base) = &state.frontend else {
		return not_found();
	};
	let Ok(bytes) = fs::read(base.join(relative)) else {
		return not_found();
	};
	let mut out = Response::new();
	out.set_raw_header("Date", http_date());
	out.set_raw_header("Content-Type", content_type);
	out.set_raw_header("Cache-Control", "no-cache");
	out.set_sized_body(bytes.len(), Cursor::new(bytes));
	WireResponse(out)
}

fn not_found() -> WireResponse {
	let mut out = Response::new();
	out.set_status(Status::NotFound);
	out.set_raw_header("Date", http_date());
	out.set_raw_header("Content-Type", "text/plain; charset=utf-8");
	let body = b"not found".to_vec();
	out.set_sized_body(body.len(), Cursor::new(body));
	WireResponse(out)
}

#[get("/")]
fn modern_index(state: &State<ApiState>) -> WireResponse {
	serve_file(state, "modern/index.html", "text/html; charset=utf-8")
}

#[get("/style.css")]
fn modern_css(state: &State<ApiState>) -> WireResponse {
	serve_file(state, "modern/style.css", "text/css; charset=utf-8")
}

#[get("/app.js")]
fn modern_js(state: &State<ApiState>) -> WireResponse {
	serve_file(state, "modern/app.js", "text/javascript; charset=utf-8")
}

#[get("/classic")]
fn classic_index(state: &State<ApiState>) -> WireResponse {
	serve_file(state, "classic/index.html", "text/html; charset=utf-8")
}

#[get("/classic/<path..>")]
fn classic_asset(path: PathBuf, state: &State<ApiState>) -> WireResponse {
	let relative = path.to_string_lossy();
	match relative.trim_start_matches('/') {
		"" | "index.html" => serve_file(state, "classic/index.html", "text/html; charset=utf-8"),
		"style.css" => serve_file(state, "classic/style.css", "text/css; charset=utf-8"),
		"app.js" => serve_file(state, "classic/app.js", "text/javascript; charset=utf-8"),
		_ => not_found(),
	}
}

#[get("/health")]
fn health() -> &'static str {
	"ok"
}

pub fn routes() -> Vec<rocket::Route> {
	routes![
		api,
		modern_index,
		modern_css,
		modern_js,
		classic_index,
		classic_asset,
		health
	]
}
