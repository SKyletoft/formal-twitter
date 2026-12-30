//! Server entry point: bootstraps Rocket with the managed persistent SQLite
//! state (see [`formal_twitter::web`]).
//!
//! Startup is reentrant: [`bootstrap`] opens (creating it if necessary) the
//! database file and runs any pending embedded migrations, so starting from an
//! existing database succeeds and preserves the stored data. The connection is
//! opened *before* `rocket::build()` and failed fast, so the server only
//! launches once the persistent database is ready.
//!
//! Routes: the [`index`], [`app_js`], and [`style_css`] frontend routes —
//! `GET /` serves the modern frontend's `frontend/modern/index.html`,
//! `GET /app.js` serves its `frontend/modern/app.js`, and `GET /style.css`
//! serves its `frontend/modern/style.css` — and the spec's
//! [`formal_twitter::api::login`], [`formal_twitter::api::post_tweet`], and
//! [`formal_twitter::api::private_timeline`] actions (`POST /api/login`,
//! `POST /api/post-tweet`, `POST /api/private-timeline`,
//! `spec/Interface.agda`).

use std::path::Path;

use formal_twitter::api::{login, post_tweet, private_timeline};
use formal_twitter::web::{ManagedDb, bootstrap};
use rocket::get;
use rocket::http::ContentType;

/// `GET /`: serves the modern frontend's `index.html`, embedded at compile time
/// from `frontend/modern/index.html` (the `include_str!` path is relative to
/// this file, so the route is independent of the working directory). The page is
/// static — it touches no database, so startup stays reentrant and the server
/// still starts from an existing database unchanged.
#[get("/")]
fn index() -> (ContentType, String) {
	(
		ContentType::HTML,
		include_str!("../../frontend/modern/index.html").to_string(),
	)
}

/// `GET /app.js`: serves the modern frontend's `app.js`, embedded at compile
/// time from `frontend/modern/app.js` (the `include_str!` path is relative to
/// this file, so the route is independent of the working directory). Static —
/// touches no database, preserving reentrant startup.
#[get("/app.js")]
fn app_js() -> (ContentType, String) {
	(
		ContentType::JavaScript,
		include_str!("../../frontend/modern/app.js").to_string(),
	)
}

/// `GET /style.css`: serves the modern frontend's `style.css`, embedded at
/// compile time from `frontend/modern/style.css` (the `include_str!` path is
/// relative to this file, so the route is independent of the working
/// directory). Static — touches no database, preserving reentrant startup.
#[get("/style.css")]
fn style_css() -> (ContentType, String) {
	(
		ContentType::CSS,
		include_str!("../../frontend/modern/style.css").to_string(),
	)
}

fn main() {
	// The production database is persistent: a SQLite file (created on first
	// run). `TWITTER_DB` overrides the location (e.g. for tests).
	let path = std::env::var("TWITTER_DB").unwrap_or_else(|_| "twitter.db".to_string());
	let db: ManagedDb = bootstrap(Path::new(&path)).unwrap_or_else(|e| {
		eprintln!("failed to open the database at {path}: {e}");
		std::process::exit(1);
	});
	// `launch` is async in Rocket 0.5; `execute` runs it to completion on
	// Rocket's async runtime and returns the launch result.
	let rocket = rocket::build().manage(db).mount(
		"/",
		rocket::routes![
			index,
			app_js,
			style_css,
			login,
			post_tweet,
			private_timeline
		],
	);
	if let Err(e) = rocket::execute(rocket.launch()) {
		eprintln!("rocket failed to launch: {e}");
		std::process::exit(1);
	}
}
