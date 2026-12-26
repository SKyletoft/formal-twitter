//! Server entry point: bootstraps Rocket with the managed persistent SQLite
//! state (see [`formal_twitter::web`]).
//!
//! Startup is reentrant: [`bootstrap`] opens (creating it if necessary) the
//! database file and runs any pending embedded migrations, so starting from an
//! existing database succeeds and preserves the stored data. The connection is
//! opened *before* `rocket::build()` and failed fast, so the server only
//! launches once the persistent database is ready.
//!
//! Routes: the [`index`] health check and the spec's
//! [`formal_twitter::api::post_tweet`] /
//! [`formal_twitter::api::private_timeline`] actions
//! (`POST /api/post-tweet`, `POST /api/private-timeline`,
//! `spec/Interface.agda`).

use std::path::Path;

use diesel::prelude::*;
use formal_twitter::api::{post_tweet, private_timeline};
use formal_twitter::schema::posts;
use formal_twitter::web::{Db, ManagedDb, bootstrap};
use rocket::get;

/// Health check: proves the managed persistent database is reachable through
/// the [`Db`] request guard, by counting the stored posts.
#[get("/")]
fn index(mut db: Db<'_>) -> String {
	let n: i64 = posts::table
		.count()
		.get_result(&mut *db)
		.expect("count posts");
	n.to_string()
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
	let rocket = rocket::build()
		.manage(db)
		.mount("/", rocket::routes![index, post_tweet, private_timeline]);
	if let Err(e) = rocket::execute(rocket.launch()) {
		eprintln!("rocket failed to launch: {e}");
		std::process::exit(1);
	}
}
