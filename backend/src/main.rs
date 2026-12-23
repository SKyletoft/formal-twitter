use std::env;
use std::path::PathBuf;
use std::sync::Mutex;

use formal_twitter::{db, server};

#[rocket::main]
async fn main() {
	let path =
		PathBuf::from(env::var("TWITTER_DB").unwrap_or_else(|_| "twitter.sqlite3".to_string()));
	// Open (and migrate) the database before Rocket starts serving: the
	// program is reentrant and always starts from the existing database.
	let conn = db::connect(&path).expect("cannot open the database");
	// The binary owns the database; the wiring lives in `server::rocket()`
	// (one route per spec endpoint, each answering with the parsed command).
	// Routes return parsed commands only — executing them against `conn` is
	// the later task; the managed state is ready for it.
	server::rocket()
		.manage(Mutex::new(conn))
		.launch()
		.await
		.expect("Rocket failed to start");
}
