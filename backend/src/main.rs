use std::env;
use std::path::PathBuf;
use std::sync::Mutex;

use formal_twitter::db;

#[rocket::main]
async fn main() {
	let path =
		PathBuf::from(env::var("TWITTER_DB").unwrap_or_else(|_| "twitter.sqlite3".to_string()));
	// Open (and migrate) the database before Rocket starts serving: the
	// program is reentrant and always starts from the existing database.
	let conn = db::connect(&path).expect("cannot open the database");
	rocket::build()
		.manage(Mutex::new(conn))
		.launch()
		.await
		.expect("Rocket failed to start");
}
