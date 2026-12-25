use std::path::PathBuf;
use std::time::Duration;

use formal_twitter::server::{ServerConfig, start_server};

fn default_database_path() -> PathBuf {
	if let Ok(path) =
		std::env::var("FORMAL_TWITTER_DATABASE_PATH").or_else(|_| std::env::var("DATABASE_PATH"))
	{
		return PathBuf::from(path);
	}
	if let Ok(data_home) = std::env::var("XDG_DATA_HOME")
		&& !data_home.is_empty()
	{
		return PathBuf::from(data_home)
			.join("formal-twitter")
			.join("twitter.sqlite3");
	}
	if let Ok(home) = std::env::var("HOME")
		&& !home.is_empty()
	{
		return PathBuf::from(home)
			.join(".local/share/formal-twitter")
			.join("twitter.sqlite3");
	}
	PathBuf::from("twitter.sqlite3")
}

fn main() {
	let database_path = default_database_path();
	let port = std::env::var("PORT")
		.ok()
		.and_then(|value| value.parse().ok())
		.unwrap_or(8000);

	let _server = start_server(ServerConfig {
		database_path,
		port,
	})
	.expect("start formal-twitter server");

	loop {
		std::thread::sleep(Duration::from_secs(3600));
	}
}
