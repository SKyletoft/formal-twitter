use formal_twitter::server::{ApiState, PortFileFairing, locate_frontend, routes};
use formal_twitter::store::Store;

fn database_path() -> String {
	if let Ok(path) = std::env::var("FORMAL_TWITTER_DB") {
		return path;
	}
	if let Ok(path) = std::env::var("DATABASE_PATH") {
		return path;
	}
	if let Ok(url) = std::env::var("DATABASE_URL") {
		if let Some(path) = url.strip_prefix("sqlite://") {
			return path.to_owned();
		}
		if let Some(path) = url.strip_prefix("sqlite:") {
			return path.to_owned();
		}
		return url;
	}
	"twitter.db".to_owned()
}

#[rocket::main]
async fn main() {
	let db_path = database_path();
	let store = match Store::open(&db_path) {
		Ok(store) => store,
		Err(error) => {
			eprintln!("failed to open database {db_path}: {error}");
			std::process::exit(1);
		}
	};
	let state = ApiState::new(store, locate_frontend());
	if let Err(error) = rocket::build()
		.attach(PortFileFairing)
		.manage(state)
		.mount("/", routes())
		.launch()
		.await
	{
		eprintln!("server error: {error}");
		std::process::exit(1);
	}
}
