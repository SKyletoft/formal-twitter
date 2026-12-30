use std::path::PathBuf;
use std::sync::Mutex;

use formal_twitter::api::AppState;
use formal_twitter::store;

fn main() {
	let mut db_path = std::env::var("TWITTER_DB")
		.map(PathBuf::from)
		.unwrap_or_else(|_| "twitter.db".into());
	let mut port: u16 = std::env::var("ROCKET_PORT")
		.ok()
		.and_then(|p| p.parse().ok())
		.unwrap_or(8000);

	let mut args = std::env::args().skip(1);
	while let Some(arg) = args.next() {
		match arg.as_str() {
			"--db" => match args.next() {
				Some(p) => db_path = PathBuf::from(p),
				None => die("--db needs a path"),
			},
			"--port" => match args.next().and_then(|p| p.parse().ok()) {
				Some(p) => port = p,
				None => die("--port needs a number"),
			},
			other => die(&format!("unknown argument: {other}")),
		}
	}

	// Reentrant startup: open the existing database if there is one, create a
	// fresh one otherwise, then load the world from whatever is stored.
	let mut conn = store::open(&db_path)
		.unwrap_or_else(|e| die(&format!("cannot open database {}: {e}", db_path.display())));
	let world = store::load(&mut conn)
		.unwrap_or_else(|e| die(&format!("cannot load database {}: {e}", db_path.display())));
	eprintln!(
		"loaded {} accounts, {} posts from {}",
		world.accounts.len(),
		world.posts.len(),
		db_path.display()
	);

	let rocket = rocket::build()
		.manage(Mutex::new(AppState::new(world, conn)))
		.mount("/", formal_twitter::api::routes());
	let config = rocket::Config {
		port,
		..Default::default()
	};
	rocket::execute(rocket.configure(config).launch()).expect("server failed to launch");
}

fn die(message: &str) -> ! {
	eprintln!("{message}");
	std::process::exit(1);
}
