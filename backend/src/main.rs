//! Server entry point: parse arguments, open the database (reentrantly —
//! an existing database is reused as-is), serve the API and the frontend,
//! and run the spec's `time-passes` transition in the background so that
//! sessions whose TTL has passed are revoked in the database.

mod cache;
mod db;
mod http;
mod ids;
mod logic;
mod model;
mod schema;
#[cfg(test)]
mod spec_tests;

use std::time::Duration;

use rocket::data::ToByteUnit;

use crate::logic::AppState;
use crate::model::Command;

/// Default database location relative to the working directory.
const DEFAULT_DB: &str = "formal-twitter.sqlite";
const DEFAULT_PORT: u16 = 8013;
/// How often `time-passes` runs in the background.
const REAP_INTERVAL: Duration = Duration::from_secs(15);
/// Default session lifetime.
const DEFAULT_SESSION_TTL: Duration = Duration::from_secs(30 * 60);

fn arg_value(args: &[String], name: &str, default: &str) -> String {
	arg_value_opt(args, name).unwrap_or_else(|| default.to_string())
}

fn arg_value_opt(args: &[String], name: &str) -> Option<String> {
	args.iter()
		.position(|a| a == name)
		.and_then(|i| args.get(i + 1))
		.cloned()
}

/// Resolve the frontend directory. An explicit `--frontend DIR` is used as
/// given, relative to the cwd — so `--frontend frontend` works from the
/// repo root. Without the flag, the frontend is taken from the directory
/// next to the executable (`$out/frontend` under `nix run`); files missing
/// there — or no executable location at all — fall back to the copies
/// embedded in the binary, so the frontend is always served.
fn resolve_frontend_dir(args: &[String]) -> String {
	if let Some(dir) = arg_value_opt(args, "--frontend") {
		return dir;
	}
	std::env::current_exe()
		.ok()
		.and_then(|exe| {
			let out = exe.parent()?.parent()?;
			Some(out.join("frontend").to_string_lossy().into_owned())
		})
		.unwrap_or_else(|| "frontend".to_string())
}

fn parse_port(s: &str) -> u16 {
	s.parse().unwrap_or(DEFAULT_PORT)
}

#[rocket::main]
async fn main() -> Result<(), Box<rocket::Error>> {
	let args: Vec<String> = std::env::args().collect();
	let db_path = arg_value(&args, "--db", DEFAULT_DB);
	let port = parse_port(&arg_value(&args, "--port", &DEFAULT_PORT.to_string()));
	let frontend_dir = resolve_frontend_dir(&args);
	let pool_size: usize = arg_value(&args, "--pool", "4").parse().unwrap_or(4).max(1);
	let ttl_secs: u64 = arg_value(&args, "--session-ttl", "1800")
		.parse()
		.unwrap_or(DEFAULT_SESSION_TTL.as_secs());

	// An invalid database file (corrupt bytes, a directory, an unreadable
	// path) is refused cleanly: name the problem on stderr and exit non-zero
	// before binding any port — never serve on, or overwrite, a corrupt file.
	let state = match AppState::try_new(&db_path, pool_size, Duration::from_secs(ttl_secs)) {
		Ok(state) => state,
		Err(e) => {
			eprintln!("error: cannot open database '{db_path}': {e}");
			std::process::exit(1);
		}
	};

	// `time-passes` in the background: revoke sessions whose TTL has passed.
	// The clone shares the same pool and caches as the server state.
	let reaper = state.clone();
	std::thread::spawn(move || {
		loop {
			std::thread::sleep(REAP_INTERVAL);
			reaper.step(&Command::TimePasses);
		}
	});

	let mut config = rocket::Config::default();
	config.port = port;
	// The API body limit must accommodate long tweet texts.
	config.limits = config.limits.limit("string", 1.mebibytes());

	let frontend = http::Frontend::load(&frontend_dir);

	let rocket = rocket::build()
		.configure(config)
		.manage(state)
		.manage(frontend)
		.mount("/", http::api_routes());

	rocket.launch().await?;
	Ok(())
}
