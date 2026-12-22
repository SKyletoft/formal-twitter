use formal_twitter::persistence::{apply_migration, establish, load_world};

#[rocket::main]
async fn main() -> Result<(), Box<dyn std::error::Error + Send + Sync>> {
	let database_url =
		std::env::var("DATABASE_URL").unwrap_or_else(|_| "formal-twitter.db".to_owned());
	let mut connection = establish(&database_url)?;
	apply_migration(&mut connection)?;
	let world = load_world(&mut connection)?;
	rocket::build().manage(world).launch().await?;
	Ok(())
}
