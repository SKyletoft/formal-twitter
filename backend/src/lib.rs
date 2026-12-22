//! Formal Twitter backend: Diesel schema, migrations, and the persistent
//! SQLite connection. The HTTP layer lives in `main.rs`.

pub mod db;
pub mod schema;
pub mod world;

#[cfg(test)]
pub mod testutil;
