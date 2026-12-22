use diesel::Connection;
use diesel::connection::SimpleConnection;
use diesel::sqlite::SqliteConnection;

use crate::persistence::{
	FOLLOWS_MIGRATION_DOWN_SQL, FOLLOWS_MIGRATION_UP_SQL, MIGRATION_DOWN_SQL, MIGRATION_UP_SQL,
	POSTS_MIGRATION_DOWN_SQL, POSTS_MIGRATION_UP_SQL, TIMELINE_ORDER_MIGRATION_DOWN_SQL,
	TIMELINE_ORDER_MIGRATION_UP_SQL, apply_migration,
};

fn table_exists(connection: &mut SqliteConnection, table: &str) -> bool {
	connection
		.batch_execute(&format!("SELECT 1 FROM {table} LIMIT 0;"))
		.is_ok()
}

// Matches `migration-up-idempotent`, `migration-down-drops-all-tables`, and
// `migration-up-down-up-restores-schema`.
#[test]
fn migration_up_and_down_execute() {
	let mut connection = SqliteConnection::establish(":memory:").expect("sqlite connects");
	connection
		.batch_execute(MIGRATION_UP_SQL)
		.expect("accounts up applies");
	connection
		.batch_execute(POSTS_MIGRATION_UP_SQL)
		.expect("posts up applies");
	connection
		.batch_execute(FOLLOWS_MIGRATION_UP_SQL)
		.expect("follows up applies");
	connection
		.batch_execute(TIMELINE_ORDER_MIGRATION_UP_SQL)
		.expect("timeline order up applies");
	let tables = [
		"accounts",
		"sessions",
		"posts",
		"replies",
		"likes",
		"follows",
		"timeline_order",
		"timeline_order_migrations",
	];
	for table in tables {
		assert!(table_exists(&mut connection, table));
	}
	apply_migration(&mut connection).expect("full up is idempotent");
	for table in tables {
		assert!(table_exists(&mut connection, table));
	}
	connection
		.batch_execute(TIMELINE_ORDER_MIGRATION_DOWN_SQL)
		.expect("timeline order down applies");
	assert!(!table_exists(&mut connection, "timeline_order"));
	assert!(!table_exists(&mut connection, "timeline_order_migrations"));
	connection
		.batch_execute(FOLLOWS_MIGRATION_DOWN_SQL)
		.expect("follows down applies");
	assert!(!table_exists(&mut connection, "follows"));
	connection
		.batch_execute(POSTS_MIGRATION_DOWN_SQL)
		.expect("posts down applies");
	connection
		.batch_execute(MIGRATION_DOWN_SQL)
		.expect("accounts down applies");
	for table in tables {
		assert!(!table_exists(&mut connection, table));
	}
	connection
		.batch_execute(TIMELINE_ORDER_MIGRATION_DOWN_SQL)
		.expect("timeline order down is idempotent");
	connection
		.batch_execute(FOLLOWS_MIGRATION_DOWN_SQL)
		.expect("follows down is idempotent");
	connection
		.batch_execute(POSTS_MIGRATION_DOWN_SQL)
		.expect("posts down is idempotent");
	connection
		.batch_execute(MIGRATION_DOWN_SQL)
		.expect("accounts down is idempotent");
	connection
		.batch_execute(MIGRATION_UP_SQL)
		.expect("accounts up reapplies");
	connection
		.batch_execute(POSTS_MIGRATION_UP_SQL)
		.expect("posts up reapplies");
	connection
		.batch_execute(FOLLOWS_MIGRATION_UP_SQL)
		.expect("follows up reapplies");
	connection
		.batch_execute(TIMELINE_ORDER_MIGRATION_UP_SQL)
		.expect("timeline order up reapplies");
	apply_migration(&mut connection).expect("reapplied up is idempotent");
	for table in tables {
		assert!(table_exists(&mut connection, table));
	}
}
