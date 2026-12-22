use diesel::Connection;
use diesel::connection::SimpleConnection;
use diesel::sqlite::SqliteConnection;

use crate::persistence::{
	MIGRATION_DOWN_SQL, MIGRATION_UP_SQL, POSTS_MIGRATION_DOWN_SQL, POSTS_MIGRATION_UP_SQL,
	apply_migration,
};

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
	apply_migration(&mut connection).expect("full up is idempotent");
	connection
		.batch_execute(POSTS_MIGRATION_DOWN_SQL)
		.expect("posts down applies");
	connection
		.batch_execute(MIGRATION_DOWN_SQL)
		.expect("accounts down applies");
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
	apply_migration(&mut connection).expect("reapplied up is idempotent");
}
