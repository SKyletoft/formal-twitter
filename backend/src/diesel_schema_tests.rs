use diesel::Connection;
use diesel::connection::SimpleConnection;
use diesel::sqlite::SqliteConnection;

use crate::persistence::{MIGRATION_DOWN_SQL, MIGRATION_UP_SQL, apply_migration};

#[test]
fn migration_up_and_down_execute() {
	let mut connection = SqliteConnection::establish(":memory:").expect("sqlite connects");
	connection
		.batch_execute(MIGRATION_UP_SQL)
		.expect("up applies");
	apply_migration(&mut connection).expect("up is idempotent");
	connection
		.batch_execute(MIGRATION_DOWN_SQL)
		.expect("down applies");
	connection
		.batch_execute(MIGRATION_UP_SQL)
		.expect("up reapplies");
}
