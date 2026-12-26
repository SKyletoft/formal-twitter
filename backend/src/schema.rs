// Diesel does not represent CHECK constraints, column collations, or STRICT
// tables. The accounts migration is authoritative for those constraints:
// `username` is a non-null BINARY primary key, both password and visibility
// are required TEXT columns, and `default_visibility` is restricted to the
// exact spellings 'everyone' and 'followers_only'.
diesel::table! {
	accounts (username) {
		username -> Text,
		password -> Text,
		default_visibility -> Text,
	}
}

// Diesel does not represent AUTOINCREMENT, column collations, UNIQUE
// constraints, foreign keys, or STRICT tables. The post_order migration is
// authoritative: `publication_seq` is an INTEGER PRIMARY KEY AUTOINCREMENT
// ordering key (monotonic across restarts, never reused), and `post_id` is a
// non-null BINARY TEXT column carrying canonical decimal u64 values with a
// UNIQUE constraint preventing duplicate timeline entries.
diesel::table! {
	post_order (publication_seq) {
		publication_seq -> BigInt,
		post_id -> Text,
	}
}

// Diesel does not represent STRICT tables, foreign keys, CHECK constraints, or
// column allowances. The posts migration is authoritative: `id` is the INTEGER
// primary key, `author`, `text`, `visibility`, and `status` are required TEXT
// columns, and `parent_id` is a nullable INTEGER reference.
diesel::table! {
	posts (id) {
		id -> Integer,
		author -> Text,
		text -> Text,
		visibility -> Text,
		status -> Text,
		parent_id -> Nullable<Integer>,
	}
}

diesel::table! {
	replies (parent_id, child_id) {
		parent_id -> Integer,
		child_id -> Integer,
	}
}
