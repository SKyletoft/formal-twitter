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

/// Reports the exact contents of the line immediately above the
/// `diesel::table!` block for the `replies` table in `_schema_lines`, or `None`
/// if that block begins on line 1.
pub fn line_above_replies_table<'a>(schema_lines: &[&'a str]) -> Option<&'a str> {
	let start = schema_lines
		.iter()
		.enumerate()
		.find(|(idx, line)| {
			if !line.trim_start().starts_with("diesel::table!") {
				return false;
			}
			let rest = line.split_once('{').map_or("", |(_, rest)| rest);
			rest.contains("replies")
				|| schema_lines
					.get(idx + 1)
					.is_some_and(|next| next.trim_start().starts_with("replies"))
		})
		.map(|(idx, _)| idx)?;
	if start == 0 {
		None
	} else {
		Some(schema_lines[start - 1])
	}
}

#[cfg(test)]
mod tests {
	use super::line_above_replies_table;

	fn schema_lines() -> Vec<&'static str> {
		include_str!("schema.rs").lines().collect()
	}

	// The line directly above the replies table block in schema.rs is blank.
	#[test]
	fn reports_blank_line_above_replies_table() {
		assert_eq!(line_above_replies_table(&schema_lines()), Some(""));
	}
}
