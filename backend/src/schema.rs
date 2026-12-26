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
