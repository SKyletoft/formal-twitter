diesel::table! {
	accounts (username) {
		username -> Text,
		password -> Text,
		default_visibility -> Text,
	}
}

diesel::table! {
	sessions (session_id) {
		session_id -> Text,
		username -> Nullable<Text>,
	}
}

diesel::joinable!(sessions -> accounts (username));
diesel::allow_tables_to_appear_in_same_query!(accounts, sessions);
