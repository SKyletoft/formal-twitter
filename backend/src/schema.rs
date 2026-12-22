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

diesel::table! {
	posts (post_id) {
		post_id -> Text,
		author -> Text,
		text -> Text,
		visibility -> Text,
		status -> Text,
		parent_id -> Nullable<Text>,
	}
}

diesel::table! {
	replies (parent_id, child_id) {
		parent_id -> Text,
		child_id -> Text,
		position -> Integer,
	}
}

diesel::table! {
	likes (post_id, username) {
		post_id -> Text,
		username -> Text,
		position -> Integer,
	}
}

diesel::table! {
	follows (follower, followee) {
		follower -> Text,
		followee -> Text,
	}
}

diesel::table! {
	timeline_order (post_id) {
		post_id -> Text,
		rank -> BigInt,
	}
}

diesel::joinable!(sessions -> accounts (username));
diesel::joinable!(timeline_order -> posts (post_id));

diesel::allow_tables_to_appear_in_same_query!(
	accounts,
	follows,
	likes,
	posts,
	replies,
	sessions,
	timeline_order
);
