//! Diesel table definitions for the SQLite schema.
//!
//! Ids (`u128`) are stored as decimal TEXT because they do not fit in
//! SQLite's signed 64-bit integers; `seq` carries creation order.

use diesel::{allow_tables_to_appear_in_same_query, table};

table! {
	accounts (username) {
		username -> Text,
		password -> Text,
		default_visibility -> Integer,
	}
}

table! {
	sessions (token) {
		token -> Text,
		username -> Nullable<Text>,
		status -> Integer,
		expires_at -> BigInt,
	}
}

table! {
	posts (id) {
		id -> Text,
		author -> Text,
		text -> Text,
		visibility -> Integer,
		status -> Integer,
		parent -> Nullable<Text>,
		seq -> BigInt,
	}
}

table! {
	likes (post_id, username) {
		post_id -> Text,
		username -> Text,
	}
}

table! {
	replies (parent_id, child_id) {
		parent_id -> Text,
		child_id -> Text,
	}
}

table! {
	follows (follower, followee) {
		follower -> Text,
		followee -> Text,
	}
}

allow_tables_to_appear_in_same_query!(accounts, sessions, posts, likes, replies, follows);
