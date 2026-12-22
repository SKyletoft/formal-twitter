use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use diesel::connection::SimpleConnection;
use diesel::prelude::*;
use diesel::result::Error as DieselError;
use diesel::sqlite::SqliteConnection;

use crate::domain::{
	Account, Post, PostId, PostStatus, SessionId, SessionStatus, Visibility, World,
	WorldInvariantError,
};
use crate::schema::{accounts, follows, likes, posts, replies, sessions};

pub const MIGRATION_UP_SQL: &str =
	include_str!("../migrations/2026-12-22-000000_create_accounts_and_sessions/up.sql");
pub const MIGRATION_DOWN_SQL: &str =
	include_str!("../migrations/2026-12-22-000000_create_accounts_and_sessions/down.sql");
pub const POSTS_MIGRATION_UP_SQL: &str =
	include_str!("../migrations/2026-12-22-000001_create_posts_and_replies/up.sql");
pub const POSTS_MIGRATION_DOWN_SQL: &str =
	include_str!("../migrations/2026-12-22-000001_create_posts_and_replies/down.sql");
pub const FOLLOWS_MIGRATION_UP_SQL: &str =
	include_str!("../migrations/2026-12-22-000002_create_follows/up.sql");
pub const FOLLOWS_MIGRATION_DOWN_SQL: &str =
	include_str!("../migrations/2026-12-22-000002_create_follows/down.sql");

impl Visibility {
	pub const fn as_db_str(self) -> &'static str {
		match self {
			Self::Everyone => "everyone",
			Self::FollowersOnly => "followers-only",
		}
	}

	pub fn from_db_str(text: &str) -> Option<Self> {
		match text {
			"everyone" => Some(Self::Everyone),
			"followers-only" => Some(Self::FollowersOnly),
			_ => None,
		}
	}
}

impl PostStatus {
	pub const fn as_db_str(self) -> &'static str {
		match self {
			Self::Live => "live",
			Self::Deleted => "deleted",
		}
	}

	pub fn from_db_str(text: &str) -> Option<Self> {
		match text {
			"live" => Some(Self::Live),
			"deleted" => Some(Self::Deleted),
			_ => None,
		}
	}
}

#[derive(Clone, Debug, PartialEq, Eq, Queryable, Selectable)]
#[diesel(table_name = accounts)]
pub struct AccountRow {
	pub username: String,
	pub password: String,
	pub default_visibility: String,
}

impl AccountRow {
	pub fn from_account(username: &str, account: &Account) -> Self {
		Self {
			username: username.to_owned(),
			password: account.password.clone(),
			default_visibility: account.default_visibility.as_db_str().to_owned(),
		}
	}

	pub fn into_account(self) -> Option<(String, Account)> {
		let default_visibility = Visibility::from_db_str(&self.default_visibility)?;
		Some((
			self.username,
			Account {
				password: self.password,
				default_visibility,
			},
		))
	}
}

#[derive(Clone, Debug, Insertable)]
#[diesel(table_name = accounts)]
pub struct NewAccount<'a> {
	pub username: &'a str,
	pub password: &'a str,
	pub default_visibility: &'a str,
}

impl<'a> NewAccount<'a> {
	pub fn new(username: &'a str, password: &'a str, default_visibility: &'a str) -> Self {
		Self {
			username,
			password,
			default_visibility,
		}
	}

	pub fn from_account(username: &'a str, account: &'a Account) -> Self {
		Self::new(
			username,
			&account.password,
			account.default_visibility.as_db_str(),
		)
	}
}

#[derive(Clone, Debug, PartialEq, Eq, Queryable, Selectable)]
#[diesel(table_name = sessions)]
pub struct SessionRow {
	pub session_id: String,
	pub username: Option<String>,
}

impl SessionRow {
	pub fn from_status(session_id: &SessionId, status: &SessionStatus) -> Option<Self> {
		match status {
			SessionStatus::Unused => None,
			SessionStatus::Revoked => Some(Self {
				session_id: session_id.as_str().to_owned(),
				username: None,
			}),
			SessionStatus::Active(username) => Some(Self {
				session_id: session_id.as_str().to_owned(),
				username: Some(username.clone()),
			}),
		}
	}

	pub fn into_status(self) -> SessionStatus {
		match self.username {
			None => SessionStatus::Revoked,
			Some(username) => SessionStatus::Active(username),
		}
	}
}

#[derive(Clone, Debug, Insertable)]
#[diesel(table_name = sessions)]
pub struct NewSession<'a> {
	pub session_id: &'a str,
	pub username: Option<&'a str>,
}

impl<'a> NewSession<'a> {
	pub fn from_row(row: &'a SessionRow) -> Self {
		Self {
			session_id: &row.session_id,
			username: row.username.as_deref(),
		}
	}
}

#[derive(Clone, Debug, PartialEq, Eq, Queryable, Selectable)]
#[diesel(table_name = posts)]
pub struct PostRow {
	pub post_id: String,
	pub author: String,
	pub text: String,
	pub visibility: String,
	pub status: String,
	pub parent_id: Option<String>,
}

impl PostRow {
	pub fn from_post(post_id: &PostId, post: &Post) -> Self {
		Self {
			post_id: post_id.as_str().to_owned(),
			author: post.author.clone(),
			text: post.text.clone(),
			visibility: post.visibility.as_db_str().to_owned(),
			status: post.status.as_db_str().to_owned(),
			parent_id: post
				.parent
				.as_ref()
				.map(|parent| parent.as_str().to_owned()),
		}
	}

	pub fn into_post(self) -> Option<(PostId, Post)> {
		let visibility = Visibility::from_db_str(&self.visibility)?;
		let status = PostStatus::from_db_str(&self.status)?;
		Some((
			PostId::new(self.post_id),
			Post {
				author: self.author,
				text: self.text,
				visibility,
				status,
				likes: Vec::new(),
				replies: Vec::new(),
				parent: self.parent_id.map(PostId::new),
			},
		))
	}
}

#[derive(Clone, Debug, Insertable)]
#[diesel(table_name = posts)]
pub struct NewPost<'a> {
	pub post_id: &'a str,
	pub author: &'a str,
	pub text: &'a str,
	pub visibility: &'a str,
	pub status: &'a str,
	pub parent_id: Option<&'a str>,
}

impl<'a> NewPost<'a> {
	pub fn new(
		post_id: &'a str,
		author: &'a str,
		text: &'a str,
		visibility: &'a str,
		status: &'a str,
		parent_id: Option<&'a str>,
	) -> Self {
		Self {
			post_id,
			author,
			text,
			visibility,
			status,
			parent_id,
		}
	}

	pub fn from_row(row: &'a PostRow) -> Self {
		Self {
			post_id: &row.post_id,
			author: &row.author,
			text: &row.text,
			visibility: &row.visibility,
			status: &row.status,
			parent_id: row.parent_id.as_deref(),
		}
	}

	pub fn from_post(post_id: &'a PostId, post: &'a Post) -> Self {
		Self {
			post_id: post_id.as_str(),
			author: &post.author,
			text: &post.text,
			visibility: post.visibility.as_db_str(),
			status: post.status.as_db_str(),
			parent_id: post.parent.as_ref().map(PostId::as_str),
		}
	}
}

#[derive(Clone, Debug, PartialEq, Eq, Queryable, Selectable)]
#[diesel(table_name = replies)]
pub struct ReplyRow {
	pub parent_id: String,
	pub child_id: String,
	pub position: i32,
}

impl ReplyRow {
	pub fn new(parent_id: &PostId, child_id: &PostId, position: i32) -> Self {
		Self {
			parent_id: parent_id.as_str().to_owned(),
			child_id: child_id.as_str().to_owned(),
			position,
		}
	}

	pub fn into_entry(self) -> (PostId, PostId, i32) {
		(
			PostId::new(self.parent_id),
			PostId::new(self.child_id),
			self.position,
		)
	}
}

#[derive(Clone, Debug, Insertable)]
#[diesel(table_name = replies)]
pub struct NewReply<'a> {
	pub parent_id: &'a str,
	pub child_id: &'a str,
	pub position: i32,
}

impl<'a> NewReply<'a> {
	pub fn new(parent_id: &'a str, child_id: &'a str, position: i32) -> Self {
		Self {
			parent_id,
			child_id,
			position,
		}
	}

	pub fn from_row(row: &'a ReplyRow) -> Self {
		Self {
			parent_id: &row.parent_id,
			child_id: &row.child_id,
			position: row.position,
		}
	}
}

#[derive(Clone, Debug, PartialEq, Eq, Queryable, Selectable)]
#[diesel(table_name = likes)]
pub struct LikeRow {
	pub post_id: String,
	pub username: String,
	pub position: i32,
}

impl LikeRow {
	pub fn new(post_id: &PostId, username: String, position: i32) -> Self {
		Self {
			post_id: post_id.as_str().to_owned(),
			username,
			position,
		}
	}

	pub fn into_entry(self) -> (PostId, String, i32) {
		(PostId::new(self.post_id), self.username, self.position)
	}
}

#[derive(Clone, Debug, Insertable)]
#[diesel(table_name = likes)]
pub struct NewLike<'a> {
	pub post_id: &'a str,
	pub username: &'a str,
	pub position: i32,
}

impl<'a> NewLike<'a> {
	pub fn new(post_id: &'a str, username: &'a str, position: i32) -> Self {
		Self {
			post_id,
			username,
			position,
		}
	}

	pub fn from_row(row: &'a LikeRow) -> Self {
		Self {
			post_id: &row.post_id,
			username: &row.username,
			position: row.position,
		}
	}
}

#[derive(Clone, Debug, PartialEq, Eq, Queryable, Selectable)]
#[diesel(table_name = follows)]
pub struct FollowRow {
	pub follower: String,
	pub followee: String,
}

impl FollowRow {
	pub fn new(follower: &str, followee: &str) -> Self {
		Self {
			follower: follower.to_owned(),
			followee: followee.to_owned(),
		}
	}

	pub fn into_pair(self) -> (String, String) {
		(self.follower, self.followee)
	}
}

#[derive(Clone, Debug, Insertable)]
#[diesel(table_name = follows)]
pub struct NewFollow<'a> {
	pub follower: &'a str,
	pub followee: &'a str,
}

impl<'a> NewFollow<'a> {
	pub fn new(follower: &'a str, followee: &'a str) -> Self {
		Self { follower, followee }
	}

	pub fn from_row(row: &'a FollowRow) -> Self {
		Self {
			follower: row.follower.as_str(),
			followee: row.followee.as_str(),
		}
	}
}

#[derive(Debug)]
pub enum LoadError {
	Database(DieselError),
	InvalidVisibility { username: String, value: String },
	InvalidPostVisibility { post_id: String, value: String },
	InvalidPostStatus { post_id: String, value: String },
	OrphanReply { parent_id: String, child_id: String },
	OrphanLike { post_id: String, username: String },
	Invariant(WorldInvariantError),
}

impl fmt::Display for LoadError {
	fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
		match self {
			Self::Database(error) => write!(f, "database error: {error}"),
			Self::InvalidVisibility { username, value } => {
				write!(f, "invalid visibility {value:?} for account {username:?}")
			}
			Self::InvalidPostVisibility { post_id, value } => {
				write!(f, "invalid visibility {value:?} for post {post_id:?}")
			}
			Self::InvalidPostStatus { post_id, value } => {
				write!(f, "invalid status {value:?} for post {post_id:?}")
			}
			Self::OrphanReply {
				parent_id,
				child_id,
			} => {
				write!(
					f,
					"reply {child_id:?} references missing post {parent_id:?}"
				)
			}
			Self::OrphanLike { post_id, username } => {
				write!(
					f,
					"like by {username:?} references missing post {post_id:?}"
				)
			}
			Self::Invariant(error) => write!(f, "world invariant violation: {error:?}"),
		}
	}
}

impl std::error::Error for LoadError {}

impl From<DieselError> for LoadError {
	fn from(error: DieselError) -> Self {
		Self::Database(error)
	}
}

impl From<WorldInvariantError> for LoadError {
	fn from(error: WorldInvariantError) -> Self {
		Self::Invariant(error)
	}
}

pub fn establish(
	database_url: &str,
) -> Result<SqliteConnection, Box<dyn std::error::Error + Send + Sync>> {
	let mut connection = SqliteConnection::establish(database_url)?;
	configure_connection(&mut connection)?;
	Ok(connection)
}

pub fn configure_connection(connection: &mut SqliteConnection) -> QueryResult<()> {
	connection.batch_execute("PRAGMA foreign_keys = ON;")
}

pub fn apply_migration(connection: &mut SqliteConnection) -> QueryResult<()> {
	connection.batch_execute(MIGRATION_UP_SQL)?;
	connection.batch_execute(POSTS_MIGRATION_UP_SQL)?;
	connection.batch_execute(FOLLOWS_MIGRATION_UP_SQL)
}

pub fn load_accounts(
	connection: &mut SqliteConnection,
) -> Result<BTreeMap<String, Account>, LoadError> {
	let rows = accounts::table
		.select(AccountRow::as_select())
		.load::<AccountRow>(connection)?;
	let mut loaded = BTreeMap::new();
	for row in rows {
		let AccountRow {
			username,
			password,
			default_visibility,
		} = row;
		let Some(visibility) = Visibility::from_db_str(&default_visibility) else {
			return Err(LoadError::InvalidVisibility {
				username,
				value: default_visibility,
			});
		};
		loaded.insert(
			username,
			Account {
				password,
				default_visibility: visibility,
			},
		);
	}
	Ok(loaded)
}

pub fn load_sessions(
	connection: &mut SqliteConnection,
) -> Result<BTreeMap<SessionId, SessionStatus>, LoadError> {
	let rows = sessions::table
		.select(SessionRow::as_select())
		.load::<SessionRow>(connection)?;
	let mut loaded = BTreeMap::new();
	for row in rows {
		let session_id = SessionId::new(row.session_id.as_str());
		let status = row.into_status();
		loaded.insert(session_id, status);
	}
	Ok(loaded)
}

pub fn load_replies(
	connection: &mut SqliteConnection,
) -> Result<BTreeMap<PostId, Vec<PostId>>, LoadError> {
	let rows = replies::table
		.order((replies::parent_id.asc(), replies::position.asc()))
		.select(ReplyRow::as_select())
		.load::<ReplyRow>(connection)?;
	let mut loaded: BTreeMap<PostId, Vec<PostId>> = BTreeMap::new();
	for row in rows {
		let (parent_id, child_id, _) = row.into_entry();
		loaded.entry(parent_id).or_default().push(child_id);
	}
	Ok(loaded)
}

pub fn load_likes(
	connection: &mut SqliteConnection,
) -> Result<BTreeMap<PostId, Vec<String>>, LoadError> {
	let rows = likes::table
		.order((likes::post_id.asc(), likes::position.asc()))
		.select(LikeRow::as_select())
		.load::<LikeRow>(connection)?;
	let mut loaded: BTreeMap<PostId, Vec<String>> = BTreeMap::new();
	for row in rows {
		let (post_id, username, _) = row.into_entry();
		loaded.entry(post_id).or_default().push(username);
	}
	Ok(loaded)
}

pub fn load_follows(
	connection: &mut SqliteConnection,
) -> Result<BTreeSet<(String, String)>, LoadError> {
	let rows = follows::table
		.order((follows::follower.asc(), follows::followee.asc()))
		.select(FollowRow::as_select())
		.load::<FollowRow>(connection)?;
	Ok(rows.into_iter().map(FollowRow::into_pair).collect())
}

pub fn load_posts(connection: &mut SqliteConnection) -> Result<BTreeMap<PostId, Post>, LoadError> {
	let rows = posts::table
		.select(PostRow::as_select())
		.load::<PostRow>(connection)?;
	let mut loaded = BTreeMap::new();
	for row in rows {
		let Some(visibility) = Visibility::from_db_str(&row.visibility) else {
			return Err(LoadError::InvalidPostVisibility {
				post_id: row.post_id,
				value: row.visibility,
			});
		};
		let Some(status) = PostStatus::from_db_str(&row.status) else {
			return Err(LoadError::InvalidPostStatus {
				post_id: row.post_id,
				value: row.status,
			});
		};
		let post_id = PostId::new(row.post_id);
		loaded.insert(
			post_id,
			Post {
				author: row.author,
				text: row.text,
				visibility,
				status,
				likes: Vec::new(),
				replies: Vec::new(),
				parent: row.parent_id.map(PostId::new),
			},
		);
	}

	for (parent_id, child_ids) in load_replies(connection)? {
		if !loaded.contains_key(&parent_id) {
			let child_id = child_ids
				.first()
				.map(PostId::as_str)
				.unwrap_or_default()
				.to_owned();
			return Err(LoadError::OrphanReply {
				parent_id: parent_id.as_str().to_owned(),
				child_id,
			});
		}
		for child_id in &child_ids {
			if !loaded.contains_key(child_id) {
				return Err(LoadError::OrphanReply {
					parent_id: parent_id.as_str().to_owned(),
					child_id: child_id.as_str().to_owned(),
				});
			}
		}
		if let Some(post) = loaded.get_mut(&parent_id) {
			post.replies = child_ids;
		}
	}
	for (post_id, usernames) in load_likes(connection)? {
		if !loaded.contains_key(&post_id) {
			let username = usernames.first().cloned().unwrap_or_default();
			return Err(LoadError::OrphanLike {
				post_id: post_id.as_str().to_owned(),
				username,
			});
		}
		if let Some(post) = loaded.get_mut(&post_id) {
			post.likes = usernames;
		}
	}
	Ok(loaded)
}

pub fn load_world(connection: &mut SqliteConnection) -> Result<World, LoadError> {
	connection.transaction(|connection| {
		let accounts = load_accounts(connection)?;
		let sessions = load_sessions(connection)?;
		let posts = load_posts(connection)?;
		let follows = load_follows(connection)?;
		Ok(World::try_new(
			accounts,
			sessions,
			posts,
			follows,
			Vec::new(),
		)?)
	})
}

#[cfg(test)]
mod tests {
	use quickcheck::{Arbitrary, Gen};
	use quickcheck_macros::quickcheck;

	use super::*;
	use crate::domain::WorldInvariantError;
	use crate::schema::{accounts, follows, likes, posts, replies, sessions};

	fn setup() -> SqliteConnection {
		let mut connection = establish(":memory:").expect("in-memory sqlite connects");
		apply_migration(&mut connection).expect("up migration applies");
		connection
	}

	fn base_post(author: &str) -> Post {
		Post {
			author: author.to_owned(),
			text: String::new(),
			visibility: Visibility::Everyone,
			status: PostStatus::Live,
			likes: Vec::new(),
			replies: Vec::new(),
			parent: None,
		}
	}

	fn insert_post_row(
		connection: &mut SqliteConnection,
		post_id: &PostId,
		post: &Post,
	) -> QueryResult<usize> {
		let new_post = NewPost::from_post(post_id, post);
		diesel::insert_into(posts::table)
			.values(&new_post)
			.execute(connection)
	}

	fn insert_raw_post_row(
		connection: &mut SqliteConnection,
		post_id: &str,
		author: &str,
		text: &str,
		visibility: &str,
		status: &str,
		parent_id: Option<&str>,
	) -> QueryResult<usize> {
		let new_post = NewPost::new(post_id, author, text, visibility, status, parent_id);
		diesel::insert_into(posts::table)
			.values(&new_post)
			.execute(connection)
	}

	fn insert_reply_row(
		connection: &mut SqliteConnection,
		parent_id: &PostId,
		child_id: &PostId,
		position: i32,
	) -> QueryResult<usize> {
		let row = ReplyRow::new(parent_id, child_id, position);
		let new_reply = NewReply::from_row(&row);
		diesel::insert_into(replies::table)
			.values(&new_reply)
			.execute(connection)
	}

	fn insert_like_row(
		connection: &mut SqliteConnection,
		post_id: &PostId,
		username: &str,
		position: i32,
	) -> QueryResult<usize> {
		let row = LikeRow::new(post_id, username.to_owned(), position);
		let new_like = NewLike::from_row(&row);
		diesel::insert_into(likes::table)
			.values(&new_like)
			.execute(connection)
	}

	fn select_post_row(connection: &mut SqliteConnection, post_id: &str) -> Option<PostRow> {
		posts::table
			.filter(posts::post_id.eq(post_id))
			.select(PostRow::as_select())
			.first::<PostRow>(connection)
			.optional()
			.expect("post select succeeds")
	}

	fn select_replies_for(connection: &mut SqliteConnection, parent_id: &str) -> Vec<ReplyRow> {
		replies::table
			.filter(replies::parent_id.eq(parent_id))
			.order(replies::position.asc())
			.select(ReplyRow::as_select())
			.load::<ReplyRow>(connection)
			.expect("replies select succeeds")
	}

	fn select_likes_for(connection: &mut SqliteConnection, post_id: &str) -> Vec<LikeRow> {
		likes::table
			.filter(likes::post_id.eq(post_id))
			.order(likes::position.asc())
			.select(LikeRow::as_select())
			.load::<LikeRow>(connection)
			.expect("likes select succeeds")
	}

	fn insert_follow_row(
		connection: &mut SqliteConnection,
		follower: &str,
		followee: &str,
	) -> QueryResult<usize> {
		let row = FollowRow::new(follower, followee);
		let new_follow = NewFollow::from_row(&row);
		diesel::insert_into(follows::table)
			.values(&new_follow)
			.execute(connection)
	}

	fn select_follow_row(
		connection: &mut SqliteConnection,
		follower: &str,
		followee: &str,
	) -> Option<FollowRow> {
		follows::table
			.filter(
				follows::follower
					.eq(follower)
					.and(follows::followee.eq(followee)),
			)
			.select(FollowRow::as_select())
			.first::<FollowRow>(connection)
			.optional()
			.expect("follow select succeeds")
	}

	fn select_follows(connection: &mut SqliteConnection) -> Vec<FollowRow> {
		follows::table
			.order((follows::follower.asc(), follows::followee.asc()))
			.select(FollowRow::as_select())
			.load::<FollowRow>(connection)
			.expect("follows select succeeds")
	}

	fn delete_post(connection: &mut SqliteConnection, post_id: &str) -> QueryResult<usize> {
		diesel::delete(posts::table.filter(posts::post_id.eq(post_id))).execute(connection)
	}

	fn insert_account_row(
		connection: &mut SqliteConnection,
		username: &str,
		account: &Account,
	) -> QueryResult<usize> {
		let new_account = NewAccount::from_account(username, account);
		diesel::insert_into(accounts::table)
			.values(&new_account)
			.execute(connection)
	}

	fn insert_raw_account(
		connection: &mut SqliteConnection,
		username: &str,
		password: &str,
		default_visibility: &str,
	) -> QueryResult<usize> {
		let new_account = NewAccount::new(username, password, default_visibility);
		diesel::insert_into(accounts::table)
			.values(&new_account)
			.execute(connection)
	}

	fn insert_session_row(
		connection: &mut SqliteConnection,
		session_id: &SessionId,
		status: &SessionStatus,
	) -> QueryResult<usize> {
		match SessionRow::from_status(session_id, status) {
			Some(row) => insert_encoded_session(connection, &row),
			None => Ok(0),
		}
	}

	fn insert_encoded_session(
		connection: &mut SqliteConnection,
		row: &SessionRow,
	) -> QueryResult<usize> {
		let new_session = NewSession::from_row(row);
		diesel::insert_into(sessions::table)
			.values(&new_session)
			.execute(connection)
	}

	fn select_account_row(connection: &mut SqliteConnection, username: &str) -> Option<AccountRow> {
		accounts::table
			.filter(accounts::username.eq(username))
			.select(AccountRow::as_select())
			.first::<AccountRow>(connection)
			.optional()
			.expect("account select succeeds")
	}

	fn select_session_row(
		connection: &mut SqliteConnection,
		session_id: &str,
	) -> Option<SessionRow> {
		sessions::table
			.filter(sessions::session_id.eq(session_id))
			.select(SessionRow::as_select())
			.first::<SessionRow>(connection)
			.optional()
			.expect("session select succeeds")
	}

	fn delete_account(connection: &mut SqliteConnection, username: &str) -> QueryResult<usize> {
		diesel::delete(accounts::table.filter(accounts::username.eq(username))).execute(connection)
	}

	// Matches `account-database-roundtrip` and `account-row-roundtrip`.
	#[test]
	fn account_round_trips_password_and_visibility() {
		let mut connection = setup();
		let account = Account {
			password: "secret".to_owned(),
			default_visibility: Visibility::FollowersOnly,
		};
		insert_account_row(&mut connection, "alice", &account).expect("account inserts");

		let row = select_account_row(&mut connection, "alice").expect("account exists");
		assert_eq!(row, AccountRow::from_account("alice", &account));
		let (username, loaded) = row.into_account().expect("valid visibility decodes");
		assert_eq!(username, "alice");
		assert_eq!(loaded, account);
		assert!(select_account_row(&mut connection, "bob").is_none());
	}

	// Matches `insert-account-check-exact` and `visibility-decode-exact`.
	#[test]
	fn invalid_visibility_is_rejected() {
		let mut connection = setup();
		let result = insert_raw_account(&mut connection, "alice", "secret", "invalid");
		assert!(result.is_err());
		assert_eq!(Visibility::from_db_str("invalid"), None);
	}

	// Matches `insert-account-twice-rejected` and `insert-session-twice-rejected`.
	#[test]
	fn duplicate_usernames_and_session_ids_are_rejected() {
		let mut connection = setup();
		let account = Account {
			password: "secret".to_owned(),
			default_visibility: Visibility::Everyone,
		};
		insert_account_row(&mut connection, "alice", &account).expect("first account inserts");
		assert!(insert_account_row(&mut connection, "alice", &account).is_err());

		let session_id = SessionId::new("s1");
		insert_session_row(&mut connection, &session_id, &SessionStatus::Revoked)
			.expect("first session inserts");
		assert!(insert_session_row(&mut connection, &session_id, &SessionStatus::Revoked).is_err());
	}

	// Matches `session-row-roundtrip`, `session-row-preserves-id`, and
	// `session-stored-iff-used`.
	#[test]
	fn session_status_encoding_round_trips() {
		let mut connection = setup();
		let account = Account {
			password: "secret".to_owned(),
			default_visibility: Visibility::Everyone,
		};
		insert_account_row(&mut connection, "alice", &account).expect("account inserts");

		let active_id = SessionId::new("active-sid");
		let active = SessionStatus::Active("alice".to_owned());
		insert_session_row(&mut connection, &active_id, &active).expect("active session inserts");
		let active_row =
			select_session_row(&mut connection, active_id.as_str()).expect("active row exists");
		assert_eq!(
			active_row,
			SessionRow::from_status(&active_id, &active).expect("active encodes")
		);
		assert_eq!(active_row.into_status(), active);

		let revoked_id = SessionId::new("revoked-sid");
		insert_session_row(&mut connection, &revoked_id, &SessionStatus::Revoked)
			.expect("revoked session inserts");
		let revoked_row =
			select_session_row(&mut connection, revoked_id.as_str()).expect("revoked row exists");
		assert_eq!(revoked_row.username, None);
		assert_eq!(revoked_row.into_status(), SessionStatus::Revoked);

		let unused_id = SessionId::new("unused-sid");
		assert!(select_session_row(&mut connection, unused_id.as_str()).is_none());
		assert_eq!(
			SessionRow::from_status(&unused_id, &SessionStatus::Unused),
			None
		);
	}

	// Matches `insert-active-session-without-account-rejected` and
	// `insert-active-session-requires-account`.
	#[test]
	fn active_session_requires_existing_account() {
		let mut connection = setup();
		let session_id = SessionId::new("s1");
		let status = SessionStatus::Active("ghost".to_owned());
		let row = SessionRow::from_status(&session_id, &status).expect("active encodes");
		assert!(insert_encoded_session(&mut connection, &row).is_err());
	}

	// Matches `insert-revoked-session-without-account-allowed`.
	#[test]
	fn revoked_session_without_account_is_allowed() {
		let mut connection = setup();
		let session_id = SessionId::new("s1");
		insert_session_row(&mut connection, &session_id, &SessionStatus::Revoked)
			.expect("revoked session inserts");
		let row =
			select_session_row(&mut connection, session_id.as_str()).expect("revoked row exists");
		assert_eq!(row.username, None);
	}

	// Matches `account-then-active-session-delete-blocked-account` and SQLite
	// `ON DELETE RESTRICT`.
	#[test]
	fn deleting_account_referenced_by_active_session_fails() {
		let mut connection = setup();
		let account = Account {
			password: "secret".to_owned(),
			default_visibility: Visibility::Everyone,
		};
		insert_account_row(&mut connection, "alice", &account).expect("account inserts");
		let session_id = SessionId::new("s1");
		insert_session_row(
			&mut connection,
			&session_id,
			&SessionStatus::Active("alice".to_owned()),
		)
		.expect("active session inserts");
		assert!(delete_account(&mut connection, "alice").is_err());
	}

	// Matches `insert-active-session-requires-account` and
	// `active-session-row-has-account`.
	#[test]
	fn sessions_join_accounts() {
		let mut connection = setup();
		let account = Account {
			password: "secret".to_owned(),
			default_visibility: Visibility::Everyone,
		};
		insert_account_row(&mut connection, "alice", &account).expect("account inserts");
		let active_id = SessionId::new("s1");
		insert_session_row(
			&mut connection,
			&active_id,
			&SessionStatus::Active("alice".to_owned()),
		)
		.expect("active session inserts");
		let revoked_id = SessionId::new("s2");
		insert_session_row(&mut connection, &revoked_id, &SessionStatus::Revoked)
			.expect("revoked session inserts");

		let rows: Vec<(String, String)> = sessions::table
			.inner_join(accounts::table)
			.select((sessions::session_id, accounts::username))
			.load::<(String, String)>(&mut connection)
			.expect("join query succeeds");
		assert_eq!(rows, vec![("s1".to_owned(), "alice".to_owned())]);
	}

	// The loaded world satisfies the spec invariants proved by
	// `only-used-sids-sound`, `only-used-sids-complete`, and
	// `only-valid-sessions-sound`.
	#[test]
	fn loader_reconstructs_valid_world() {
		let mut connection = setup();
		let account = Account {
			password: "secret".to_owned(),
			default_visibility: Visibility::FollowersOnly,
		};
		insert_account_row(&mut connection, "alice", &account).expect("account inserts");
		let active_id = SessionId::new("s1");
		insert_session_row(
			&mut connection,
			&active_id,
			&SessionStatus::Active("alice".to_owned()),
		)
		.expect("active session inserts");
		let revoked_id = SessionId::new("s2");
		insert_session_row(&mut connection, &revoked_id, &SessionStatus::Revoked)
			.expect("revoked session inserts");

		let world = load_world(&mut connection).expect("valid database loads");
		assert_eq!(world.validate(), Ok(()));
		assert_eq!(world.account_at("alice"), Some(&account));
		assert_eq!(
			world.session_at(&active_id),
			SessionStatus::Active("alice".to_owned())
		);
		assert_eq!(world.session_at(&revoked_id), SessionStatus::Revoked);
		assert_eq!(
			world.session_at(&SessionId::new("missing")),
			SessionStatus::Unused
		);
		let used: BTreeSet<SessionId> = world.used_session_ids().cloned().collect();
		assert_eq!(used, BTreeSet::from([active_id, revoked_id]));
	}

	// Matches `only_valid_sessions_rejects_active_session_without_account` via
	// the loader's `World::try_new` validation path.
	#[test]
	fn loader_rejects_active_session_without_account() {
		let mut connection = SqliteConnection::establish(":memory:").expect("sqlite connects");
		apply_migration(&mut connection).expect("up migration applies");
		let session_id = SessionId::new("ghost-sid");
		insert_session_row(
			&mut connection,
			&session_id,
			&SessionStatus::Active("ghost".to_owned()),
		)
		.expect("foreign keys are off so raw row inserts");

		let result = load_world(&mut connection);
		assert!(matches!(
			result,
			Err(LoadError::Invariant(WorldInvariantError::OnlyValidSessions {
				session,
				username,
			})) if session == session_id && username == "ghost"
		));
	}

	// Matches `post-row-roundtrip`, `post-row-preserves-id`, and
	// `post-database-roundtrip`.
	#[test]
	fn post_round_trips_fields_and_optional_parent() {
		let mut connection = setup();
		let root_id = PostId::new("p0");
		let mut root = base_post("alice");
		root.text = "root".to_owned();
		root.visibility = Visibility::FollowersOnly;
		root.status = PostStatus::Deleted;
		insert_post_row(&mut connection, &root_id, &root).expect("root post inserts");

		let child_id = PostId::new("p1");
		let mut child = base_post("bob");
		child.text = "reply".to_owned();
		child.parent = Some(root_id.clone());
		insert_post_row(&mut connection, &child_id, &child).expect("child post inserts");

		let root_row = select_post_row(&mut connection, root_id.as_str()).expect("root exists");
		assert_eq!(root_row, PostRow::from_post(&root_id, &root));
		assert_eq!(root_row.into_post(), Some((root_id.clone(), root)));

		let child_row = select_post_row(&mut connection, child_id.as_str()).expect("child exists");
		let child_row_again = child_row.clone();
		assert_eq!(child_row.post_id, child_id.as_str());
		assert_eq!(child_row_again.into_post(), Some((child_id, child)));
		assert!(select_post_row(&mut connection, "missing").is_none());
	}

	// Matches `post-status-roundtrip` and `post-status-decode-exact`.
	#[test]
	fn post_status_encoding_is_exact() {
		assert_eq!(PostStatus::from_db_str("live"), Some(PostStatus::Live));
		assert_eq!(
			PostStatus::from_db_str("deleted"),
			Some(PostStatus::Deleted)
		);
		assert_eq!(PostStatus::from_db_str("invalid"), None);
		assert_eq!(PostStatus::Live.as_db_str(), "live");
		assert_eq!(PostStatus::Deleted.as_db_str(), "deleted");
	}

	// Matches `insert-post-visibility-check-exact` and
	// `insert-post-status-check-exact`.
	#[test]
	fn invalid_post_labels_are_rejected() {
		let mut connection = setup();
		assert!(
			insert_raw_post_row(&mut connection, "p0", "alice", "t", "invalid", "live", None)
				.is_err()
		);
		assert!(
			insert_raw_post_row(
				&mut connection,
				"p1",
				"alice",
				"t",
				"everyone",
				"invalid",
				None
			)
			.is_err()
		);
	}

	// Matches `insert-post-duplicate-rejected` and `insert-post-twice-rejected`.
	#[test]
	fn duplicate_post_ids_are_rejected() {
		let mut connection = setup();
		let post_id = PostId::new("p0");
		let post = base_post("alice");
		insert_post_row(&mut connection, &post_id, &post).expect("first post inserts");
		assert!(insert_post_row(&mut connection, &post_id, &post).is_err());
	}

	// Matches `reply-row-roundtrip` and `reply-order-preserved`.
	#[test]
	fn reply_rows_round_trip_in_position_order() {
		let mut connection = setup();
		let parent = PostId::new("p0");
		let child_a = PostId::new("p1");
		let child_b = PostId::new("p2");
		let child_c = PostId::new("p3");
		for id in [&parent, &child_a, &child_b, &child_c] {
			insert_post_row(&mut connection, id, &base_post("alice")).expect("post inserts");
		}
		insert_reply_row(&mut connection, &parent, &child_a, 30).expect("reply inserts");
		insert_reply_row(&mut connection, &parent, &child_c, 20).expect("reply inserts");
		insert_reply_row(&mut connection, &parent, &child_b, 10).expect("reply inserts");

		let rows = select_replies_for(&mut connection, parent.as_str());
		assert_eq!(
			rows,
			vec![
				ReplyRow::new(&parent, &child_b, 10),
				ReplyRow::new(&parent, &child_c, 20),
				ReplyRow::new(&parent, &child_a, 30),
			]
		);
		assert_eq!(rows[0].clone().into_entry(), (parent.clone(), child_b, 10));
	}

	// Matches `insert-reply-duplicate-pair-rejected` and
	// `insert-reply-duplicate-position-rejected`.
	#[test]
	fn duplicate_replies_and_positions_are_rejected() {
		let mut connection = setup();
		let parent = PostId::new("p0");
		let child_a = PostId::new("p1");
		let child_b = PostId::new("p2");
		for id in [&parent, &child_a, &child_b] {
			insert_post_row(&mut connection, id, &base_post("alice")).expect("post inserts");
		}
		insert_reply_row(&mut connection, &parent, &child_a, 0).expect("reply inserts");
		assert!(insert_reply_row(&mut connection, &parent, &child_a, 1).is_err());
		assert!(insert_reply_row(&mut connection, &parent, &child_b, 0).is_err());
	}

	// Matches `insert-self-reply-rejected`.
	#[test]
	fn self_replies_are_rejected() {
		let mut connection = setup();
		let post_id = PostId::new("p0");
		insert_post_row(&mut connection, &post_id, &base_post("alice")).expect("post inserts");
		assert!(insert_reply_row(&mut connection, &post_id, &post_id, 0).is_err());
	}

	// Matches `insert-reply-missing-parent-rejected` and
	// `insert-reply-missing-child-rejected`.
	#[test]
	fn replies_require_existing_posts() {
		let mut connection = setup();
		let parent = PostId::new("p0");
		let child = PostId::new("p1");
		insert_post_row(&mut connection, &parent, &base_post("alice")).expect("parent inserts");
		assert!(insert_reply_row(&mut connection, &parent, &child, 0).is_err());

		let mut connection = setup();
		insert_post_row(&mut connection, &child, &base_post("bob")).expect("child inserts");
		assert!(insert_reply_row(&mut connection, &parent, &child, 0).is_err());
	}

	// Matches `delete-post-blocked-by-inserted-reply-parent` and
	// `delete-post-blocked-by-inserted-reply-child`.
	#[test]
	fn deleting_post_referenced_by_reply_is_blocked() {
		let mut connection = setup();
		let parent = PostId::new("p0");
		let child = PostId::new("p1");
		insert_post_row(&mut connection, &parent, &base_post("alice")).expect("parent inserts");
		insert_post_row(&mut connection, &child, &base_post("bob")).expect("child inserts");
		insert_reply_row(&mut connection, &parent, &child, 0).expect("reply inserts");
		assert!(delete_post(&mut connection, parent.as_str()).is_err());
		assert!(delete_post(&mut connection, child.as_str()).is_err());
	}

	// Matches `unknown-author-and-unlisted-parent-allowed`.
	#[test]
	fn unknown_author_and_unlisted_parent_are_allowed() {
		let mut connection = setup();
		let post_id = PostId::new("p0");
		let missing_parent = PostId::new("missing");
		let mut post = base_post("ghost");
		post.parent = Some(missing_parent.clone());
		insert_post_row(&mut connection, &post_id, &post).expect("post inserts");
		let row = select_post_row(&mut connection, post_id.as_str()).expect("post exists");
		assert_eq!(row.into_post(), Some((post_id, post)));
	}

	// Matches `like-row-roundtrip` and `like-order-preserved`.
	#[test]
	fn like_rows_round_trip_in_position_order() {
		let mut connection = setup();
		let post_id = PostId::new("p0");
		insert_post_row(&mut connection, &post_id, &base_post("alice")).expect("post inserts");
		insert_like_row(&mut connection, &post_id, "ghost", 30).expect("like inserts");
		insert_like_row(&mut connection, &post_id, "bob", 20).expect("like inserts");
		insert_like_row(&mut connection, &post_id, "alice", 10).expect("like inserts");

		let rows = select_likes_for(&mut connection, post_id.as_str());
		assert_eq!(
			rows,
			vec![
				LikeRow::new(&post_id, "alice".to_owned(), 10),
				LikeRow::new(&post_id, "bob".to_owned(), 20),
				LikeRow::new(&post_id, "ghost".to_owned(), 30),
			]
		);
		assert_eq!(
			rows[0].clone().into_entry(),
			(post_id.clone(), "alice".to_owned(), 10)
		);
	}

	// Matches `insert-like-duplicate-pair-rejected` and
	// `insert-like-duplicate-position-rejected`.
	#[test]
	fn duplicate_likes_and_positions_are_rejected() {
		let mut connection = setup();
		let post_id = PostId::new("p0");
		insert_post_row(&mut connection, &post_id, &base_post("alice")).expect("post inserts");
		insert_like_row(&mut connection, &post_id, "bob", 0).expect("like inserts");
		assert!(insert_like_row(&mut connection, &post_id, "bob", 1).is_err());
		assert!(insert_like_row(&mut connection, &post_id, "alice", 0).is_err());
	}

	// Matches `insert-like-missing-post-rejected` and
	// `insert-like-unknown-user-allowed`.
	#[test]
	fn likes_require_existing_posts_and_allow_unknown_users() {
		let mut connection = setup();
		let post_id = PostId::new("p0");
		assert!(insert_like_row(&mut connection, &post_id, "ghost", 0).is_err());

		insert_post_row(&mut connection, &post_id, &base_post("alice")).expect("post inserts");
		insert_like_row(&mut connection, &post_id, "ghost", 0).expect("unknown liker allowed");
		let rows = select_likes_for(&mut connection, post_id.as_str());
		assert_eq!(rows, vec![LikeRow::new(&post_id, "ghost".to_owned(), 0)]);
	}

	// Matches `delete-post-blocked-by-inserted-like`.
	#[test]
	fn deleting_post_referenced_by_like_is_blocked() {
		let mut connection = setup();
		let post_id = PostId::new("p0");
		insert_post_row(&mut connection, &post_id, &base_post("alice")).expect("post inserts");
		insert_like_row(&mut connection, &post_id, "bob", 0).expect("like inserts");
		assert!(delete_post(&mut connection, post_id.as_str()).is_err());
	}

	// Matches `post-database-roundtrip`, `reply-database-roundtrip`,
	// `like-database-roundtrip`, and `only-valid-replies-sound`.
	#[test]
	fn loader_reconstructs_posts_replies_and_likes() {
		let mut connection = setup();
		let parent_id = PostId::new("p0");
		let child_id = PostId::new("p1");
		let mut parent = base_post("alice");
		parent.text = "hello".to_owned();
		parent.visibility = Visibility::FollowersOnly;
		parent.likes = vec!["bob".to_owned(), "ghost".to_owned()];
		parent.replies = vec![child_id.clone()];
		let mut child = base_post("bob");
		child.parent = Some(parent_id.clone());

		insert_post_row(&mut connection, &parent_id, &parent).expect("parent inserts");
		insert_post_row(&mut connection, &child_id, &child).expect("child inserts");
		insert_reply_row(&mut connection, &parent_id, &child_id, 0).expect("reply inserts");
		insert_like_row(&mut connection, &parent_id, "bob", 10).expect("like inserts");
		insert_like_row(&mut connection, &parent_id, "ghost", 20).expect("like inserts");

		let world = load_world(&mut connection).expect("valid database loads");
		assert_eq!(world.validate(), Ok(()));
		assert_eq!(world.post_at(&parent_id), Some(&parent));
		assert_eq!(world.post_at(&child_id), Some(&child));
		let used: BTreeSet<PostId> = world.used_post_ids().cloned().collect();
		assert_eq!(used, BTreeSet::from([parent_id, child_id]));
	}

	// Matches `only-valid-replies-sound` via `World::try_new` on loaded data.
	#[test]
	fn loader_rejects_reply_with_wrong_parent() {
		let mut connection = setup();
		let parent = PostId::new("p0");
		let child = PostId::new("p1");
		insert_post_row(&mut connection, &parent, &base_post("alice")).expect("parent inserts");
		insert_post_row(&mut connection, &child, &base_post("bob")).expect("child inserts");
		insert_reply_row(&mut connection, &parent, &child, 0).expect("reply inserts");

		let result = load_world(&mut connection);
		assert!(matches!(
			result,
			Err(LoadError::Invariant(WorldInvariantError::OnlyValidReplies {
				parent: rejected_parent,
				child: rejected_child,
			})) if rejected_parent == parent && rejected_child == child
		));
	}

	// Matches `load-rejects-orphan-reply-row`,
	// `load-rejects-orphan-reply-child-row`, and `load-rejects-orphan-like-row`.
	#[test]
	fn loader_rejects_orphan_rows() {
		let mut connection = setup();
		let parent = PostId::new("p0");
		let child = PostId::new("p1");
		insert_post_row(&mut connection, &parent, &base_post("alice")).expect("parent inserts");
		connection
			.batch_execute("PRAGMA foreign_keys = OFF;")
			.expect("pragma toggles");
		insert_reply_row(&mut connection, &parent, &child, 0).expect("orphan child reply inserts");
		assert!(matches!(
			load_world(&mut connection),
			Err(LoadError::OrphanReply { parent_id, child_id })
				if parent_id == "p0" && child_id == "p1"
		));

		let mut connection = setup();
		insert_post_row(&mut connection, &parent, &base_post("alice")).expect("parent inserts");
		insert_post_row(&mut connection, &child, &base_post("bob")).expect("child inserts");
		insert_reply_row(&mut connection, &parent, &child, 0).expect("reply inserts");
		let missing_parent = PostId::new("p2");
		insert_post_row(&mut connection, &missing_parent, &base_post("bob"))
			.expect("other post inserts");
		connection
			.batch_execute("PRAGMA foreign_keys = OFF;")
			.expect("pragma toggles");
		insert_like_row(&mut connection, &missing_parent, "ghost", 0).expect("like inserts");
		delete_post(&mut connection, missing_parent.as_str()).expect("delete allowed with fk off");
		assert!(matches!(
			load_world(&mut connection),
			Err(LoadError::OrphanLike { post_id, username })
				if post_id == "p2" && username == "ghost"
		));
	}

	// Matches `visibility-decode-exact` and `post-status-decode-exact`.
	#[test]
	fn loader_rejects_invalid_stored_post_labels() {
		let mut connection = setup();
		connection
			.batch_execute("PRAGMA ignore_check_constraints = ON;")
			.expect("pragma toggles");
		insert_raw_post_row(&mut connection, "p0", "alice", "t", "invalid", "live", None)
			.expect("check disabled");
		assert!(matches!(
			load_world(&mut connection),
			Err(LoadError::InvalidPostVisibility { post_id, value })
				if post_id == "p0" && value == "invalid"
		));

		let mut connection = setup();
		connection
			.batch_execute("PRAGMA ignore_check_constraints = ON;")
			.expect("pragma toggles");
		insert_raw_post_row(
			&mut connection,
			"p0",
			"alice",
			"t",
			"everyone",
			"invalid",
			None,
		)
		.expect("check disabled");
		assert!(matches!(
			load_world(&mut connection),
			Err(LoadError::InvalidPostStatus { post_id, value })
				if post_id == "p0" && value == "invalid"
		));
	}

	#[derive(Clone, Debug)]
	struct ArbVisibility(Visibility);

	impl Arbitrary for ArbVisibility {
		fn arbitrary(generator: &mut Gen) -> Self {
			if bool::arbitrary(generator) {
				Self(Visibility::Everyone)
			} else {
				Self(Visibility::FollowersOnly)
			}
		}
	}

	#[derive(Clone, Debug)]
	struct ArbAccount {
		username: String,
		account: Account,
	}

	impl Arbitrary for ArbAccount {
		fn arbitrary(generator: &mut Gen) -> Self {
			let account = Account {
				password: String::arbitrary(generator),
				default_visibility: ArbVisibility::arbitrary(generator).0,
			};
			Self {
				username: String::arbitrary(generator),
				account,
			}
		}
	}

	#[derive(Clone, Debug)]
	struct ArbSession {
		session_id: SessionId,
		status: SessionStatus,
	}

	impl Arbitrary for ArbSession {
		fn arbitrary(generator: &mut Gen) -> Self {
			let status = match u8::arbitrary(generator) % 3 {
				0 => SessionStatus::Unused,
				1 => SessionStatus::Revoked,
				_ => SessionStatus::Active(String::arbitrary(generator)),
			};
			Self {
				session_id: SessionId::new(String::arbitrary(generator)),
				status,
			}
		}
	}

	#[quickcheck]
	fn prop_visibility_roundtrip(raw: ArbVisibility) -> bool {
		Visibility::from_db_str(raw.0.as_db_str()) == Some(raw.0)
	}

	#[quickcheck]
	fn prop_visibility_decode_is_exact(text: String) -> bool {
		match Visibility::from_db_str(&text) {
			Some(visibility) => text == visibility.as_db_str(),
			None => text != "everyone" && text != "followers-only",
		}
	}

	#[quickcheck]
	fn prop_account_row_roundtrip(raw: ArbAccount) -> bool {
		let row = AccountRow::from_account(&raw.username, &raw.account);
		let decoded = row.clone().into_account();
		decoded == Some((raw.username, raw.account))
	}

	#[quickcheck]
	fn prop_session_row_roundtrip(raw: ArbSession) -> bool {
		let row = SessionRow::from_status(&raw.session_id, &raw.status);
		let decoded = row
			.map(SessionRow::into_status)
			.unwrap_or(SessionStatus::Unused);
		decoded == raw.status
	}

	#[quickcheck]
	fn prop_session_row_preserves_id(raw: ArbSession) -> bool {
		SessionRow::from_status(&raw.session_id, &raw.status)
			.is_none_or(|row| row.session_id == raw.session_id.as_str())
	}

	#[quickcheck]
	fn prop_session_stored_iff_used(raw: ArbSession) -> bool {
		let stored = SessionRow::from_status(&raw.session_id, &raw.status).is_some();
		stored == (raw.status != SessionStatus::Unused)
	}

	#[quickcheck]
	fn prop_account_database_roundtrip(raw: ArbAccount) -> bool {
		let mut connection = setup();
		insert_account_row(&mut connection, &raw.username, &raw.account)
			.expect("valid account row inserts");
		let expected = AccountRow::from_account(&raw.username, &raw.account);
		let stored = select_account_row(&mut connection, &raw.username);
		let decoded = stored.clone().and_then(AccountRow::into_account);
		stored == Some(expected) && decoded == Some((raw.username, raw.account))
	}

	#[quickcheck]
	fn prop_session_database_roundtrip(raw: ArbSession) -> bool {
		let mut connection = setup();
		if let SessionStatus::Active(username) = &raw.status {
			let account = Account {
				password: "pw".to_owned(),
				default_visibility: Visibility::Everyone,
			};
			insert_account_row(&mut connection, username, &account).expect("account inserts");
		}
		insert_session_row(&mut connection, &raw.session_id, &raw.status)
			.expect("session row inserts");
		let expected = SessionRow::from_status(&raw.session_id, &raw.status);
		let stored = select_session_row(&mut connection, raw.session_id.as_str());
		let decoded = stored
			.clone()
			.map(SessionRow::into_status)
			.unwrap_or(SessionStatus::Unused);
		stored == expected && decoded == raw.status
	}

	#[quickcheck]
	fn prop_check_constraint_accepts_exactly_labels(default_visibility: String) -> bool {
		let mut connection = setup();
		let inserted =
			insert_raw_account(&mut connection, "alice", "pw", &default_visibility).is_ok();
		inserted == Visibility::from_db_str(&default_visibility).is_some()
	}

	#[quickcheck]
	fn prop_active_session_requires_existing_account(raw: ArbSession, username: String) -> bool {
		let mut connection = setup();
		let status = SessionStatus::Active(username);
		let row = SessionRow::from_status(&raw.session_id, &status).expect("active encodes");
		insert_encoded_session(&mut connection, &row).is_err()
	}

	#[quickcheck]
	fn prop_revoked_session_without_account_allowed(raw: ArbSession) -> bool {
		let mut connection = setup();
		insert_session_row(&mut connection, &raw.session_id, &SessionStatus::Revoked)
			.expect("revoked session inserts");
		select_session_row(&mut connection, raw.session_id.as_str())
			.is_some_and(|row| row.username.is_none())
	}

	#[quickcheck]
	fn prop_delete_referenced_account_rejected(raw: ArbAccount) -> bool {
		let mut connection = setup();
		insert_account_row(&mut connection, &raw.username, &raw.account).expect("account inserts");
		let session_id = SessionId::new("active-sid");
		insert_session_row(
			&mut connection,
			&session_id,
			&SessionStatus::Active(raw.username.clone()),
		)
		.expect("active session inserts");
		delete_account(&mut connection, &raw.username).is_err()
	}

	#[quickcheck]
	fn prop_duplicate_account_rejected(raw: ArbAccount) -> bool {
		let mut connection = setup();
		insert_account_row(&mut connection, &raw.username, &raw.account).expect("account inserts");
		insert_raw_account(&mut connection, &raw.username, "other", "everyone").is_err()
	}

	#[quickcheck]
	fn prop_duplicate_session_rejected(raw: ArbSession) -> bool {
		let mut connection = setup();
		insert_session_row(&mut connection, &raw.session_id, &SessionStatus::Revoked)
			.expect("session inserts");
		insert_session_row(&mut connection, &raw.session_id, &SessionStatus::Revoked).is_err()
	}

	#[derive(Clone, Debug)]
	struct ArbPostStatus(PostStatus);

	impl Arbitrary for ArbPostStatus {
		fn arbitrary(generator: &mut Gen) -> Self {
			if bool::arbitrary(generator) {
				Self(PostStatus::Live)
			} else {
				Self(PostStatus::Deleted)
			}
		}
	}

	fn gen_visibility(generator: &mut Gen) -> Visibility {
		if bool::arbitrary(generator) {
			Visibility::Everyone
		} else {
			Visibility::FollowersOnly
		}
	}

	fn gen_post_fields(generator: &mut Gen) -> Post {
		Post {
			author: String::arbitrary(generator),
			text: String::arbitrary(generator),
			visibility: gen_visibility(generator),
			status: ArbPostStatus::arbitrary(generator).0,
			likes: Vec::new(),
			replies: Vec::new(),
			parent: if bool::arbitrary(generator) {
				Some(PostId::new(String::arbitrary(generator)))
			} else {
				None
			},
		}
	}

	#[derive(Clone, Debug)]
	struct ArbPostStorage {
		post_id: PostId,
		post: Post,
	}

	impl Arbitrary for ArbPostStorage {
		fn arbitrary(generator: &mut Gen) -> Self {
			Self {
				post_id: PostId::new(String::arbitrary(generator)),
				post: gen_post_fields(generator),
			}
		}
	}

	#[derive(Clone, Debug)]
	struct ArbReplyPair {
		parent_id: PostId,
		parent: Post,
		child_id: PostId,
		child: Post,
		position: u16,
	}

	impl Arbitrary for ArbReplyPair {
		fn arbitrary(generator: &mut Gen) -> Self {
			let parent_id = PostId::new(format!("parent-{}", String::arbitrary(generator)));
			let child_id = PostId::new(format!("child-{}", String::arbitrary(generator)));
			let parent = Post {
				parent: None,
				..gen_post_fields(generator)
			};
			let child = Post {
				parent: Some(parent_id.clone()),
				..gen_post_fields(generator)
			};
			Self {
				parent_id,
				parent,
				child_id,
				child,
				position: u16::arbitrary(generator),
			}
		}
	}

	#[derive(Clone, Debug)]
	struct ArbLikePair {
		post_id: PostId,
		post: Post,
		username: String,
		position: u16,
	}

	impl Arbitrary for ArbLikePair {
		fn arbitrary(generator: &mut Gen) -> Self {
			Self {
				post_id: PostId::new(String::arbitrary(generator)),
				post: gen_post_fields(generator),
				username: String::arbitrary(generator),
				position: u16::arbitrary(generator),
			}
		}
	}

	fn increasing_positions(generator: &mut Gen, count: usize) -> Vec<i32> {
		let mut position = u16::from(u8::arbitrary(generator)) % 100;
		let mut positions = Vec::with_capacity(count);
		for _ in 0..count {
			let increment = u16::from(u8::arbitrary(generator) % 10) + 1;
			position += increment;
			positions.push(i32::from(position));
		}
		positions
	}

	#[derive(Clone, Debug)]
	struct ArbReplyBatch {
		parent_id: PostId,
		parent: Post,
		entries: Vec<(PostId, Post, i32)>,
	}

	impl Arbitrary for ArbReplyBatch {
		fn arbitrary(generator: &mut Gen) -> Self {
			let count = usize::from(u8::arbitrary(generator) % 8);
			let parent_id = PostId::new("batch-parent");
			let parent = Post {
				parent: None,
				..gen_post_fields(generator)
			};
			let positions = increasing_positions(generator, count);
			let entries = positions
				.into_iter()
				.enumerate()
				.map(|(index, position)| {
					let child_id = PostId::new(format!("child-{index}"));
					let child = Post {
						parent: Some(parent_id.clone()),
						..gen_post_fields(generator)
					};
					(child_id, child, position)
				})
				.collect();
			Self {
				parent_id,
				parent,
				entries,
			}
		}
	}

	#[derive(Clone, Debug)]
	struct ArbLikeBatch {
		post_id: PostId,
		post: Post,
		entries: Vec<(String, i32)>,
	}

	impl Arbitrary for ArbLikeBatch {
		fn arbitrary(generator: &mut Gen) -> Self {
			let count = usize::from(u8::arbitrary(generator) % 8);
			let post_id = PostId::new("batch-post");
			let post = Post {
				parent: None,
				..gen_post_fields(generator)
			};
			let positions = increasing_positions(generator, count);
			let entries = positions
				.into_iter()
				.enumerate()
				.map(|(index, position)| (format!("user-{index}"), position))
				.collect();
			Self {
				post_id,
				post,
				entries,
			}
		}
	}

	#[quickcheck]
	fn prop_post_status_roundtrip(raw: ArbPostStatus) -> bool {
		PostStatus::from_db_str(raw.0.as_db_str()) == Some(raw.0)
	}

	#[quickcheck]
	fn prop_post_status_decode_is_exact(text: String) -> bool {
		match PostStatus::from_db_str(&text) {
			Some(status) => text == status.as_db_str(),
			None => text != "live" && text != "deleted",
		}
	}

	#[quickcheck]
	fn prop_post_row_roundtrip(raw: ArbPostStorage) -> bool {
		let row = PostRow::from_post(&raw.post_id, &raw.post);
		row.into_post() == Some((raw.post_id, raw.post))
	}

	#[quickcheck]
	fn prop_post_row_preserves_id(raw: ArbPostStorage) -> bool {
		let row = PostRow::from_post(&raw.post_id, &raw.post);
		row.post_id == raw.post_id.as_str()
	}

	#[quickcheck]
	fn prop_post_database_roundtrip(raw: ArbPostStorage) -> bool {
		let mut connection = setup();
		insert_post_row(&mut connection, &raw.post_id, &raw.post).expect("post row inserts");
		let expected = PostRow::from_post(&raw.post_id, &raw.post);
		let stored = select_post_row(&mut connection, raw.post_id.as_str());
		let decoded = stored.clone().and_then(PostRow::into_post);
		stored == Some(expected) && decoded == Some((raw.post_id, raw.post))
	}

	#[quickcheck]
	fn prop_duplicate_post_rejected(raw: ArbPostStorage) -> bool {
		let mut connection = setup();
		insert_post_row(&mut connection, &raw.post_id, &raw.post).expect("post row inserts");
		insert_post_row(&mut connection, &raw.post_id, &raw.post).is_err()
	}

	#[quickcheck]
	fn prop_post_visibility_check_accepts_exactly_labels(visibility: String) -> bool {
		let mut connection = setup();
		let inserted = insert_raw_post_row(
			&mut connection,
			"p0",
			"alice",
			"text",
			&visibility,
			"live",
			None,
		)
		.is_ok();
		inserted == Visibility::from_db_str(&visibility).is_some()
	}

	#[quickcheck]
	fn prop_post_status_check_accepts_exactly_labels(status: String) -> bool {
		let mut connection = setup();
		let inserted = insert_raw_post_row(
			&mut connection,
			"p0",
			"alice",
			"text",
			"everyone",
			&status,
			None,
		)
		.is_ok();
		inserted == PostStatus::from_db_str(&status).is_some()
	}

	#[quickcheck]
	fn prop_unknown_author_and_unlisted_parent_allowed(raw: ArbPostStorage) -> bool {
		let mut connection = setup();
		insert_post_row(&mut connection, &raw.post_id, &raw.post).is_ok()
			&& select_post_row(&mut connection, raw.post_id.as_str()).is_some()
	}

	#[quickcheck]
	fn prop_reply_row_roundtrip(raw: ArbReplyPair) -> bool {
		let position = i32::from(raw.position);
		let row = ReplyRow::new(&raw.parent_id, &raw.child_id, position);
		let entry = row.clone().into_entry();
		row.parent_id == raw.parent_id.as_str()
			&& row.child_id == raw.child_id.as_str()
			&& row.position == position
			&& entry == (raw.parent_id, raw.child_id, position)
	}

	#[quickcheck]
	fn prop_reply_database_roundtrip(raw: ArbReplyPair) -> bool {
		let mut connection = setup();
		insert_post_row(&mut connection, &raw.parent_id, &raw.parent).expect("parent inserts");
		insert_post_row(&mut connection, &raw.child_id, &raw.child).expect("child inserts");
		let position = i32::from(raw.position);
		insert_reply_row(&mut connection, &raw.parent_id, &raw.child_id, position)
			.expect("reply inserts");
		let expected = vec![ReplyRow::new(&raw.parent_id, &raw.child_id, position)];
		let stored = select_replies_for(&mut connection, raw.parent_id.as_str());
		stored == expected
			&& stored.first().cloned().map(ReplyRow::into_entry)
				== Some((raw.parent_id, raw.child_id, position))
	}

	#[quickcheck]
	fn prop_reply_order_preserved(raw: ArbReplyBatch) -> bool {
		let mut connection = setup();
		insert_post_row(&mut connection, &raw.parent_id, &raw.parent).expect("parent inserts");
		for (child_id, child, _) in &raw.entries {
			insert_post_row(&mut connection, child_id, child).expect("child inserts");
		}
		for (child_id, _, position) in raw.entries.iter().rev() {
			insert_reply_row(&mut connection, &raw.parent_id, child_id, *position)
				.expect("reply inserts");
		}
		let actual: Vec<(String, i32)> =
			select_replies_for(&mut connection, raw.parent_id.as_str())
				.into_iter()
				.map(|row| (row.child_id, row.position))
				.collect();
		let expected: Vec<(String, i32)> = raw
			.entries
			.iter()
			.map(|(child_id, _, position)| (child_id.as_str().to_owned(), *position))
			.collect();
		actual == expected
	}

	#[quickcheck]
	fn prop_duplicate_reply_rejected(raw: ArbReplyPair) -> bool {
		let mut connection = setup();
		insert_post_row(&mut connection, &raw.parent_id, &raw.parent).expect("parent inserts");
		insert_post_row(&mut connection, &raw.child_id, &raw.child).expect("child inserts");
		let position = i32::from(raw.position);
		insert_reply_row(&mut connection, &raw.parent_id, &raw.child_id, position)
			.expect("first reply inserts");
		insert_reply_row(&mut connection, &raw.parent_id, &raw.child_id, position).is_err()
	}

	#[quickcheck]
	fn prop_duplicate_reply_position_rejected(raw: ArbReplyPair, extra: String) -> bool {
		let mut connection = setup();
		let other_child = PostId::new(format!("other-{extra}"));
		insert_post_row(&mut connection, &raw.parent_id, &raw.parent).expect("parent inserts");
		insert_post_row(&mut connection, &raw.child_id, &raw.child).expect("child inserts");
		insert_post_row(&mut connection, &other_child, &base_post("carol"))
			.expect("other child inserts");
		let position = i32::from(raw.position);
		insert_reply_row(&mut connection, &raw.parent_id, &raw.child_id, position)
			.expect("first reply inserts");
		insert_reply_row(&mut connection, &raw.parent_id, &other_child, position).is_err()
	}

	#[quickcheck]
	fn prop_self_reply_rejected(raw: ArbReplyPair) -> bool {
		let mut connection = setup();
		insert_post_row(&mut connection, &raw.parent_id, &raw.parent).expect("post inserts");
		insert_reply_row(
			&mut connection,
			&raw.parent_id,
			&raw.parent_id,
			i32::from(raw.position),
		)
		.is_err()
	}

	#[quickcheck]
	fn prop_reply_missing_child_rejected(raw: ArbReplyPair) -> bool {
		let mut connection = setup();
		insert_post_row(&mut connection, &raw.parent_id, &raw.parent).expect("parent inserts");
		insert_reply_row(
			&mut connection,
			&raw.parent_id,
			&raw.child_id,
			i32::from(raw.position),
		)
		.is_err()
	}

	#[quickcheck]
	fn prop_reply_missing_parent_rejected(raw: ArbReplyPair) -> bool {
		let mut connection = setup();
		insert_post_row(&mut connection, &raw.child_id, &raw.child).expect("child inserts");
		insert_reply_row(
			&mut connection,
			&raw.parent_id,
			&raw.child_id,
			i32::from(raw.position),
		)
		.is_err()
	}

	#[quickcheck]
	fn prop_delete_post_referenced_by_reply_rejected(raw: ArbReplyPair) -> bool {
		let mut connection = setup();
		insert_post_row(&mut connection, &raw.parent_id, &raw.parent).expect("parent inserts");
		insert_post_row(&mut connection, &raw.child_id, &raw.child).expect("child inserts");
		insert_reply_row(
			&mut connection,
			&raw.parent_id,
			&raw.child_id,
			i32::from(raw.position),
		)
		.expect("reply inserts");
		delete_post(&mut connection, raw.parent_id.as_str()).is_err()
			&& delete_post(&mut connection, raw.child_id.as_str()).is_err()
	}

	#[quickcheck]
	fn prop_like_row_roundtrip(raw: ArbLikePair) -> bool {
		let position = i32::from(raw.position);
		let row = LikeRow::new(&raw.post_id, raw.username.clone(), position);
		let entry = row.clone().into_entry();
		row.post_id == raw.post_id.as_str()
			&& row.username == raw.username
			&& row.position == position
			&& entry == (raw.post_id, raw.username, position)
	}

	#[quickcheck]
	fn prop_like_database_roundtrip(raw: ArbLikePair) -> bool {
		let mut connection = setup();
		insert_post_row(&mut connection, &raw.post_id, &raw.post).expect("post inserts");
		let position = i32::from(raw.position);
		insert_like_row(&mut connection, &raw.post_id, &raw.username, position)
			.expect("like inserts");
		let expected = vec![LikeRow::new(&raw.post_id, raw.username.clone(), position)];
		let stored = select_likes_for(&mut connection, raw.post_id.as_str());
		stored == expected
			&& stored.first().cloned().map(LikeRow::into_entry)
				== Some((raw.post_id, raw.username, position))
	}

	#[quickcheck]
	fn prop_like_order_preserved(raw: ArbLikeBatch) -> bool {
		let mut connection = setup();
		insert_post_row(&mut connection, &raw.post_id, &raw.post).expect("post inserts");
		for (username, position) in raw.entries.iter().rev() {
			insert_like_row(&mut connection, &raw.post_id, username, *position)
				.expect("like inserts");
		}
		let actual: Vec<(String, i32)> = select_likes_for(&mut connection, raw.post_id.as_str())
			.into_iter()
			.map(|row| (row.username, row.position))
			.collect();
		let expected: Vec<(String, i32)> = raw
			.entries
			.iter()
			.map(|(username, position)| (username.clone(), *position))
			.collect();
		actual == expected
	}

	#[quickcheck]
	fn prop_duplicate_like_rejected(raw: ArbLikePair) -> bool {
		let mut connection = setup();
		insert_post_row(&mut connection, &raw.post_id, &raw.post).expect("post inserts");
		let position = i32::from(raw.position);
		insert_like_row(&mut connection, &raw.post_id, &raw.username, position)
			.expect("first like inserts");
		insert_like_row(&mut connection, &raw.post_id, &raw.username, position).is_err()
	}

	#[quickcheck]
	fn prop_duplicate_like_position_rejected(raw: ArbLikePair, extra: String) -> bool {
		let mut connection = setup();
		insert_post_row(&mut connection, &raw.post_id, &raw.post).expect("post inserts");
		let first = format!("first-{}", raw.username);
		let second = format!("second-{extra}");
		let position = i32::from(raw.position);
		insert_like_row(&mut connection, &raw.post_id, &first, position)
			.expect("first like inserts");
		insert_like_row(&mut connection, &raw.post_id, &second, position).is_err()
	}

	#[quickcheck]
	fn prop_like_missing_post_rejected(raw: ArbLikePair) -> bool {
		let mut connection = setup();
		insert_like_row(
			&mut connection,
			&raw.post_id,
			&raw.username,
			i32::from(raw.position),
		)
		.is_err()
	}

	#[quickcheck]
	fn prop_unknown_liker_allowed(raw: ArbLikePair) -> bool {
		let mut connection = setup();
		insert_post_row(&mut connection, &raw.post_id, &raw.post).expect("post inserts");
		let position = i32::from(raw.position);
		insert_like_row(&mut connection, &raw.post_id, &raw.username, position)
			.expect("unknown liker allowed");
		select_likes_for(&mut connection, raw.post_id.as_str())
			== vec![LikeRow::new(&raw.post_id, raw.username, position)]
	}

	#[quickcheck]
	fn prop_delete_post_referenced_by_like_rejected(raw: ArbLikePair) -> bool {
		let mut connection = setup();
		insert_post_row(&mut connection, &raw.post_id, &raw.post).expect("post inserts");
		insert_like_row(
			&mut connection,
			&raw.post_id,
			&raw.username,
			i32::from(raw.position),
		)
		.expect("like inserts");
		delete_post(&mut connection, raw.post_id.as_str()).is_err()
	}

	// Matches `follow-row-roundtrip`.
	#[test]
	fn follow_row_round_trips_fields() {
		let row = FollowRow::new("alice", "bob");
		assert_eq!(row.follower, "alice");
		assert_eq!(row.followee, "bob");
		assert_eq!(row.into_pair(), ("alice".to_owned(), "bob".to_owned()));
	}

	// Matches `follow-database-roundtrip`.
	#[test]
	fn follow_database_round_trips_pair() {
		let mut connection = setup();
		insert_follow_row(&mut connection, "alice", "bob").expect("follow inserts");
		let row = select_follow_row(&mut connection, "alice", "bob").expect("follow exists");
		assert_eq!(row, FollowRow::new("alice", "bob"));
		assert_eq!(row.into_pair(), ("alice".to_owned(), "bob".to_owned()));
		assert!(select_follow_row(&mut connection, "bob", "alice").is_none());
	}

	// Matches `insert-follow-twice-rejected`.
	#[test]
	fn duplicate_follows_are_rejected() {
		let mut connection = setup();
		insert_follow_row(&mut connection, "alice", "bob").expect("first follow inserts");
		assert!(insert_follow_row(&mut connection, "alice", "bob").is_err());
	}

	// Matches `insert-reversed-follow-allowed` and `insert-self-follow-allowed`.
	#[test]
	fn reversed_and_self_follows_are_allowed() {
		let mut connection = setup();
		insert_follow_row(&mut connection, "alice", "bob").expect("follow inserts");
		insert_follow_row(&mut connection, "bob", "alice").expect("reversed follow inserts");
		insert_follow_row(&mut connection, "alice", "alice").expect("self follow inserts");
		let rows = select_follows(&mut connection);
		assert!(rows.contains(&FollowRow::new("alice", "bob")));
		assert!(rows.contains(&FollowRow::new("bob", "alice")));
		assert!(rows.contains(&FollowRow::new("alice", "alice")));
	}

	// Matches `insert-follow-unknown-user-allowed` and the spec's
	// `follows_may_reference_unknown_users`.
	#[test]
	fn follows_allow_unknown_accounts() {
		let mut connection = setup();
		insert_follow_row(&mut connection, "ghost", "phantom")
			.expect("follow with unknown users inserts");
		assert_eq!(
			select_follow_row(&mut connection, "ghost", "phantom"),
			Some(FollowRow::new("ghost", "phantom"))
		);
	}

	// Matches `load-follows-empty`.
	#[test]
	fn empty_follows_load_as_empty_set() {
		let mut connection = setup();
		let loaded = load_follows(&mut connection).expect("empty follows load");
		assert!(loaded.is_empty());
	}

	// Matches `load-follows-reconstructs-many`.
	#[test]
	fn loader_reconstructs_follows_set() {
		let mut connection = setup();
		insert_follow_row(&mut connection, "alice", "bob").expect("follow inserts");
		insert_follow_row(&mut connection, "ghost", "nobody").expect("unknown follow inserts");
		insert_follow_row(&mut connection, "alice", "alice").expect("self follow inserts");

		let loaded = load_follows(&mut connection).expect("follows load");
		assert_eq!(
			loaded,
			BTreeSet::from([
				("alice".to_owned(), "bob".to_owned()),
				("ghost".to_owned(), "nobody".to_owned()),
				("alice".to_owned(), "alice".to_owned()),
			])
		);

		let world = load_world(&mut connection).expect("valid database loads");
		assert_eq!(world.validate(), Ok(()));
		assert!(world.follows("alice", "bob"));
		assert!(world.follows("ghost", "nobody"));
		assert!(world.follows("alice", "alice"));
		assert!(!world.follows("bob", "alice"));
	}

	// Matches `follows-orthogonal-to-other-tables`.
	#[test]
	fn follows_are_orthogonal_to_other_tables() {
		let mut connection = setup();
		let account = Account {
			password: "secret".to_owned(),
			default_visibility: Visibility::FollowersOnly,
		};
		insert_account_row(&mut connection, "alice", &account).expect("account inserts");
		let session_id = SessionId::new("s1");
		insert_session_row(
			&mut connection,
			&session_id,
			&SessionStatus::Active("alice".to_owned()),
		)
		.expect("session inserts");
		let parent_id = PostId::new("p0");
		let child_id = PostId::new("p1");
		let mut parent = base_post("alice");
		parent.likes = vec!["bob".to_owned()];
		parent.replies = vec![child_id.clone()];
		let mut child = base_post("bob");
		child.parent = Some(parent_id.clone());
		insert_post_row(&mut connection, &parent_id, &parent).expect("parent post inserts");
		insert_post_row(&mut connection, &child_id, &child).expect("child post inserts");
		insert_reply_row(&mut connection, &parent_id, &child_id, 0).expect("reply inserts");
		insert_like_row(&mut connection, &parent_id, "bob", 0).expect("like inserts");
		insert_follow_row(&mut connection, "carol", "dave").expect("existing follow inserts");

		let account_before = select_account_row(&mut connection, "alice");
		let session_before = select_session_row(&mut connection, session_id.as_str());
		let parent_before = select_post_row(&mut connection, parent_id.as_str());
		let child_before = select_post_row(&mut connection, child_id.as_str());
		let replies_before = select_replies_for(&mut connection, parent_id.as_str());
		let likes_before = select_likes_for(&mut connection, parent_id.as_str());
		let follows_before = select_follows(&mut connection);

		insert_follow_row(&mut connection, "alice", "bob").expect("follow inserts");

		let account_after = select_account_row(&mut connection, "alice");
		let session_after = select_session_row(&mut connection, session_id.as_str());
		let parent_after = select_post_row(&mut connection, parent_id.as_str());
		let child_after = select_post_row(&mut connection, child_id.as_str());
		let replies_after = select_replies_for(&mut connection, parent_id.as_str());
		let likes_after = select_likes_for(&mut connection, parent_id.as_str());
		let follows_after = select_follows(&mut connection);

		assert_eq!(account_after, account_before);
		assert_eq!(session_after, session_before);
		assert_eq!(parent_after, parent_before);
		assert_eq!(child_after, child_before);
		assert_eq!(replies_after, replies_before);
		assert_eq!(likes_after, likes_before);
		assert!(follows_after.contains(&FollowRow::new("alice", "bob")));
		for row in follows_before {
			assert!(follows_after.contains(&row));
		}
	}

	#[derive(Clone, Debug)]
	struct ArbFollowPair {
		follower: String,
		followee: String,
	}

	impl Arbitrary for ArbFollowPair {
		fn arbitrary(generator: &mut Gen) -> Self {
			Self {
				follower: String::arbitrary(generator),
				followee: String::arbitrary(generator),
			}
		}
	}

	#[derive(Clone, Debug)]
	struct ArbFollowBatch {
		entries: Vec<(String, String)>,
	}

	impl Arbitrary for ArbFollowBatch {
		fn arbitrary(generator: &mut Gen) -> Self {
			let count = usize::from(u8::arbitrary(generator) % 8);
			let mut seen = BTreeSet::new();
			let mut entries = Vec::new();
			for _ in 0..count {
				let pair = (String::arbitrary(generator), String::arbitrary(generator));
				if seen.insert(pair.clone()) {
					entries.push(pair);
				}
			}
			Self { entries }
		}
	}

	// Matches `follow-row-roundtrip`.
	#[quickcheck]
	fn prop_follow_row_roundtrip(raw: ArbFollowPair) -> bool {
		let row = FollowRow::new(&raw.follower, &raw.followee);
		row.follower == raw.follower
			&& row.followee == raw.followee
			&& row.into_pair() == (raw.follower, raw.followee)
	}

	// Matches `follow-database-roundtrip`.
	#[quickcheck]
	fn prop_follow_database_roundtrip(raw: ArbFollowPair) -> bool {
		let mut connection = setup();
		insert_follow_row(&mut connection, &raw.follower, &raw.followee).expect("follow inserts");
		let expected = FollowRow::new(&raw.follower, &raw.followee);
		let stored = select_follow_row(&mut connection, &raw.follower, &raw.followee);
		let decoded = stored.clone().map(FollowRow::into_pair);
		stored == Some(expected) && decoded == Some((raw.follower, raw.followee))
	}

	// Matches `insert-follow-twice-rejected`.
	#[quickcheck]
	fn prop_duplicate_follow_rejected(raw: ArbFollowPair) -> bool {
		let mut connection = setup();
		insert_follow_row(&mut connection, &raw.follower, &raw.followee)
			.expect("first follow inserts");
		insert_follow_row(&mut connection, &raw.follower, &raw.followee).is_err()
	}

	// Matches `insert-reversed-follow-allowed`.
	#[quickcheck]
	fn prop_reversed_follow_allowed(raw: ArbFollowPair) -> bool {
		if raw.follower == raw.followee {
			return true;
		}
		let mut connection = setup();
		insert_follow_row(&mut connection, &raw.follower, &raw.followee).expect("follow inserts");
		insert_follow_row(&mut connection, &raw.followee, &raw.follower)
			.expect("reversed follow inserts");
		select_follow_row(&mut connection, &raw.follower, &raw.followee).is_some()
			&& select_follow_row(&mut connection, &raw.followee, &raw.follower).is_some()
	}

	// Matches `insert-self-follow-allowed`.
	#[quickcheck]
	fn prop_self_follow_allowed(username: String) -> bool {
		let mut connection = setup();
		insert_follow_row(&mut connection, &username, &username).expect("self follow inserts");
		select_follow_row(&mut connection, &username, &username).is_some()
	}

	// Matches `insert-follow-unknown-user-allowed`.
	#[quickcheck]
	fn prop_unknown_follow_allowed(raw: ArbFollowPair) -> bool {
		let mut connection = setup();
		insert_follow_row(&mut connection, &raw.follower, &raw.followee)
			.expect("unknown follow inserts");
		select_follow_row(&mut connection, &raw.follower, &raw.followee).is_some()
	}

	// Matches `load-follows-empty`.
	#[quickcheck]
	fn prop_empty_follows_load_empty(_seed: ArbFollowPair) -> bool {
		let mut connection = setup();
		load_follows(&mut connection)
			.expect("follows load")
			.is_empty()
	}

	// Matches `load-follows-reconstructs-many`.
	#[quickcheck]
	fn prop_load_follows_reconstructs_set(raw: ArbFollowBatch) -> bool {
		let mut connection = setup();
		for (follower, followee) in raw.entries.iter().rev() {
			insert_follow_row(&mut connection, follower, followee).expect("follow inserts");
		}
		let loaded = load_follows(&mut connection).expect("follows load");
		let expected: BTreeSet<(String, String)> = raw.entries.iter().cloned().collect();
		if loaded != expected {
			return false;
		}
		let world = load_world(&mut connection).expect("valid database loads");
		raw.entries
			.iter()
			.all(|(follower, followee)| world.follows(follower, followee))
	}

	// Matches `follows-orthogonal-to-other-tables`.
	#[quickcheck]
	fn prop_follows_orthogonal_to_other_tables(raw: ArbFollowPair) -> bool {
		let mut connection = setup();
		let account = Account {
			password: "pw".to_owned(),
			default_visibility: Visibility::Everyone,
		};
		insert_account_row(&mut connection, "owner", &account).expect("account inserts");
		let session_id = SessionId::new("session-1");
		insert_session_row(
			&mut connection,
			&session_id,
			&SessionStatus::Active("owner".to_owned()),
		)
		.expect("session inserts");
		let parent_id = PostId::new("post-0");
		let child_id = PostId::new("post-1");
		let mut parent = base_post("owner");
		parent.likes = vec!["liker".to_owned()];
		parent.replies = vec![child_id.clone()];
		let mut child = base_post("friend");
		child.parent = Some(parent_id.clone());
		insert_post_row(&mut connection, &parent_id, &parent).expect("parent post inserts");
		insert_post_row(&mut connection, &child_id, &child).expect("child post inserts");
		insert_reply_row(&mut connection, &parent_id, &child_id, 0).expect("reply inserts");
		insert_like_row(&mut connection, &parent_id, "liker", 0).expect("like inserts");
		let existing = (
			format!("existing-follower-{}", raw.follower),
			format!("existing-followee-{}", raw.followee),
		);
		insert_follow_row(&mut connection, &existing.0, &existing.1)
			.expect("existing follow inserts");

		let account_before = select_account_row(&mut connection, "owner");
		let session_before = select_session_row(&mut connection, session_id.as_str());
		let parent_before = select_post_row(&mut connection, parent_id.as_str());
		let child_before = select_post_row(&mut connection, child_id.as_str());
		let replies_before = select_replies_for(&mut connection, parent_id.as_str());
		let likes_before = select_likes_for(&mut connection, parent_id.as_str());

		insert_follow_row(&mut connection, &raw.follower, &raw.followee).expect("follow inserts");

		let account_after = select_account_row(&mut connection, "owner");
		let session_after = select_session_row(&mut connection, session_id.as_str());
		let parent_after = select_post_row(&mut connection, parent_id.as_str());
		let child_after = select_post_row(&mut connection, child_id.as_str());
		let replies_after = select_replies_for(&mut connection, parent_id.as_str());
		let likes_after = select_likes_for(&mut connection, parent_id.as_str());
		let new_follow_loaded =
			select_follow_row(&mut connection, &raw.follower, &raw.followee).is_some();
		let existing_follow_loaded =
			select_follow_row(&mut connection, &existing.0, &existing.1).is_some();
		let world = load_world(&mut connection).expect("valid database loads");

		account_after == account_before
			&& session_after == session_before
			&& parent_after == parent_before
			&& child_after == child_before
			&& replies_after == replies_before
			&& likes_after == likes_before
			&& new_follow_loaded
			&& existing_follow_loaded
			&& world.follows(&raw.follower, &raw.followee)
			&& world.follows(&existing.0, &existing.1)
	}
}
