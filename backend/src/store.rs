//! The state of the specification's `World`, kept in SQLite, and the
//! transitions on it.  `ImplProofs.agda` models this file and proves that `run`
//! only takes steps that the specification allows.

use diesel::{
	dsl::{count_star, exists, insert_into, select},
	expression::BoxableExpression,
	prelude::*,
	sql_types::Bool,
	sqlite::Sqlite,
};

use crate::spec::{Command, Outcome, PostId, SessionId};

diesel::table! {
	accounts (username) {
		username -> Text,
		password -> Text,
		default_followers_only -> Bool,
	}
}
diesel::table! {
	sessions (token) {
		token -> Text,
		username -> Text,
		revoked -> Bool,
	}
}
diesel::table! {
	posts (id) {
		id -> BigInt,
		author -> Text,
		text -> Text,
		followers_only -> Bool,
		deleted -> Bool,
		parent -> Nullable<BigInt>,
	}
}
diesel::table! {
	likes (post, username) {
		post -> BigInt,
		username -> Text,
	}
}
diesel::table! {
	follows (follower, followee) {
		follower -> Text,
		followee -> Text,
	}
}
diesel::table! {
	clock (id) {
		id -> BigInt,
		last_timeout -> BigInt,
	}
}
diesel::joinable!(sessions -> accounts (username));
diesel::allow_tables_to_appear_in_same_query!(accounts, sessions, posts, likes, follows);

type Condition = Box<dyn BoxableExpression<posts::table, Sqlite, SqlType = Bool>>;

/// Opens the database, creating whatever is missing from it.
pub fn open(path: &str) -> Result<SqliteConnection, Box<dyn std::error::Error>> {
	let mut conn = SqliteConnection::establish(path)?;
	diesel::connection::SimpleConnection::batch_execute(&mut conn, include_str!("schema.sql"))?;
	Ok(conn)
}

/// Executes one command atomically.  The write lock is taken up front, so other
/// processes may use the same database.
pub fn run(conn: &mut SqliteConnection, command: &Command) -> QueryResult<Outcome> {
	conn.immediate_transaction(|conn| step(conn, command))
}

fn step(conn: &mut SqliteConnection, command: &Command) -> QueryResult<Outcome> {
	match command {
		Command::Publish(sid, text, parent) => {
			as_user(conn, *sid, |conn, user| publish(conn, user, text, *parent))
		}
		Command::Delete(sid, pid) => as_user(conn, *sid, |conn, user| delete(conn, user, *pid)),
		Command::ReadPost(None, pid) => {
			Ok(read_post(conn, None, *pid)?.unwrap_or(Outcome::Expired))
		}
		Command::ReadPost(Some(sid), pid) => as_user(conn, *sid, |conn, user| {
			Ok(read_post(conn, Some(&user.name), *pid)?.unwrap_or(Outcome::Denied))
		}),
		Command::ReadPersonalTimeline(sid, len) => as_user(conn, *sid, |conn, user| {
			let condition = visible_to(Some(&user.name)).and(by_followed(&user.name));
			timeline(conn, Box::new(condition), *len)
		}),
		Command::ReadGlobalTimeline(None, len) => timeline(conn, visible_to(None), *len),
		Command::ReadGlobalTimeline(Some(sid), len) => as_user(conn, *sid, |conn, user| {
			timeline(conn, visible_to(Some(&user.name)), *len)
		}),
		Command::Authenticate(name, password) => authenticate(conn, name, password),
		Command::RevokeToken(sid) => as_user(conn, *sid, |conn, _| {
			diesel::update(sessions::table.find(sid.0.to_string()))
				.set(sessions::revoked.eq(true))
				.execute(conn)?;
			Ok(Outcome::Success)
		}),
		Command::Register(name, password) => register(conn, name, password),
		Command::Follow(sid, followee) => as_user(conn, *sid, |conn, user| {
			insert_into(follows::table)
				.values((
					follows::follower.eq(&user.name),
					follows::followee.eq(followee),
				))
				.on_conflict_do_nothing()
				.execute(conn)?;
			Ok(Outcome::Success)
		}),
		Command::Unfollow(sid, followee) => as_user(conn, *sid, |conn, user| {
			diesel::delete(follows::table.find((&user.name, followee))).execute(conn)?;
			Ok(Outcome::Success)
		}),
		Command::Like(sid, pid) => on_visible_post(conn, *sid, *pid, |conn, user, id| {
			insert_into(likes::table)
				.values((likes::post.eq(id), likes::username.eq(&user.name)))
				.on_conflict_do_nothing()
				.execute(conn)
		}),
		Command::Unlike(sid, pid) => on_visible_post(conn, *sid, *pid, |conn, user, id| {
			diesel::delete(likes::table.find((id, &user.name))).execute(conn)
		}),
		Command::TimePasses => {
			diesel::update(sessions::table)
				.set(sessions::revoked.eq(true))
				.execute(conn)?;
			Ok(Outcome::Success)
		}
	}
}

/// Times out all sessions if that last happened at least `period` seconds ago.
/// The first call on a new database only starts the clock.
pub fn time_out_if_due(conn: &mut SqliteConnection, now: i64, period: i64) -> QueryResult<()> {
	conn.immediate_transaction(|conn| {
		insert_into(clock::table)
			.values((clock::id.eq(0), clock::last_timeout.eq(now)))
			.on_conflict_do_nothing()
			.execute(conn)?;
		let due = diesel::update(clock::table)
			.filter(clock::last_timeout.le(now.saturating_sub(period)))
			.set(clock::last_timeout.eq(now))
			.execute(conn)?;
		if due > 0 {
			step(conn, &Command::TimePasses)?;
		}
		Ok(())
	})
}

/// The owner of a session.
#[derive(Queryable)]
struct User {
	name: String,
	default_followers_only: bool,
}

fn session_user(conn: &mut SqliteConnection, sid: SessionId) -> QueryResult<Option<User>> {
	sessions::table
		.inner_join(accounts::table)
		.filter(sessions::token.eq(sid.0.to_string()))
		.filter(sessions::revoked.eq(false))
		.select((accounts::username, accounts::default_followers_only))
		.first(conn)
		.optional()
}

fn as_user(
	conn: &mut SqliteConnection,
	sid: SessionId,
	action: impl FnOnce(&mut SqliteConnection, &User) -> QueryResult<Outcome>,
) -> QueryResult<Outcome> {
	match session_user(conn, sid)? {
		Some(user) => action(conn, &user),
		None => Ok(Outcome::Expired),
	}
}

fn on_visible_post(
	conn: &mut SqliteConnection,
	sid: SessionId,
	pid: PostId,
	action: impl FnOnce(&mut SqliteConnection, &User, i64) -> QueryResult<usize>,
) -> QueryResult<Outcome> {
	as_user(conn, sid, |conn, user| {
		match visible_post(conn, Some(&user.name), pid)? {
			Some(post) => {
				action(conn, user, post.id)?;
				Ok(Outcome::Success)
			}
			None => Ok(Outcome::Denied),
		}
	})
}

fn by_followed(user: &str) -> Condition {
	Box::new(
		posts::author.eq_any(
			follows::table
				.filter(follows::follower.eq(user.to_owned()))
				.select(follows::followee),
		),
	)
}

/// What a viewer may read; `None` is an anonymous one.  Note that, as in the
/// specification, authors only see their own followers-only posts if they follow
/// themselves.
fn visible_to(viewer: Option<&str>) -> Condition {
	let live = posts::deleted.eq(false);
	let public = posts::followers_only.eq(false);
	match viewer {
		None => Box::new(live.and(public)),
		Some(user) => Box::new(live.and(public.or(by_followed(user)))),
	}
}

#[derive(Queryable)]
struct PostRow {
	id: i64,
	author: String,
	text: String,
	followers_only: bool,
}

fn visible_post(
	conn: &mut SqliteConnection,
	viewer: Option<&str>,
	pid: PostId,
) -> QueryResult<Option<PostRow>> {
	let Ok(id) = i64::try_from(pid.0) else {
		return Ok(None);
	};
	posts::table
		.filter(posts::id.eq(id))
		.filter(visible_to(viewer))
		.select((posts::id, posts::author, posts::text, posts::followers_only))
		.first(conn)
		.optional()
}

fn publish(
	conn: &mut SqliteConnection,
	user: &User,
	text: &str,
	parent: Option<PostId>,
) -> QueryResult<Outcome> {
	let parent = match parent {
		None => None,
		Some(pid) => match visible_post(conn, Some(&user.name), pid)? {
			None => return Ok(Outcome::Denied),
			parent => parent,
		},
	};
	// Replies to a followers-only post are never more public than it.
	let followers_only =
		user.default_followers_only || parent.as_ref().is_some_and(|p| p.followers_only);
	let id = insert_into(posts::table)
		.values((
			posts::author.eq(&user.name),
			posts::text.eq(text),
			posts::followers_only.eq(followers_only),
			posts::parent.eq(parent.map(|p| p.id)),
		))
		.returning(posts::id)
		.get_result(conn)?;
	Ok(Outcome::CreatedPost(post_id(id)))
}

fn delete(conn: &mut SqliteConnection, user: &User, pid: PostId) -> QueryResult<Outcome> {
	let Ok(id) = i64::try_from(pid.0) else {
		return Ok(Outcome::Denied);
	};
	let deleted = diesel::update(posts::table.find(id))
		.filter(posts::author.eq(&user.name))
		.set(posts::deleted.eq(true))
		.execute(conn)?;
	Ok(if deleted > 0 {
		Outcome::Success
	} else {
		Outcome::Denied
	})
}

fn read_post(
	conn: &mut SqliteConnection,
	viewer: Option<&str>,
	pid: PostId,
) -> QueryResult<Option<Outcome>> {
	let Some(post) = visible_post(conn, viewer, pid)? else {
		return Ok(None);
	};
	let likes: i64 = likes::table
		.filter(likes::post.eq(post.id))
		.select(count_star())
		.get_result(conn)?;
	let replies = posts::table
		.filter(posts::parent.eq(post.id))
		.order(posts::id.desc())
		.select(posts::id)
		.load(conn)?;
	Ok(Some(Outcome::ReturnedPost {
		author: post.author,
		text: post.text,
		likes: likes.cast_unsigned(),
		replies: replies.into_iter().map(post_id).collect(),
	}))
}

fn timeline(conn: &mut SqliteConnection, condition: Condition, len: u64) -> QueryResult<Outcome> {
	let ids = posts::table
		.filter(condition)
		.order(posts::id.desc())
		.limit(i64::try_from(len).unwrap_or(i64::MAX))
		.select(posts::id)
		.load(conn)?;
	Ok(Outcome::ReturnedTimeline(
		ids.into_iter().map(post_id).collect(),
	))
}

fn authenticate(conn: &mut SqliteConnection, name: &str, password: &str) -> QueryResult<Outcome> {
	let correct: bool = select(exists(
		accounts::table
			.find(name)
			.filter(accounts::password.eq(password)),
	))
	.get_result(conn)?;
	if !correct {
		return Ok(Outcome::LoginFailed);
	}
	let sid = fresh_token(conn)?;
	insert_into(sessions::table)
		.values((
			sessions::token.eq(sid.0.to_string()),
			sessions::username.eq(name),
		))
		.execute(conn)?;
	Ok(Outcome::IssuedSession(sid))
}

/// An unguessable token that has never been used.  The largest one is what
/// oversized tokens in requests are read as, so it is never issued.
fn fresh_token(conn: &mut SqliteConnection) -> QueryResult<SessionId> {
	loop {
		let token = rand::random_range(0..u128::MAX);
		let used: bool =
			select(exists(sessions::table.find(token.to_string()))).get_result(conn)?;
		if !used {
			return Ok(SessionId(token));
		}
	}
}

fn register(conn: &mut SqliteConnection, name: &str, password: &str) -> QueryResult<Outcome> {
	let created = insert_into(accounts::table)
		.values((accounts::username.eq(name), accounts::password.eq(password)))
		.on_conflict_do_nothing()
		.execute(conn)?;
	Ok(if created > 0 {
		Outcome::Success
	} else {
		Outcome::SignupFailed
	})
}

/// `SQLite` hands out positive row ids.
fn post_id(id: i64) -> PostId {
	PostId(id.cast_unsigned())
}

#[cfg(test)]
mod tests;
