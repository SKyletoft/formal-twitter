//! QuickCheck properties for the pure internal model helpers.
//!
//! Every property names the matching theorem in `backend/ImplProofs.agda`;
//! the Agda theorem proves the specification-level statement and the
//! QuickCheck property exercises the Rust implementation of the same helper.

use std::collections::BTreeSet;

use formal_twitter::model::{
	Account, Command, CommandResult, Post, PostStatus, SessionStatus, Visibility, World,
	add_follower, extract_sid, follows_post_author, like_list, new_post, new_reply,
	remove_follower, return_post, unlike_list,
};
use formal_twitter::wire::show_tweets;
use quickcheck_macros::quickcheck;

fn visibility(flag: bool) -> Visibility {
	if flag {
		Visibility::Everyone
	} else {
		Visibility::FollowersOnly
	}
}

fn status(flag: bool) -> PostStatus {
	if flag {
		PostStatus::Live
	} else {
		PostStatus::Deleted
	}
}

fn account(flag: bool) -> Account {
	Account {
		password: "password".to_owned(),
		default_visibility: visibility(flag),
	}
}

fn post_with(
	author: String,
	text: String,
	vis: Visibility,
	st: PostStatus,
	likes: Vec<String>,
	replies: Vec<u64>,
	parent: Option<u64>,
) -> Post {
	Post {
		author,
		text,
		visibility: vis,
		status: st,
		likes,
		replies,
		parent,
	}
}

fn arbitrary_post(flag: bool, author: String, text: String) -> Post {
	post_with(
		author,
		text,
		visibility(flag),
		PostStatus::Live,
		Vec::new(),
		Vec::new(),
		None,
	)
}

fn contains(list: &[String], value: &str) -> bool {
	list.iter().any(|item| item == value)
}

fn edge_set(edges: Vec<(String, String)>) -> BTreeSet<(String, String)> {
	edges.into_iter().collect()
}

fn spec_can_read_post(world: &World, sid: u64, pid: u64) -> bool {
	let Some(SessionStatus::Active(user)) = world.sessions.get(&sid) else {
		return false;
	};
	if !world.accounts.contains_key(user) {
		return false;
	}
	let Some(post) = world.posts.get(&pid) else {
		return false;
	};
	if post.status != PostStatus::Live {
		return false;
	}
	match post.visibility {
		Visibility::Everyone => true,
		Visibility::FollowersOnly => world.follows.contains(&(user.clone(), post.author.clone())),
	}
}

fn spec_is_post_public(world: &World, pid: u64) -> bool {
	world.posts.get(&pid).is_some_and(|post| {
		post.visibility == Visibility::Everyone && post.status == PostStatus::Live
	})
}

fn spec_follows_post_author(world: &World, user: &str, pid: u64) -> bool {
	world.posts.get(&pid).is_some_and(|post| {
		world
			.follows
			.contains(&(user.to_owned(), post.author.clone()))
	})
}

#[quickcheck]
fn prop_add_follower_self(
	edges: Vec<(String, String)>,
	follower: String,
	followee: String,
) -> bool {
	// Mirrors ImplProofs.add-follower-self.
	let mut set = edge_set(edges);
	add_follower(&mut set, &follower, &followee);
	set.contains(&(follower, followee))
}

#[quickcheck]
fn prop_add_follower_preserves_x(
	edges: Vec<(String, String)>,
	follower: String,
	followee: String,
	x: String,
	y: String,
) -> bool {
	// Mirrors ImplProofs.add-follower-preserves-x.
	let mut set = edge_set(edges);
	let before = set.contains(&(x.clone(), y.clone()));
	add_follower(&mut set, &follower, &followee);
	if x != follower {
		set.contains(&(x, y)) == before
	} else {
		let expected = before || y == followee;
		set.contains(&(x, y)) == expected
	}
}

#[quickcheck]
fn prop_add_follower_preserves_y(
	edges: Vec<(String, String)>,
	follower: String,
	followee: String,
	x: String,
	y: String,
) -> bool {
	// Mirrors ImplProofs.add-follower-preserves-y.
	let mut set = edge_set(edges);
	let before = set.contains(&(x.clone(), y.clone()));
	add_follower(&mut set, &follower, &followee);
	if y != followee {
		set.contains(&(x, y)) == before
	} else {
		let expected = before || x == follower;
		set.contains(&(x, y)) == expected
	}
}

#[quickcheck]
fn prop_remove_follower_self(
	edges: Vec<(String, String)>,
	follower: String,
	followee: String,
) -> bool {
	// Mirrors ImplProofs.remove-follower-self.
	let mut set = edge_set(edges);
	remove_follower(&mut set, &follower, &followee);
	!set.contains(&(follower, followee))
}

#[quickcheck]
fn prop_remove_follower_preserves_x(
	edges: Vec<(String, String)>,
	follower: String,
	followee: String,
	x: String,
	y: String,
) -> bool {
	// Mirrors ImplProofs.remove-follower-preserves-x.
	let mut set = edge_set(edges);
	let before = set.contains(&(x.clone(), y.clone()));
	remove_follower(&mut set, &follower, &followee);
	if x != follower {
		set.contains(&(x, y)) == before
	} else {
		let expected = before && y != followee;
		set.contains(&(x, y)) == expected
	}
}

#[quickcheck]
fn prop_remove_follower_preserves_y(
	edges: Vec<(String, String)>,
	follower: String,
	followee: String,
	x: String,
	y: String,
) -> bool {
	// Mirrors ImplProofs.remove-follower-preserves-y.
	let mut set = edge_set(edges);
	let before = set.contains(&(x.clone(), y.clone()));
	remove_follower(&mut set, &follower, &followee);
	if y != followee {
		set.contains(&(x, y)) == before
	} else {
		let expected = before && x != follower;
		set.contains(&(x, y)) == expected
	}
}

#[quickcheck]
fn prop_new_post_author(username: String, text: String, flag: bool) -> bool {
	// Mirrors ImplProofs.new-post-author.
	new_post(&username, &text, &account(flag)).author == username
}

#[quickcheck]
fn prop_new_post_text(username: String, text: String, flag: bool) -> bool {
	// Mirrors ImplProofs.new-post-text.
	new_post(&username, &text, &account(flag)).text == text
}

#[quickcheck]
fn prop_new_post_visibility(username: String, text: String, flag: bool) -> bool {
	// Mirrors ImplProofs.new-post-visibility.
	let acc = account(flag);
	new_post(&username, &text, &acc).visibility == acc.default_visibility
}

#[quickcheck]
fn prop_new_post_status(username: String, text: String, flag: bool) -> bool {
	// Mirrors ImplProofs.new-post-status.
	new_post(&username, &text, &account(flag)).status == PostStatus::Live
}

#[quickcheck]
fn prop_new_post_likes(username: String, text: String, flag: bool) -> bool {
	// Mirrors ImplProofs.new-post-likes.
	new_post(&username, &text, &account(flag)).likes.is_empty()
}

#[quickcheck]
fn prop_new_post_replies(username: String, text: String, flag: bool) -> bool {
	// Mirrors ImplProofs.new-post-replies.
	new_post(&username, &text, &account(flag))
		.replies
		.is_empty()
}

#[quickcheck]
fn prop_new_post_parent(username: String, text: String, flag: bool) -> bool {
	// Mirrors ImplProofs.new-post-parent.
	new_post(&username, &text, &account(flag)).parent.is_none()
}

#[quickcheck]
fn prop_new_reply_author(username: String, text: String, flag: bool, parent_flag: bool) -> bool {
	// Mirrors ImplProofs.new-reply-author.
	let reply = new_reply(
		&username,
		&text,
		&account(flag),
		1,
		&arbitrary_post(parent_flag, "parent".to_owned(), "body".to_owned()),
	);
	reply.author == username
}

#[quickcheck]
fn prop_new_reply_text(username: String, text: String, flag: bool, parent_flag: bool) -> bool {
	// Mirrors ImplProofs.new-reply-text.
	let reply = new_reply(
		&username,
		&text,
		&account(flag),
		1,
		&arbitrary_post(parent_flag, "parent".to_owned(), "body".to_owned()),
	);
	reply.text == text
}

#[quickcheck]
fn prop_new_reply_status(username: String, text: String, flag: bool, parent_flag: bool) -> bool {
	// Mirrors ImplProofs.new-reply-status.
	let reply = new_reply(
		&username,
		&text,
		&account(flag),
		1,
		&arbitrary_post(parent_flag, "parent".to_owned(), "body".to_owned()),
	);
	reply.status == PostStatus::Live
}

#[quickcheck]
fn prop_new_reply_likes(username: String, text: String, flag: bool, parent_flag: bool) -> bool {
	// Mirrors ImplProofs.new-reply-likes.
	let reply = new_reply(
		&username,
		&text,
		&account(flag),
		1,
		&arbitrary_post(parent_flag, "parent".to_owned(), "body".to_owned()),
	);
	reply.likes.is_empty()
}

#[quickcheck]
fn prop_new_reply_replies(username: String, text: String, flag: bool, parent_flag: bool) -> bool {
	// Mirrors ImplProofs.new-reply-replies.
	let reply = new_reply(
		&username,
		&text,
		&account(flag),
		1,
		&arbitrary_post(parent_flag, "parent".to_owned(), "body".to_owned()),
	);
	reply.replies.is_empty()
}

#[quickcheck]
fn prop_new_reply_parent(
	username: String,
	text: String,
	flag: bool,
	parent_flag: bool,
	parent_id: u64,
) -> bool {
	// Mirrors ImplProofs.new-reply-parent.
	let reply = new_reply(
		&username,
		&text,
		&account(flag),
		parent_id,
		&arbitrary_post(parent_flag, "parent".to_owned(), "body".to_owned()),
	);
	reply.parent == Some(parent_id)
}

#[quickcheck]
fn prop_new_reply_visibility_everyone(
	username: String,
	text: String,
	flag: bool,
	parent_id: u64,
) -> bool {
	// Mirrors ImplProofs.new-reply-visibility-everyone.
	let acc = account(flag);
	let parent = arbitrary_post(true, "parent".to_owned(), "body".to_owned());
	let reply = new_reply(&username, &text, &acc, parent_id, &parent);
	reply.visibility == acc.default_visibility
}

#[quickcheck]
fn prop_new_reply_visibility_followers_only(
	username: String,
	text: String,
	flag: bool,
	parent_id: u64,
) -> bool {
	// Mirrors ImplProofs.new-reply-visibility-followers-only.
	let acc = account(flag);
	let mut parent = arbitrary_post(true, "parent".to_owned(), "body".to_owned());
	parent.visibility = Visibility::FollowersOnly;
	let reply = new_reply(&username, &text, &acc, parent_id, &parent);
	reply.visibility == Visibility::FollowersOnly
}

#[quickcheck]
fn prop_extract_sid_publish(sid: u64, text: String) -> bool {
	// Mirrors ImplProofs.extract-sid-publish.
	extract_sid(&Command::Publish {
		sid,
		text,
		parent: None,
	}) == Some(sid)
}

#[quickcheck]
fn prop_extract_sid_delete(sid: u64, pid: u64) -> bool {
	// Mirrors ImplProofs.extract-sid-delete.
	extract_sid(&Command::Delete { sid, pid }) == Some(sid)
}

#[quickcheck]
fn prop_extract_sid_read_post(sid: Option<u64>, pid: u64) -> bool {
	// Mirrors ImplProofs.extract-sid-read-post.
	extract_sid(&Command::ReadPost { sid, pid }) == sid
}

#[quickcheck]
fn prop_extract_sid_read_personal_timeline(sid: u64, len: u64) -> bool {
	// Mirrors ImplProofs.extract-sid-read-personal-timeline.
	extract_sid(&Command::ReadPersonalTimeline { sid, len }) == Some(sid)
}

#[quickcheck]
fn prop_extract_sid_read_global_timeline(sid: Option<u64>, len: u64) -> bool {
	// Mirrors ImplProofs.extract-sid-read-global-timeline.
	extract_sid(&Command::ReadGlobalTimeline { sid, len }) == sid
}

#[quickcheck]
fn prop_extract_sid_authenticate(username: String, password: String) -> bool {
	// Mirrors ImplProofs.extract-sid-authenticate.
	extract_sid(&Command::Authenticate { username, password }).is_none()
}

#[quickcheck]
fn prop_extract_sid_revoke_token(sid: u64) -> bool {
	// Mirrors ImplProofs.extract-sid-revoke-token.
	extract_sid(&Command::RevokeToken { sid }) == Some(sid)
}

#[quickcheck]
fn prop_extract_sid_register(username: String, password: String) -> bool {
	// Mirrors ImplProofs.extract-sid-register.
	extract_sid(&Command::Register { username, password }).is_none()
}

#[quickcheck]
fn prop_extract_sid_follow(sid: u64, username: String) -> bool {
	// Mirrors ImplProofs.extract-sid-follow.
	extract_sid(&Command::Follow {
		sid,
		followee: username,
	}) == Some(sid)
}

#[quickcheck]
fn prop_extract_sid_unfollow(sid: u64, username: String) -> bool {
	// Mirrors ImplProofs.extract-sid-unfollow.
	extract_sid(&Command::Unfollow {
		sid,
		followee: username,
	}) == Some(sid)
}

#[quickcheck]
fn prop_extract_sid_like(sid: u64, pid: u64) -> bool {
	// Mirrors ImplProofs.extract-sid-like.
	extract_sid(&Command::Like { sid, pid }) == Some(sid)
}

#[quickcheck]
fn prop_extract_sid_unlike(sid: u64, pid: u64) -> bool {
	// Mirrors ImplProofs.extract-sid-unlike.
	extract_sid(&Command::Unlike { sid, pid }) == Some(sid)
}

#[quickcheck]
fn prop_extract_sid_time_passes() -> bool {
	// Mirrors ImplProofs.extract-sid-time-passes.
	extract_sid(&Command::TimePasses).is_none()
}

#[quickcheck]
fn prop_return_post_fields(
	author: String,
	text: String,
	flag: bool,
	status_flag: bool,
	likes: Vec<String>,
	replies: Vec<u64>,
	parent: Option<u64>,
) -> bool {
	// Mirrors ImplProofs.return-post-fields.
	let post = post_with(
		author.clone(),
		text.clone(),
		visibility(flag),
		status(status_flag),
		likes.clone(),
		replies.clone(),
		parent,
	);
	return_post(&post)
		== CommandResult::ReturnedPost {
			author,
			text,
			likes: likes.len() as u64,
			replies,
		}
}

#[quickcheck]
fn prop_follows_post_author_present(
	user: String,
	author: String,
	pid: u64,
	should_follow: bool,
) -> bool {
	// Mirrors ImplProofs.follows-post-author-present.
	let mut world = World::default();
	world
		.posts
		.insert(pid, arbitrary_post(true, author.clone(), "body".to_owned()));
	if should_follow {
		world.follows.insert((user.clone(), author.clone()));
	}
	follows_post_author(&world, &user, pid) == should_follow
}

#[quickcheck]
fn prop_follows_post_author_absent(user: String, pid: u64, author: String) -> bool {
	// Mirrors ImplProofs.follows-post-author-absent.
	let other_pid = pid.wrapping_add(1);
	let mut world = World::default();
	world.posts.insert(
		other_pid,
		arbitrary_post(true, author.clone(), "body".to_owned()),
	);
	world.follows.insert((user.clone(), author));
	world.newest_first.push(other_pid);
	!follows_post_author(&world, &user, pid)
}

#[quickcheck]
fn prop_like_list_member(user: String, likes: Vec<String>) -> bool {
	// Mirrors ImplProofs.like-list-member.
	contains(&like_list(&likes, &user), &user)
}

#[quickcheck]
fn prop_like_list_preserves_other(user: String, other: String, likes: Vec<String>) -> bool {
	// Mirrors ImplProofs.like-list-preserves-other.
	let before = contains(&likes, &other);
	let after = contains(&like_list(&likes, &user), &other);
	after == (before || user == other)
}

#[quickcheck]
fn prop_unlike_list_not_member(user: String, likes: Vec<String>) -> bool {
	// Mirrors ImplProofs.unlike-list-not-member.
	!contains(&unlike_list(&likes, &user), &user)
}

#[quickcheck]
fn prop_unlike_list_preserves_other(user: String, other: String, likes: Vec<String>) -> bool {
	// Mirrors ImplProofs.unlike-list-preserves-other.
	let before = contains(&likes, &other);
	let after = contains(&unlike_list(&likes, &user), &other);
	after == (before && user != other)
}

#[quickcheck]
fn prop_like_list_idempotent(user: String, likes: Vec<String>) -> bool {
	// Mirrors ImplProofs.like-list-idempotent.
	let once = like_list(&likes, &user);
	like_list(&once, &user) == once
}

#[quickcheck]
fn prop_like_list_no_duplicates(user: String, likes: Vec<String>) -> bool {
	// Mirrors ImplProofs.like-list-no-duplicates.
	let unique: Vec<String> = likes
		.into_iter()
		.collect::<BTreeSet<_>>()
		.into_iter()
		.collect();
	let after = like_list(&unique, &user);
	after.iter().collect::<BTreeSet<_>>().len() == after.len()
}

#[quickcheck]
fn prop_like_list_length(user: String, likes: Vec<String>) -> bool {
	// Mirrors ImplProofs.like-list-length.
	let after = like_list(&likes, &user);
	if contains(&likes, &user) {
		after.len() == likes.len()
	} else {
		after.len() == likes.len() + 1
	}
}

#[quickcheck]
fn prop_unlike_list_idempotent(user: String, likes: Vec<String>) -> bool {
	// Mirrors ImplProofs.unlike-list-idempotent.
	let once = unlike_list(&likes, &user);
	unlike_list(&once, &user) == once
}

#[quickcheck]
fn prop_unlike_list_no_duplicates(user: String, likes: Vec<String>) -> bool {
	// Mirrors ImplProofs.unlike-list-no-duplicates.
	let unique: Vec<String> = likes
		.into_iter()
		.collect::<BTreeSet<_>>()
		.into_iter()
		.collect();
	let after = unlike_list(&unique, &user);
	after.iter().collect::<BTreeSet<_>>().len() == after.len()
}

#[quickcheck]
fn prop_unlike_list_absent(user: String, likes: Vec<String>) -> bool {
	// Mirrors ImplProofs.unlike-list-absent and
	// unlike-list-length-absent.
	let likes: Vec<String> = likes.into_iter().filter(|liked| liked != &user).collect();
	!contains(&likes, &user)
		&& unlike_list(&likes, &user) == likes
		&& unlike_list(&likes, &user).len() == likes.len()
}

fn world_with_session(username: &str, sid: u64) -> World {
	let mut world = World::default();
	world.accounts.insert(username.to_owned(), account(true));
	world
		.sessions
		.insert(sid, SessionStatus::Active(username.to_owned()));
	world
}

#[quickcheck]
fn prop_active_session_with_account_is_valid(
	username: String,
	sid: u64,
	account_flag: bool,
) -> bool {
	// Mirrors ImplProofs.active-session-with-account-is-valid.
	let mut world = World::default();
	let acc = account(account_flag);
	world.accounts.insert(username.clone(), acc.clone());
	world
		.sessions
		.insert(sid, SessionStatus::Active(username.clone()));
	let valid = world.valid_session(sid);
	valid
		.as_ref()
		.is_some_and(|session| session.username == username && session.account == acc)
}

#[quickcheck]
fn prop_valid_session_has_active_session(username: String, sid: u64, account_flag: bool) -> bool {
	// Mirrors ImplProofs.valid-session-has-active-session.
	let mut world = World::default();
	world
		.accounts
		.insert(username.clone(), account(account_flag));
	world
		.sessions
		.insert(sid, SessionStatus::Active(username.clone()));
	world
		.valid_session(sid)
		.is_some_and(|session| world.session_at(sid) == SessionStatus::Active(session.username))
}

#[quickcheck]
fn prop_valid_session_has_account(username: String, sid: u64, account_flag: bool) -> bool {
	// Mirrors ImplProofs.valid-session-has-account.
	let mut world = World::default();
	let acc = account(account_flag);
	world.accounts.insert(username.clone(), acc);
	world.sessions.insert(sid, SessionStatus::Active(username));
	world
		.valid_session(sid)
		.is_some_and(|session| world.account_at(&session.username) == Some(&session.account))
}

#[quickcheck]
fn prop_unused_session_has_no_witness(sid: u64) -> bool {
	// Mirrors ImplProofs.unused-session-has-no-witness.
	World::default().valid_session(sid).is_none()
}

#[quickcheck]
fn prop_revoked_session_has_no_witness(username: String, sid: u64) -> bool {
	// Mirrors ImplProofs.revoked-session-has-no-witness.
	let mut world = world_with_session(&username, sid);
	world.sessions.insert(sid, SessionStatus::Revoked);
	world.valid_session(sid).is_none()
}

#[quickcheck]
fn prop_active_session_without_account_has_no_witness(username: String, sid: u64) -> bool {
	// Mirrors ImplProofs.active-session-without-account-has-no-witness.
	let mut world = World::default();
	world.sessions.insert(sid, SessionStatus::Active(username));
	world.valid_session(sid).is_none()
}

#[quickcheck]
fn prop_can_read_post_requires_valid_session(
	username: String,
	sid: u64,
	pid: u64,
	author: String,
	text: String,
	revoked: bool,
) -> bool {
	// Mirrors ImplProofs.can-read-post-requires-valid-session.
	let mut world = World::default();
	world.accounts.insert(username, account(true));
	if revoked {
		world.sessions.insert(sid, SessionStatus::Revoked);
	}
	world.posts.insert(pid, arbitrary_post(true, author, text));
	!world.can_read_post(sid, pid)
}

#[quickcheck]
fn prop_can_read_post_public(
	username: String,
	author: String,
	sid: u64,
	pid: u64,
	text: String,
) -> bool {
	// Mirrors ImplProofs.can-read-post-public.
	let mut world = world_with_session(&username, sid);
	world.posts.insert(pid, arbitrary_post(true, author, text));
	world.can_read_post(sid, pid)
}

#[quickcheck]
fn prop_can_read_post_private_follows(
	username: String,
	author: String,
	sid: u64,
	pid: u64,
	text: String,
) -> bool {
	// Mirrors ImplProofs.can-read-post-private.
	let mut world = world_with_session(&username, sid);
	let mut post = arbitrary_post(true, author.clone(), text);
	post.visibility = Visibility::FollowersOnly;
	world.posts.insert(pid, post);
	world.follows.insert((username, author));
	world.can_read_post(sid, pid)
}

#[quickcheck]
fn prop_post_missing_unreadable(username: String, sid: u64, pid: u64) -> bool {
	// Mirrors ImplProofs.post-missing-unreadable.
	let world = world_with_session(&username, sid);
	!world.can_read_post(sid, pid)
}

#[quickcheck]
fn prop_post_deleted_unreadable(
	username: String,
	author: String,
	sid: u64,
	pid: u64,
	text: String,
) -> bool {
	// Mirrors ImplProofs.post-deleted-unreadable.
	let mut world = world_with_session(&username, sid);
	let mut post = arbitrary_post(true, author, text);
	post.status = PostStatus::Deleted;
	world.posts.insert(pid, post);
	!world.can_read_post(sid, pid)
}

#[quickcheck]
fn prop_post_private_unfollowed_unreadable(
	username: String,
	author: String,
	sid: u64,
	pid: u64,
	text: String,
) -> bool {
	// Mirrors ImplProofs.post-private-unfollowed-unreadable.
	let mut world = world_with_session(&username, sid);
	let mut post = arbitrary_post(true, author.clone(), text);
	post.visibility = Visibility::FollowersOnly;
	world.posts.insert(pid, post);
	// Exercise removal of an existing edge; then leave a non-empty follow
	// set containing a different edge.
	world.follows.insert((username.clone(), author.clone()));
	world.follows.remove(&(username.clone(), author.clone()));
	world
		.follows
		.insert((other_name(&username), other_name(&author)));
	let unrelated_edge = (other_name(&username), other_name(&author));
	!world.follows.contains(&(username, author))
		&& world.follows.contains(&unrelated_edge)
		&& !world.can_read_post(sid, pid)
}

#[quickcheck]
fn prop_is_post_public_live_everyone(author: String, text: String, pid: u64) -> bool {
	// Mirrors ImplProofs.public-post-live-everyone.
	let mut world = World::default();
	world.posts.insert(pid, arbitrary_post(true, author, text));
	world.is_post_public(pid) && world.can_read_post_anonymous(pid)
}

#[quickcheck]
fn prop_is_post_public_unreadable(author: String, text: String, pid: u64, mode: u8) -> bool {
	// Mirrors ImplProofs.anonymous-missing-unreadable,
	// anonymous-private-unreadable and anonymous-deleted-unreadable.
	let mut world = World::default();
	match mode % 3 {
		0 => {}
		1 => {
			let mut post = arbitrary_post(true, author, text);
			post.status = PostStatus::Deleted;
			world.posts.insert(pid, post);
		}
		_ => {
			let post = arbitrary_post(false, author, text);
			world.posts.insert(pid, post);
		}
	}
	!world.is_post_public(pid) && !world.can_read_post_anonymous(pid)
}

#[quickcheck]
fn prop_show_tweets_empty() -> bool {
	// Mirrors ImplProofs.show-tweets-empty.
	show_tweets(&[]).is_empty()
}

#[quickcheck]
fn prop_show_tweets_singleton(twt: u64) -> bool {
	// Mirrors ImplProofs.show-tweets-singleton.
	show_tweets(&[twt]) == twt.to_string()
}

#[quickcheck]
fn prop_show_tweets_many(twt: u64, twt2: u64, rest: Vec<u64>) -> bool {
	// Mirrors ImplProofs.show-tweets-many.
	let mut ids = vec![twt, twt2];
	ids.extend(rest.iter().copied());
	let expected = format!("{}, {}", twt, show_tweets(&ids[1..]));
	show_tweets(&ids) == expected
}

#[quickcheck]
fn prop_show_tweets_golden() -> bool {
	// Mirrors ImplProofs.show-tweets-golden.
	show_tweets(&[1, 2, 3]) == "1, 2, 3"
}

fn small(n: u64) -> u64 {
	n % 10_000 + 1
}

fn other_name(name: &str) -> String {
	format!("{name}-other")
}

fn dedup(likes: Vec<String>) -> Vec<String> {
	likes
		.into_iter()
		.collect::<BTreeSet<_>>()
		.into_iter()
		.collect()
}

fn timeline_world(
	username: &str,
	sid: u64,
	follow_a: bool,
	follow_b: bool,
	self_follow: bool,
) -> World {
	let author_a = format!("{username}-a");
	let author_b = format!("{username}-b");
	let mut world = World::default();
	world.accounts.insert(username.to_owned(), account(true));
	world.accounts.insert(author_a.clone(), account(false));
	world.accounts.insert(author_b.clone(), account(true));
	world
		.sessions
		.insert(sid, SessionStatus::Active(username.to_owned()));

	let mut own = arbitrary_post(true, username.to_owned(), "post 1".to_owned());
	own.status = PostStatus::Live;
	let mut a_private = arbitrary_post(false, author_a.clone(), "post 2".to_owned());
	a_private.status = PostStatus::Live;
	let mut b_deleted = arbitrary_post(true, author_b.clone(), "post 3".to_owned());
	b_deleted.status = PostStatus::Deleted;
	let mut a_public = arbitrary_post(true, author_a.clone(), "post 4".to_owned());
	a_public.status = PostStatus::Live;
	let mut b_private = arbitrary_post(false, author_b.clone(), "post 5".to_owned());
	b_private.status = PostStatus::Live;
	for (pid, post) in [
		(1, own),
		(2, a_private),
		(3, b_deleted),
		(4, a_public),
		(5, b_private),
	] {
		world.posts.insert(pid, post);
	}
	world.newest_first = vec![5, 3, 1, 4, 2];
	if follow_a {
		world.follows.insert((username.to_owned(), author_a));
	}
	if follow_b {
		world.follows.insert((username.to_owned(), author_b));
	}
	if self_follow {
		world
			.follows
			.insert((username.to_owned(), username.to_owned()));
	}
	world
}

#[quickcheck]
fn prop_apply_register_success(username: String, password: String, other_password: String) -> bool {
	// Mirrors ImplProofs.step-register-success and step-register-unchanged.
	let other = other_name(&username);
	let mut world = World::default();
	world.accounts.insert(
		other.clone(),
		Account {
			password: other_password,
			default_visibility: Visibility::FollowersOnly,
		},
	);
	world.sessions.insert(1, SessionStatus::Revoked);
	world
		.posts
		.insert(1, arbitrary_post(true, other.clone(), "body".to_owned()));
	world.follows.insert((other.clone(), username.clone()));
	world.newest_first.push(1);
	let before = world.clone();
	let result = world.apply(Command::Register {
		username: username.clone(),
		password: password.clone(),
	});
	if result != CommandResult::Success {
		return false;
	}
	let expected = Account {
		password,
		default_visibility: Visibility::Everyone,
	};
	let mut accounts_without_new = world.accounts.clone();
	let new_account = accounts_without_new.remove(&username);
	new_account.as_ref() == Some(&expected)
		&& accounts_without_new == before.accounts
		&& world.accounts.len() == before.accounts.len() + 1
		&& world.sessions == before.sessions
		&& world.posts == before.posts
		&& world.follows == before.follows
		&& world.newest_first == before.newest_first
}

#[quickcheck]
fn prop_apply_register_duplicate(
	username: String,
	old_password: String,
	new_password: String,
) -> bool {
	// Mirrors ImplProofs.step-register-duplicate.
	let mut world = World::default();
	world.accounts.insert(
		username.clone(),
		Account {
			password: old_password,
			default_visibility: Visibility::Everyone,
		},
	);
	let before = world.clone();
	world.apply(Command::Register {
		username,
		password: new_password,
	}) == CommandResult::SignupFailed
		&& world == before
}

#[quickcheck]
fn prop_apply_authenticate_success(username: String, password: String, flag: bool) -> bool {
	// Mirrors ImplProofs.step-login-success and step-login-unchanged.
	let user_account = Account {
		password: password.clone(),
		default_visibility: visibility(flag),
	};
	let mut world = World::default();
	world.accounts.insert(username.clone(), user_account);
	world.sessions.insert(1, SessionStatus::Revoked);
	world.posts.insert(
		1,
		arbitrary_post(true, other_name(&username), "body".to_owned()),
	);
	world.newest_first.push(1);
	let before = world.clone();
	let result = world.apply(Command::Authenticate {
		username: username.clone(),
		password,
	});
	match result {
		CommandResult::IssuedSession(sid) => {
			let mut expected_sessions = before.sessions.clone();
			expected_sessions.insert(sid, SessionStatus::Active(username));
			before.session_at(sid) == SessionStatus::Unused
				&& world.sessions == expected_sessions
				&& world.accounts == before.accounts
				&& world.posts == before.posts
				&& world.follows == before.follows
				&& world.newest_first == before.newest_first
		}
		_ => false,
	}
}

#[quickcheck]
fn prop_apply_authenticate_unknown(username: String, password: String) -> bool {
	// Mirrors ImplProofs.step-login-failed.
	let mut world = World::default();
	let before = world.clone();
	world.apply(Command::Authenticate { username, password }) == CommandResult::LoginFailed
		&& world == before
}

#[quickcheck]
fn prop_apply_authenticate_wrong_password(username: String, password: String, flag: bool) -> bool {
	// Mirrors ImplProofs.step-login-failed.
	let stored = format!("{password}-stored");
	let mut world = World::default();
	world.accounts.insert(
		username.clone(),
		Account {
			password: stored,
			default_visibility: visibility(flag),
		},
	);
	let before = world.clone();
	world.apply(Command::Authenticate { username, password }) == CommandResult::LoginFailed
		&& world == before
}

#[quickcheck]
fn prop_apply_revoke_active(username: String, flag: bool) -> bool {
	// Mirrors ImplProofs.step-logout-success and step-logout-unchanged.
	let mut world = World::default();
	world.accounts.insert(username.clone(), account(flag));
	world.accounts.insert(other_name(&username), account(!flag));
	world
		.sessions
		.insert(1, SessionStatus::Active(username.clone()));
	world
		.sessions
		.insert(2, SessionStatus::Active(other_name(&username)));
	world.posts.insert(
		1,
		arbitrary_post(flag, other_name(&username), "body".to_owned()),
	);
	world
		.follows
		.insert((username.clone(), other_name(&username)));
	world.newest_first.push(1);
	let before = world.clone();
	let mut expected_sessions = before.sessions.clone();
	expected_sessions.insert(1, SessionStatus::Revoked);
	world.apply(Command::RevokeToken { sid: 1 }) == CommandResult::Success
		&& world.session_at(1) == SessionStatus::Revoked
		&& world.sessions == expected_sessions
		&& world.accounts == before.accounts
		&& world.posts == before.posts
		&& world.follows == before.follows
		&& world.newest_first == before.newest_first
}

#[quickcheck]
fn prop_apply_revoke_expired(username: String, revoked: bool, flag: bool) -> bool {
	// Mirrors ImplProofs.step-logout-expired.
	let mut world = World::default();
	world.accounts.insert(username, account(flag));
	if revoked {
		world.sessions.insert(1, SessionStatus::Revoked);
	}
	let before = world.clone();
	world.apply(Command::RevokeToken { sid: 1 }) == CommandResult::Expired && world == before
}

#[quickcheck]
fn prop_apply_publish_expired(username: String, text: String, revoked: bool, flag: bool) -> bool {
	// Mirrors ImplProofs.step-failed-access-no-valid-session and
	// extract-sid-publish.
	let mut world = World::default();
	world.accounts.insert(username, account(flag));
	if revoked {
		world.sessions.insert(1, SessionStatus::Revoked);
	}
	let before = world.clone();
	world.apply(Command::Publish {
		sid: 1,
		text,
		parent: None,
	}) == CommandResult::Expired
		&& world == before
}

#[quickcheck]
fn prop_apply_reply_expired(username: String, text: String, revoked: bool, flag: bool) -> bool {
	// Mirrors ImplProofs.step-failed-access-no-valid-session and
	// extract-sid-publish.
	let mut world = World::default();
	world.accounts.insert(username, account(flag));
	if revoked {
		world.sessions.insert(1, SessionStatus::Revoked);
	}
	let before = world.clone();
	world.apply(Command::Publish {
		sid: 1,
		text,
		parent: Some(1),
	}) == CommandResult::Expired
		&& world == before
}

#[quickcheck]
fn prop_apply_publish_post(username: String, text: String, flag: bool) -> bool {
	// Mirrors ImplProofs.step-publish-fresh-post, step-publish-post-present,
	// step-publish-newest-first and step-publish-preserves.
	let acc = Account {
		password: "password".to_owned(),
		default_visibility: visibility(flag),
	};
	let mut world = World::default();
	world.accounts.insert(username.clone(), acc.clone());
	world
		.sessions
		.insert(1, SessionStatus::Active(username.clone()));
	world.posts.insert(
		1,
		arbitrary_post(!flag, other_name(&username), "old".to_owned()),
	);
	world
		.follows
		.insert((username.clone(), other_name(&username)));
	world.newest_first.push(1);
	let before = world.clone();
	let result = world.apply(Command::Publish {
		sid: 1,
		text: text.clone(),
		parent: None,
	});
	match result {
		CommandResult::CreatedPost(pid) => {
			if before.posts.contains_key(&pid) {
				return false;
			}
			let mut posts_without_new = world.posts.clone();
			let new_entry = posts_without_new.remove(&pid);
			let mut expected_newest_first = vec![pid];
			expected_newest_first.extend(before.newest_first.iter().copied());
			new_entry.as_ref() == Some(&new_post(&username, &text, &acc))
				&& posts_without_new == before.posts
				&& world.posts.len() == before.posts.len() + 1
				&& world.newest_first == expected_newest_first
				&& world.accounts == before.accounts
				&& world.sessions == before.sessions
				&& world.follows == before.follows
		}
		_ => false,
	}
}

#[quickcheck]
fn prop_apply_publish_reply(
	username: String,
	text: String,
	flag: bool,
	parent_author: String,
	parent_vis: bool,
) -> bool {
	// Mirrors ImplProofs.step-reply-fresh, step-reply-post-present,
	// step-reply-newest-first, step-reply-parent-fields, step-reply-preserves
	// and step-reply-not-parent.
	let acc = Account {
		password: "password".to_owned(),
		default_visibility: visibility(flag),
	};
	let mut world = World::default();
	world.accounts.insert(username.clone(), acc.clone());
	world
		.sessions
		.insert(1, SessionStatus::Active(username.clone()));
	let parent = post_with(
		parent_author.clone(),
		"parent".to_owned(),
		visibility(parent_vis),
		PostStatus::Live,
		vec!["liker".to_owned()],
		vec![7],
		None,
	);
	world.posts.insert(1, parent.clone());
	world.posts.insert(
		7,
		post_with(
			parent_author.clone(),
			"child".to_owned(),
			visibility(parent_vis),
			PostStatus::Live,
			Vec::new(),
			Vec::new(),
			Some(1),
		),
	);
	world.newest_first.extend([7, 1]);
	world.follows.insert((username.clone(), parent_author));
	let before = world.clone();
	let result = world.apply(Command::Publish {
		sid: 1,
		text: text.clone(),
		parent: Some(1),
	});
	match result {
		CommandResult::CreatedPost(pid) => {
			let expected_reply = new_reply(&username, &text, &acc, 1, &parent);
			let mut expected_replies = vec![pid];
			expected_replies.extend(parent.replies.iter().copied());
			let expected_parent = Post {
				replies: expected_replies,
				..parent.clone()
			};
			let mut posts_without_new = world.posts.clone();
			let new_entry = posts_without_new.remove(&pid);
			new_entry.as_ref() == Some(&expected_reply)
				&& posts_without_new.get(&1) == Some(&expected_parent)
				&& posts_without_new.get(&7) == before.posts.get(&7)
				&& posts_without_new.len() == 2
				&& world.posts.len() == before.posts.len() + 1
				&& world.posts.get(&1) == Some(&expected_parent)
				&& world.posts.get(&7) == before.posts.get(&7)
				&& world.newest_first == vec![pid, 7, 1]
				&& world.accounts == before.accounts
				&& world.sessions == before.sessions
				&& world.follows == before.follows
				&& pid != 1 && pid != 7
		}
		_ => false,
	}
}

#[quickcheck]
fn prop_apply_publish_reply_denied(
	username: String,
	text: String,
	parent_pid: u64,
	mode: u8,
) -> bool {
	// Mirrors ImplProofs.step-reply-denied.
	let pid = small(parent_pid);
	let mut world = World::default();
	world.accounts.insert(username.clone(), account(true));
	world
		.sessions
		.insert(1, SessionStatus::Active(username.clone()));
	match mode % 3 {
		0 => {}
		1 => {
			let mut post = arbitrary_post(true, other_name(&username), "deleted".to_owned());
			post.status = PostStatus::Deleted;
			world.posts.insert(pid, post);
			world.newest_first.push(pid);
		}
		_ => {
			let post = arbitrary_post(false, other_name(&username), "private".to_owned());
			world.posts.insert(pid, post);
			world.newest_first.push(pid);
		}
	}
	let before = world.clone();
	world.apply(Command::Publish {
		sid: 1,
		text,
		parent: Some(pid),
	}) == CommandResult::Denied
		&& world == before
}

#[quickcheck]
fn prop_apply_delete_success(username: String, was_deleted: bool, flag: bool) -> bool {
	// Mirrors ImplProofs.step-delete-success, step-delete-fields and
	// step-delete-preserves.
	let mut world = World::default();
	world.accounts.insert(username.clone(), account(flag));
	world
		.sessions
		.insert(1, SessionStatus::Active(username.clone()));
	let post = post_with(
		username.clone(),
		"body".to_owned(),
		visibility(flag),
		if was_deleted {
			PostStatus::Deleted
		} else {
			PostStatus::Live
		},
		vec!["liker".to_owned()],
		vec![2],
		None,
	);
	world.posts.insert(1, post);
	world.posts.insert(
		2,
		post_with(
			other_name(&username),
			"other".to_owned(),
			Visibility::Everyone,
			PostStatus::Live,
			Vec::new(),
			Vec::new(),
			Some(1),
		),
	);
	world.newest_first.extend([2, 1]);
	world
		.follows
		.insert((username.clone(), other_name(&username)));
	let before = world.clone();
	let result = world.apply(Command::Delete { sid: 1, pid: 1 });
	if result != CommandResult::Success {
		return false;
	}
	let Some(before_post) = before.post_at(1) else {
		return false;
	};
	let Some(after_post) = world.post_at(1) else {
		return false;
	};
	after_post.status == PostStatus::Deleted
		&& after_post.author == before_post.author
		&& after_post.text == before_post.text
		&& after_post.likes == before_post.likes
		&& after_post.replies == before_post.replies
		&& world.posts.get(&2) == before.posts.get(&2)
		&& world.posts.len() == before.posts.len()
		&& world.accounts == before.accounts
		&& world.sessions == before.sessions
		&& world.follows == before.follows
		&& world.newest_first == before.newest_first
}

#[quickcheck]
fn prop_apply_delete_denied(username: String, author: String, missing: bool) -> bool {
	// Mirrors ImplProofs.step-delete-denied.
	let mut world = World::default();
	world.accounts.insert(username.clone(), account(true));
	world
		.sessions
		.insert(1, SessionStatus::Active(username.clone()));
	if !missing {
		let author = if author == username {
			other_name(&username)
		} else {
			author
		};
		world
			.posts
			.insert(1, arbitrary_post(true, author, "body".to_owned()));
		world.newest_first.push(1);
	}
	let before = world.clone();
	world.apply(Command::Delete { sid: 1, pid: 1 }) == CommandResult::Denied && world == before
}

#[quickcheck]
fn prop_apply_delete_expired(username: String, text: String, flag: bool, revoked: bool) -> bool {
	// Mirrors ImplProofs.step-failed-access-no-valid-session and
	// extract-sid-delete.
	let mut world = World::default();
	world.accounts.insert(username.clone(), account(flag));
	if revoked {
		world.sessions.insert(1, SessionStatus::Revoked);
	}
	world.posts.insert(
		1,
		post_with(
			username,
			text,
			visibility(flag),
			PostStatus::Live,
			Vec::new(),
			Vec::new(),
			None,
		),
	);
	world.newest_first.push(1);
	let before = world.clone();
	world.apply(Command::Delete { sid: 1, pid: 1 }) == CommandResult::Expired && world == before
}

#[quickcheck]
fn prop_apply_read_post_logged_in(
	username: String,
	author: String,
	text: String,
	vis_flag: bool,
) -> bool {
	// Mirrors ImplProofs.step-read-post-logged-in.
	let mut world = World::default();
	world.accounts.insert(username.clone(), account(true));
	world
		.sessions
		.insert(1, SessionStatus::Active(username.clone()));
	let post = post_with(
		author.clone(),
		text,
		visibility(vis_flag),
		PostStatus::Live,
		vec!["a".to_owned(), "b".to_owned()],
		vec![2, 3],
		None,
	);
	world.posts.insert(1, post.clone());
	for id in [2, 3] {
		world.posts.insert(
			id,
			post_with(
				author.clone(),
				"reply".to_owned(),
				visibility(vis_flag),
				PostStatus::Live,
				Vec::new(),
				Vec::new(),
				Some(1),
			),
		);
	}
	world.newest_first.extend([3, 2, 1]);
	world.follows.insert((username, author));
	let before = world.clone();
	let expected = CommandResult::ReturnedPost {
		author: post.author.clone(),
		text: post.text.clone(),
		likes: post.likes.len() as u64,
		replies: post.replies.clone(),
	};
	world.apply(Command::ReadPost {
		sid: Some(1),
		pid: 1,
	}) == expected
		&& world == before
}

#[quickcheck]
fn prop_apply_read_post_anonymous(
	author: String,
	text: String,
	likes: Vec<String>,
	replies: Vec<u64>,
) -> bool {
	// Mirrors ImplProofs.step-read-post-anonymous.
	let likes = dedup(likes);
	let mut seen = BTreeSet::new();
	let replies: Vec<u64> = replies
		.into_iter()
		.filter(|id| *id != 1 && seen.insert(*id))
		.collect();
	let post = post_with(
		author.clone(),
		text.clone(),
		Visibility::Everyone,
		PostStatus::Live,
		likes,
		replies.clone(),
		None,
	);
	let mut world = World::default();
	world.posts.insert(1, post.clone());
	for id in &replies {
		world.posts.insert(
			*id,
			post_with(
				author.clone(),
				"reply".to_owned(),
				Visibility::Everyone,
				PostStatus::Live,
				Vec::new(),
				Vec::new(),
				Some(1),
			),
		);
	}
	world.newest_first.push(1);
	world.newest_first.extend(replies.iter().copied());
	let before = world.clone();
	let expected = CommandResult::ReturnedPost {
		author: post.author.clone(),
		text: post.text.clone(),
		likes: post.likes.len() as u64,
		replies: post.replies.clone(),
	};
	world.apply(Command::ReadPost { sid: None, pid: 1 }) == expected && world == before
}

#[quickcheck]
fn prop_apply_read_post_denied(username: String, mode: u8, text: String) -> bool {
	// Mirrors ImplProofs.step-read-post-denied.
	let mut world = World::default();
	world.accounts.insert(username.clone(), account(true));
	world
		.sessions
		.insert(1, SessionStatus::Active(username.clone()));
	match mode % 3 {
		0 => {}
		1 => {
			let mut post = arbitrary_post(true, other_name(&username), text);
			post.status = PostStatus::Deleted;
			world.posts.insert(1, post);
			world.newest_first.push(1);
		}
		_ => {
			let post = arbitrary_post(false, other_name(&username), text);
			world.posts.insert(1, post);
			world.newest_first.push(1);
		}
	}
	let before = world.clone();
	world.apply(Command::ReadPost {
		sid: Some(1),
		pid: 1,
	}) == CommandResult::Denied
		&& world == before
}

#[quickcheck]
fn prop_apply_read_post_expired(text: String, revoked: bool) -> bool {
	// Mirrors ImplProofs.step-failed-access-no-valid-session and
	// extract-sid-read-post.
	let mut world = World::default();
	world.accounts.insert("author".to_owned(), account(true));
	if revoked {
		world.sessions.insert(1, SessionStatus::Revoked);
	}
	world
		.posts
		.insert(1, arbitrary_post(true, "author".to_owned(), text));
	world.newest_first.push(1);
	let before = world.clone();
	world.apply(Command::ReadPost {
		sid: Some(1),
		pid: 1,
	}) == CommandResult::Expired
		&& world == before
}

#[quickcheck]
fn prop_apply_read_post_anonymous_unreadable(mode: u8, text: String) -> bool {
	// Mirrors ImplProofs.anonymous-missing-unreadable,
	// anonymous-deleted-unreadable and anonymous-private-unreadable.
	let mut world = World::default();
	match mode % 3 {
		0 => {}
		1 => {
			let mut post = arbitrary_post(true, "author".to_owned(), text);
			post.status = PostStatus::Deleted;
			world.posts.insert(1, post);
			world.newest_first.push(1);
		}
		_ => {
			let post = arbitrary_post(false, "author".to_owned(), text);
			world.posts.insert(1, post);
			world.newest_first.push(1);
		}
	}
	let before = world.clone();
	world.apply(Command::ReadPost { sid: None, pid: 1 }) == CommandResult::Expired
		&& world == before
}

#[quickcheck]
fn prop_apply_personal_timeline(
	username: String,
	sid: u64,
	len: u16,
	follow_a: bool,
	follow_b: bool,
	self_follow: bool,
) -> bool {
	// Mirrors ImplProofs.step-personal-timeline.
	let sid = small(sid);
	let mut world = timeline_world(&username, sid, follow_a, follow_b, self_follow);
	let expected: Vec<u64> = world
		.newest_first
		.iter()
		.copied()
		.filter(|pid| spec_can_read_post(&world, sid, *pid))
		.filter(|pid| spec_follows_post_author(&world, &username, *pid))
		.take(usize::from(len))
		.collect();
	let before = world.clone();
	world.apply(Command::ReadPersonalTimeline {
		sid,
		len: u64::from(len),
	}) == CommandResult::ReturnedTimeline(expected)
		&& world == before
}

#[quickcheck]
fn prop_apply_personal_timeline_expired(len: u16, revoked: bool) -> bool {
	// Mirrors ImplProofs.step-failed-access-no-valid-session and
	// extract-sid-read-personal-timeline.
	let mut world = timeline_world("alice", 1, true, true, true);
	if revoked {
		world.sessions.insert(2, SessionStatus::Revoked);
	}
	let before = world.clone();
	world.apply(Command::ReadPersonalTimeline {
		sid: 2,
		len: u64::from(len),
	}) == CommandResult::Expired
		&& world == before
}

#[quickcheck]
fn prop_apply_global_timeline_anonymous(len: u16) -> bool {
	// Mirrors ImplProofs.step-public-global-timeline.
	let mut world = timeline_world("alice", 1, true, true, true);
	let expected: Vec<u64> = world
		.newest_first
		.iter()
		.copied()
		.filter(|pid| spec_is_post_public(&world, *pid))
		.take(usize::from(len))
		.collect();
	let before = world.clone();
	world.apply(Command::ReadGlobalTimeline {
		sid: None,
		len: u64::from(len),
	}) == CommandResult::ReturnedTimeline(expected)
		&& world == before
}

#[quickcheck]
fn prop_apply_global_timeline_authenticated(
	follow_a: bool,
	follow_b: bool,
	self_follow: bool,
	len: u16,
) -> bool {
	// Mirrors ImplProofs.step-private-global-timeline.
	let mut world = timeline_world("alice", 1, follow_a, follow_b, self_follow);
	let expected: Vec<u64> = world
		.newest_first
		.iter()
		.copied()
		.filter(|pid| spec_can_read_post(&world, 1, *pid))
		.take(usize::from(len))
		.collect();
	let before = world.clone();
	world.apply(Command::ReadGlobalTimeline {
		sid: Some(1),
		len: u64::from(len),
	}) == CommandResult::ReturnedTimeline(expected)
		&& world == before
}

#[quickcheck]
fn prop_apply_global_timeline_expired(len: u16, revoked: bool) -> bool {
	// Mirrors ImplProofs.step-failed-access-no-valid-session and
	// extract-sid-read-global-timeline.
	let mut world = timeline_world("alice", 1, true, true, true);
	if revoked {
		world.sessions.insert(2, SessionStatus::Revoked);
	}
	let before = world.clone();
	world.apply(Command::ReadGlobalTimeline {
		sid: Some(2),
		len: u64::from(len),
	}) == CommandResult::Expired
		&& world == before
}

#[quickcheck]
fn prop_apply_follow_success(
	username: String,
	followee: String,
	edges: Vec<(String, String)>,
) -> bool {
	// Mirrors ImplProofs.step-follow-success, add-follower-self,
	// add-follower-preserves-x and add-follower-preserves-y.
	let mut world = World::default();
	world.accounts.insert(username.clone(), account(true));
	world
		.sessions
		.insert(1, SessionStatus::Active(username.clone()));
	world.follows = edges.into_iter().collect();
	let before = world.clone();
	let result = world.apply(Command::Follow {
		sid: 1,
		followee: followee.clone(),
	});
	if result != CommandResult::Success {
		return false;
	}
	let mut expected = before.follows.clone();
	expected.insert((username, followee.clone()));
	let first = world.clone();
	let second = world.apply(Command::Follow { sid: 1, followee });
	world.follows == expected
		&& world.accounts == before.accounts
		&& world.sessions == before.sessions
		&& world.posts == before.posts
		&& world.newest_first == before.newest_first
		&& second == CommandResult::Success
		&& world == first
}

#[quickcheck]
fn prop_apply_follow_expired(
	username: String,
	followee: String,
	flag: bool,
	revoked: bool,
) -> bool {
	// Mirrors ImplProofs.step-failed-access-no-valid-session and
	// extract-sid-follow.
	let mut world = World::default();
	world.accounts.insert(username, account(flag));
	if revoked {
		world.sessions.insert(1, SessionStatus::Revoked);
	}
	let before = world.clone();
	world.apply(Command::Follow { sid: 1, followee }) == CommandResult::Expired && world == before
}

#[quickcheck]
fn prop_apply_unfollow_success(
	username: String,
	followee: String,
	edges: Vec<(String, String)>,
) -> bool {
	// Mirrors ImplProofs.step-unfollow-success, remove-follower-self,
	// remove-follower-preserves-x and remove-follower-preserves-y.
	let mut world = World::default();
	world.accounts.insert(username.clone(), account(true));
	world
		.sessions
		.insert(1, SessionStatus::Active(username.clone()));
	world.follows = edges.into_iter().collect();
	let before = world.clone();
	let result = world.apply(Command::Unfollow {
		sid: 1,
		followee: followee.clone(),
	});
	if result != CommandResult::Success {
		return false;
	}
	let mut expected = before.follows.clone();
	expected.remove(&(username, followee.clone()));
	let first = world.clone();
	let second = world.apply(Command::Unfollow { sid: 1, followee });
	world.follows == expected
		&& world.accounts == before.accounts
		&& world.sessions == before.sessions
		&& world.posts == before.posts
		&& world.newest_first == before.newest_first
		&& second == CommandResult::Success
		&& world == first
}

#[quickcheck]
fn prop_apply_unfollow_expired(
	username: String,
	followee: String,
	flag: bool,
	revoked: bool,
) -> bool {
	// Mirrors ImplProofs.step-failed-access-no-valid-session and
	// extract-sid-unfollow.
	let mut world = World::default();
	world.accounts.insert(username, account(flag));
	if revoked {
		world.sessions.insert(1, SessionStatus::Revoked);
	}
	let before = world.clone();
	world.apply(Command::Unfollow { sid: 1, followee }) == CommandResult::Expired && world == before
}

#[quickcheck]
fn prop_apply_like_success(
	username: String,
	author: String,
	private_post: bool,
	likes: Vec<String>,
) -> bool {
	// Mirrors ImplProofs.step-like-success, step-like-unchanged,
	// like-list-member, like-list-preserves-other, like-list-idempotent
	// and like-list-no-duplicates.
	let likes = dedup(likes);
	let mut world = World::default();
	world.accounts.insert(username.clone(), account(true));
	world
		.sessions
		.insert(1, SessionStatus::Active(username.clone()));
	let post = post_with(
		author.clone(),
		"body".to_owned(),
		if private_post {
			Visibility::FollowersOnly
		} else {
			Visibility::Everyone
		},
		PostStatus::Live,
		likes.clone(),
		vec![2],
		Some(9),
	);
	world.posts.insert(1, post.clone());
	world.posts.insert(
		2,
		post_with(
			other_name(&username),
			"child".to_owned(),
			Visibility::Everyone,
			PostStatus::Live,
			Vec::new(),
			Vec::new(),
			Some(1),
		),
	);
	world.posts.insert(
		9,
		arbitrary_post(true, other_name(&username), "parent".to_owned()),
	);
	world.newest_first.extend([1, 2, 9]);
	world.follows.insert((username.clone(), author));
	let before = world.clone();
	let result = world.apply(Command::Like { sid: 1, pid: 1 });
	if result != CommandResult::Success {
		return false;
	}
	let Some(after_post) = world.post_at(1).cloned() else {
		return false;
	};
	let expected_likes = like_list(&likes, &username);
	let unique_count = after_post.likes.iter().collect::<BTreeSet<_>>().len();
	let first = world.clone();
	let second = world.apply(Command::Like { sid: 1, pid: 1 });
	after_post.likes == expected_likes
		&& unique_count == after_post.likes.len()
		&& after_post.author == post.author
		&& after_post.text == post.text
		&& after_post.visibility == post.visibility
		&& after_post.status == post.status
		&& after_post.replies == post.replies
		&& after_post.parent == post.parent
		&& world.posts.get(&2) == before.posts.get(&2)
		&& world.posts.get(&9) == before.posts.get(&9)
		&& world.posts.len() == before.posts.len()
		&& world.accounts == before.accounts
		&& world.sessions == before.sessions
		&& world.follows == before.follows
		&& world.newest_first == before.newest_first
		&& second == CommandResult::Success
		&& world == first
}

#[quickcheck]
fn prop_apply_like_denied(username: String, mode: u8, text: String) -> bool {
	// Mirrors ImplProofs.step-like-denied.
	let mut world = World::default();
	world.accounts.insert(username.clone(), account(true));
	world
		.sessions
		.insert(1, SessionStatus::Active(username.clone()));
	match mode % 3 {
		0 => {}
		1 => {
			let mut post = arbitrary_post(true, other_name(&username), text);
			post.status = PostStatus::Deleted;
			world.posts.insert(1, post);
			world.newest_first.push(1);
		}
		_ => {
			let post = arbitrary_post(false, other_name(&username), text);
			world.posts.insert(1, post);
			world.newest_first.push(1);
		}
	}
	let before = world.clone();
	world.apply(Command::Like { sid: 1, pid: 1 }) == CommandResult::Denied && world == before
}

#[quickcheck]
fn prop_apply_like_expired(text: String, revoked: bool) -> bool {
	// Mirrors ImplProofs.step-failed-access-no-valid-session and
	// extract-sid-like.
	let mut world = World::default();
	world.accounts.insert("author".to_owned(), account(true));
	if revoked {
		world.sessions.insert(1, SessionStatus::Revoked);
	}
	world
		.posts
		.insert(1, arbitrary_post(true, "author".to_owned(), text));
	world.newest_first.push(1);
	let before = world.clone();
	world.apply(Command::Like { sid: 1, pid: 1 }) == CommandResult::Expired && world == before
}

#[quickcheck]
fn prop_apply_unlike_success(
	username: String,
	author: String,
	private_post: bool,
	likes: Vec<String>,
) -> bool {
	// Mirrors ImplProofs.step-unlike-success, step-unlike-unchanged,
	// unlike-list-not-member, unlike-list-preserves-other,
	// unlike-list-idempotent and unlike-list-no-duplicates.
	let likes = dedup(likes);
	let mut world = World::default();
	world.accounts.insert(username.clone(), account(true));
	world
		.sessions
		.insert(1, SessionStatus::Active(username.clone()));
	let post = post_with(
		author.clone(),
		"body".to_owned(),
		if private_post {
			Visibility::FollowersOnly
		} else {
			Visibility::Everyone
		},
		PostStatus::Live,
		likes.clone(),
		vec![2],
		Some(9),
	);
	world.posts.insert(1, post.clone());
	world.posts.insert(
		2,
		post_with(
			other_name(&username),
			"child".to_owned(),
			Visibility::Everyone,
			PostStatus::Live,
			Vec::new(),
			Vec::new(),
			Some(1),
		),
	);
	world.posts.insert(
		9,
		arbitrary_post(true, other_name(&username), "parent".to_owned()),
	);
	world.newest_first.extend([1, 2, 9]);
	world.follows.insert((username.clone(), author));
	let before = world.clone();
	let result = world.apply(Command::Unlike { sid: 1, pid: 1 });
	if result != CommandResult::Success {
		return false;
	}
	let Some(after_post) = world.post_at(1).cloned() else {
		return false;
	};
	let expected_likes = unlike_list(&likes, &username);
	let unique_count = after_post.likes.iter().collect::<BTreeSet<_>>().len();
	let first = world.clone();
	let second = world.apply(Command::Unlike { sid: 1, pid: 1 });
	after_post.likes == expected_likes
		&& unique_count == after_post.likes.len()
		&& after_post.author == post.author
		&& after_post.text == post.text
		&& after_post.visibility == post.visibility
		&& after_post.status == post.status
		&& after_post.replies == post.replies
		&& after_post.parent == post.parent
		&& world.posts.get(&2) == before.posts.get(&2)
		&& world.posts.get(&9) == before.posts.get(&9)
		&& world.posts.len() == before.posts.len()
		&& world.accounts == before.accounts
		&& world.sessions == before.sessions
		&& world.follows == before.follows
		&& world.newest_first == before.newest_first
		&& second == CommandResult::Success
		&& world == first
}

#[quickcheck]
fn prop_apply_unlike_denied(username: String, mode: u8, text: String) -> bool {
	// Mirrors ImplProofs.step-unlike-denied.
	let mut world = World::default();
	world.accounts.insert(username.clone(), account(true));
	world
		.sessions
		.insert(1, SessionStatus::Active(username.clone()));
	match mode % 3 {
		0 => {}
		1 => {
			let mut post = arbitrary_post(true, other_name(&username), text);
			post.status = PostStatus::Deleted;
			world.posts.insert(1, post);
			world.newest_first.push(1);
		}
		_ => {
			let post = arbitrary_post(false, other_name(&username), text);
			world.posts.insert(1, post);
			world.newest_first.push(1);
		}
	}
	let before = world.clone();
	world.apply(Command::Unlike { sid: 1, pid: 1 }) == CommandResult::Denied && world == before
}

#[quickcheck]
fn prop_apply_unlike_expired(text: String, revoked: bool) -> bool {
	// Mirrors ImplProofs.step-failed-access-no-valid-session and
	// extract-sid-unlike.
	let mut world = World::default();
	world.accounts.insert("author".to_owned(), account(true));
	if revoked {
		world.sessions.insert(1, SessionStatus::Revoked);
	}
	world
		.posts
		.insert(1, arbitrary_post(true, "author".to_owned(), text));
	world.newest_first.push(1);
	let before = world.clone();
	world.apply(Command::Unlike { sid: 1, pid: 1 }) == CommandResult::Expired && world == before
}

#[quickcheck]
fn prop_apply_time_passes(username: String, flag: bool) -> bool {
	// Mirrors ImplProofs.step-time-passes-revokes,
	// step-time-passes-unchanged, time-passes-active, time-passes-unused
	// and time-passes-revoked.  (The spec's "everything else unchanged"
	// clause is an implication chain rather than a conjunction.)
	let mut world = World::default();
	world.accounts.insert(username.clone(), account(flag));
	world.accounts.insert(other_name(&username), account(!flag));
	world
		.sessions
		.insert(1, SessionStatus::Active(username.clone()));
	world
		.sessions
		.insert(2, SessionStatus::Active(other_name(&username)));
	world.sessions.insert(3, SessionStatus::Revoked);
	world.posts.insert(
		1,
		arbitrary_post(flag, other_name(&username), "body".to_owned()),
	);
	world
		.follows
		.insert((username.clone(), other_name(&username)));
	world.newest_first.push(1);
	let before = world.clone();
	let result = world.apply(Command::TimePasses);
	if result != CommandResult::Success {
		return false;
	}
	let first = world.clone();
	let second = world.apply(Command::TimePasses);
	let mut expected_sessions = before.sessions.clone();
	expected_sessions.insert(1, SessionStatus::Revoked);
	expected_sessions.insert(2, SessionStatus::Revoked);
	world.session_at(1) == SessionStatus::Revoked
		&& world.session_at(2) == SessionStatus::Revoked
		&& world.session_at(3) == SessionStatus::Revoked
		&& world.session_at(4) == SessionStatus::Unused
		&& world.sessions == expected_sessions
		&& world.accounts == before.accounts
		&& world.posts == before.posts
		&& world.follows == before.follows
		&& world.newest_first == before.newest_first
		&& second == CommandResult::Success
		&& world == first
}
