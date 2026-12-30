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
		true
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
		true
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
		true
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
		true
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
fn prop_follows_post_author_absent(user: String, pid: u64) -> bool {
	// Mirrors ImplProofs.follows-post-author-absent.
	let world = World::default();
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
	if user != other { after == before } else { true }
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
	if user != other { after == before } else { true }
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
	// Mirrors ImplProofs.active-session-with-account-is-valid,
	// valid-session-has-active-session and valid-session-has-account.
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
	let mut post = arbitrary_post(true, author, text);
	post.visibility = Visibility::FollowersOnly;
	world.posts.insert(pid, post);
	world.follows.remove(&(username.clone(), username));
	!world.can_read_post(sid, pid)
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
