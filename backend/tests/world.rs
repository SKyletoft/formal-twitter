//! QuickCheck properties for the [`World`] accessors of
//! `formal_twitter::world`, which read the `World` record of
//! `spec/Twitter.agda` back off the stored tables.
//!
//! Every property generates a dataset, stores it, and compares what the
//! accessors answer against the dataset's model. Each property names the
//! proof it checks in `backend/ImplProofs.agda`.
//!
//! The model numbers rows from zero: post `i` is stored with id `i`, session
//! `i` with id `i`, so the accessors' ids are the model's positions and
//! `used-post-ids` is `0 .. n`. That matches the spec's `List PostId` /
//! `List SessionId` view of the store, where only membership matters.

use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};

use diesel::prelude::*;
use diesel::sql_query;
use diesel::sql_types::{Integer, Text};
use diesel::sqlite::SqliteConnection;
use quickcheck::Arbitrary;
use quickcheck::Gen;
use quickcheck::quickcheck;

use formal_twitter::db::connect;
use formal_twitter::schema::{accounts, posts, sessions};
use formal_twitter::world::{Account, Post, PostStatus, SessionStatus, Visibility, World};

/// A database file that removes itself (and its WAL sidecars) on drop.
/// Integration tests are separate crates and cannot see the crate's
/// `#[cfg(test)]` `testutil::TempDb`, so this is a deliberate copy.
struct TempDb {
	path: PathBuf,
}

impl TempDb {
	fn new(tag: &str) -> Self {
		static COUNTER: AtomicUsize = AtomicUsize::new(0);
		let n = COUNTER.fetch_add(1, Ordering::SeqCst);
		let path = std::env::temp_dir().join(format!(
			"formal-twitter-world-qc-{tag}-{}-{n}.sqlite3",
			std::process::id()
		));
		let _ = std::fs::remove_file(&path);
		Self { path }
	}
}

impl Drop for TempDb {
	fn drop(&mut self) {
		let _ = std::fs::remove_file(&self.path);
		let _ = std::fs::remove_file(with_suffix(&self.path, "-wal"));
		let _ = std::fs::remove_file(with_suffix(&self.path, "-shm"));
	}
}

fn with_suffix(path: &Path, suffix: &str) -> PathBuf {
	let mut s = path.as_os_str().to_os_string();
	s.push(suffix);
	PathBuf::from(s)
}

fn visibility(n: i32) -> Visibility {
	if n == 0 {
		Visibility::Everyone
	} else {
		Visibility::FollowersOnly
	}
}

fn status(n: i32) -> PostStatus {
	if n == 0 {
		PostStatus::Live
	} else {
		PostStatus::Deleted
	}
}

#[derive(Clone, Debug)]
struct PostSpec {
	author: usize,
	text: String,
	visibility: i32,
	status: i32,
	parent: Option<usize>,
}

/// A generated store: accounts, posts (a parent is always an earlier post),
/// sessions, follow edges, timeline entries and likes. Follow edges, timeline
/// entries and likes may repeat — the primary keys collapse them, like
/// `add-follower`, `no-duplicate-posts`, and `no-duplicate-likes`.
#[derive(Clone, Debug)]
struct WorldModel {
	accounts: Vec<(String, String, i32)>,
	posts: Vec<PostSpec>,
	sessions: Vec<(usize, i32)>,
	follows: Vec<(usize, usize)>,
	timelines: Vec<usize>,
	likes: Vec<(usize, usize)>,
}

impl Arbitrary for WorldModel {
	fn arbitrary(g: &mut Gen) -> Self {
		let n_accounts = 1 + usize::arbitrary(g) % 4;
		let accounts = (0..n_accounts)
			.map(|i| {
				(
					format!("user{i}"),
					format!("pass{i}"),
					i64::arbitrary(g).rem_euclid(2) as i32,
				)
			})
			.collect();
		let n_posts = usize::arbitrary(g) % 5;
		let posts = (0..n_posts)
			.map(|i| {
				let parent = if i > 0 && bool::arbitrary(g) {
					Some(usize::arbitrary(g) % i)
				} else {
					None
				};
				PostSpec {
					author: usize::arbitrary(g) % n_accounts,
					text: format!("post-{i}"),
					visibility: i64::arbitrary(g).rem_euclid(2) as i32,
					status: i64::arbitrary(g).rem_euclid(2) as i32,
					parent,
				}
			})
			.collect();
		let sessions = (0..usize::arbitrary(g) % 4)
			.map(|_| {
				(
					usize::arbitrary(g) % n_accounts,
					i64::arbitrary(g).rem_euclid(2) as i32,
				)
			})
			.collect();
		let follows = (0..usize::arbitrary(g) % 5)
			.map(|_| {
				(
					usize::arbitrary(g) % n_accounts,
					usize::arbitrary(g) % n_accounts,
				)
			})
			.collect();
		// Newest first: the generator emits the timeline in the order the
		// accessor must read it back.
		let timelines = if n_posts == 0 {
			Vec::new()
		} else {
			(0..usize::arbitrary(g) % (n_posts + 1))
				.map(|_| usize::arbitrary(g) % n_posts)
				.collect()
		};
		// Likes reference (post position, account position); duplicates are
		// allowed and collapse on the `(post_id, username)` primary key.
		let likes = if n_posts == 0 {
			Vec::new()
		} else {
			(0..usize::arbitrary(g) % (n_posts + 1))
				.map(|_| {
					(
						usize::arbitrary(g) % n_posts,
						usize::arbitrary(g) % n_accounts,
					)
				})
				.collect()
		};
		WorldModel {
			accounts,
			posts,
			sessions,
			follows,
			timelines,
			likes,
		}
	}
}

/// Store the model. Posts and sessions get the id of their position, follow
/// edges collapse on their key (`add-follower`), and timeline entries carry a
/// strictly decreasing `seq` so that reading `timelines` by `seq` descending
/// reproduces the generated order.
fn store(conn: &mut SqliteConnection, ds: &WorldModel) {
	for (username, password, vis) in &ds.accounts {
		diesel::insert_into(accounts::table)
			.values((
				accounts::username.eq(username),
				accounts::password.eq(password),
				accounts::default_visibility.eq(*vis),
			))
			.execute(conn)
			.expect("the model only stores valid accounts");
	}
	for (i, p) in ds.posts.iter().enumerate() {
		diesel::insert_into(posts::table)
			.values((
				posts::id.eq(i as i32),
				posts::author.eq(&ds.accounts[p.author].0),
				posts::text.eq(&p.text),
				posts::visibility.eq(p.visibility),
				posts::status.eq(p.status),
				posts::parent.eq(p.parent.map(|j| j as i32)),
			))
			.execute(conn)
			.expect("the model only stores valid posts");
	}
	for (i, (owner, revoked)) in ds.sessions.iter().enumerate() {
		diesel::insert_into(sessions::table)
			.values((
				sessions::id.eq(i as i32),
				sessions::username.eq(&ds.accounts[*owner].0),
				sessions::revoked.eq(*revoked),
			))
			.execute(conn)
			.expect("the model only stores valid sessions");
	}
	for (f, e) in &ds.follows {
		sql_query("INSERT OR IGNORE INTO follows (follower, followee) VALUES (?, ?)")
			.bind::<Text, _>(&ds.accounts[*f].0)
			.bind::<Text, _>(&ds.accounts[*e].0)
			.execute(conn)
			.expect("the model only stores valid edges");
	}
	let last = ds.timelines.len().saturating_sub(1);
	for (i, t) in ds.timelines.iter().enumerate() {
		sql_query("INSERT OR IGNORE INTO timelines (post_id, seq) VALUES (?, ?)")
			.bind::<Integer, _>(*t as i32)
			.bind::<Integer, _>((last - i) as i32)
			.execute(conn)
			.expect("the model only stores valid timeline entries");
	}
	for (post, account) in &ds.likes {
		sql_query("INSERT OR IGNORE INTO likes (post_id, username) VALUES (?, ?)")
			.bind::<Integer, _>(*post as i32)
			.bind::<Text, _>(&ds.accounts[*account].0)
			.execute(conn)
			.expect("the model only stores valid likes");
	}
}

/// The post the model says `post-at i` must return, replies and likes
/// included — replies newest first (the order `successful-reply` builds them
/// in), likes ascending by username (the order the accessor reads them
/// back in, duplicates collapsed).
fn model_post(ds: &WorldModel, i: usize) -> Post {
	let p = &ds.posts[i];
	let likers: std::collections::BTreeSet<String> = ds
		.likes
		.iter()
		.filter(|(post, _)| *post == i)
		.map(|(_, account)| ds.accounts[*account].0.clone())
		.collect();
	Post {
		author: ds.accounts[p.author].0.clone(),
		text: p.text.clone(),
		visibility: visibility(p.visibility),
		status: status(p.status),
		likes: likers.into_iter().collect(),
		replies: ds
			.posts
			.iter()
			.enumerate()
			.filter(|(_, q)| q.parent == Some(i))
			.map(|(j, _)| j as i32)
			.collect::<Vec<i32>>()
			.into_iter()
			.rev()
			.collect(),
		parent: p.parent.map(|j| j as i32),
	}
}

/// First occurrences only: what the primary keys of `follows` and `timelines`
/// keep.
fn distinct<T: Ord + Clone>(xs: &[T]) -> Vec<T> {
	let mut seen = std::collections::BTreeSet::new();
	xs.iter()
		.filter(|x| seen.insert((*x).clone()))
		.cloned()
		.collect()
}

// ---------------------------------------------------------------------------
// Properties (each has a matching proof in ImplProofs.agda)
// ---------------------------------------------------------------------------

quickcheck! {
	/// `account-at` answers `some` exactly for the registered usernames, with
	/// the stored password and default visibility.
	/// Proof: `s-account-at-iff-row` in ImplProofs.agda.
	fn prop_account_at_matches_the_model(ds: WorldModel) -> bool {
		let db = TempDb::new("account");
		let mut conn = connect(&db.path).unwrap();
		store(&mut conn, &ds);
		let mut world = World::new(&mut conn);
		for (username, password, vis) in &ds.accounts {
			if world.account_at(username)
				!= Some(Account {
					password: password.clone(),
					default_visibility: visibility(*vis),
				})
			{
				return false;
			}
		}
		world.account_at("nobody").is_none()
	}

	/// `session-at` answers `active user` or `revoked` exactly for the stored
	/// session rows, and `unused` for every id without one.
	/// Proof: `s-session-at-iff-row` in ImplProofs.agda.
	fn prop_session_at_matches_the_model(ds: WorldModel) -> bool {
		let db = TempDb::new("session");
		let mut conn = connect(&db.path).unwrap();
		store(&mut conn, &ds);
		let mut world = World::new(&mut conn);
		for (i, (owner, revoked)) in ds.sessions.iter().enumerate() {
			let expected = if *revoked == 0 {
				SessionStatus::Active(ds.accounts[*owner].0.clone())
			} else {
				SessionStatus::Revoked
			};
			if world.session_at(i as i32) != expected {
				return false;
			}
		}
		(0..ds.sessions.len() as i32 + 3)
			.all(|id| world.session_at(id) == SessionStatus::Unused
				|| id < ds.sessions.len() as i32)
	}

	/// An `active user` session is owned by a registered account: the owner
	/// is one `account-at` answers for (`only-valid-sessions`).
	/// Proof: `s-only-valid-sessions` in ImplProofs.agda.
	fn prop_active_sessions_have_registered_accounts(ds: WorldModel) -> bool {
		let db = TempDb::new("session-owner");
		let mut conn = connect(&db.path).unwrap();
		store(&mut conn, &ds);
		let mut world = World::new(&mut conn);
		(0..ds.sessions.len() as i32).all(|sid| match world.session_at(sid) {
			SessionStatus::Active(username) => world.account_at(&username).is_some(),
			_ => true,
		})
	}

	/// `post-at` answers `some` exactly for the stored posts, with the stored
	/// fields; a deleted post is still present, as `delete-post` keeps it.
	/// Proof: `s-post-at-iff-row` in ImplProofs.agda.
	fn prop_post_at_matches_the_model(ds: WorldModel) -> bool {
		let db = TempDb::new("post");
		let mut conn = connect(&db.path).unwrap();
		store(&mut conn, &ds);
		let mut world = World::new(&mut conn);
		for i in 0..ds.posts.len() {
			if world.post_at(i as i32) != Some(model_post(&ds, i)) {
				return false;
			}
		}
		(0..ds.posts.len() as i32 + 3)
			.all(|id| world.post_at(id).is_none() || id < ds.posts.len() as i32)
	}

	/// `Post.replies` lists exactly the children of a post: every listed
	/// reply is a stored child that answers to the queried post and is not the
	/// post itself (soundness), every stored child is listed (completeness),
	/// and the list is newest first (descending id, the order
	/// `successful-reply` builds) without duplicates (`no-duplicate-replies`).
	/// Proof: `s-replies-desc-valid`, `s-replies-desc-complete` and
	/// `s-replies-desc-ordered` in ImplProofs.agda.
	fn prop_post_at_lists_its_replies(ds: WorldModel) -> bool {
		let db = TempDb::new("replies");
		let mut conn = connect(&db.path).unwrap();
		store(&mut conn, &ds);
		let mut world = World::new(&mut conn);
		for i in 0..ds.posts.len() {
			let Some(replies) = world.post_at(i as i32).map(|p| p.replies) else {
				return false;
			};
			let children: Vec<usize> = ds
				.posts
				.iter()
				.enumerate()
				.filter(|(_, q)| q.parent == Some(i))
				.map(|(j, _)| j)
				.collect();
			// Soundness: every reply is a stored child of `i`, not `i` itself.
			let sound = replies.iter().all(|r| {
				(0..ds.posts.len() as i32).contains(r)
					&& children.contains(&(*r as usize))
					&& *r as usize != i
			});
			// Completeness: every stored child is listed.
			let complete = children.iter().all(|j| replies.contains(&(*j as i32)));
			// Newest first: descending id order ...
			let mut sorted = replies.clone();
			sorted.sort_unstable();
			sorted.reverse();
			let ordered = sorted == replies;
			// ... and no duplicates (`no-duplicate-replies`).
			let mut deduped = sorted;
			let n = deduped.len();
			deduped.dedup();
			let unique = deduped.len() == n;
			if !sound || !complete || !ordered || !unique {
				return false;
			}
		}
		true
	}

	/// `Post.likes` lists exactly the likers of a post: every listed username
	/// has a stored like row (soundness), every stored row's username is
	/// listed (completeness), the list has no duplicates
	/// (`no-duplicate-likes`), and it is ascending by username — the
	/// accessor's deterministic total order. The Agda model is order-free
	/// (the spec's `uniq` is), so the proofs state the membership equivalence
	/// and the uniqueness; the ordering clause pins the accessor's
	/// `ORDER BY username ASC`.
	/// Proof: `s-likes-∈-iff-row` and `s-no-duplicate-likes` in
	/// ImplProofs.agda.
	fn prop_likes_match_the_model(ds: WorldModel) -> bool {
		let db = TempDb::new("likes");
		let mut conn = connect(&db.path).unwrap();
		store(&mut conn, &ds);
		let mut world = World::new(&mut conn);
		for i in 0..ds.posts.len() {
			let Some(likes) = world.post_at(i as i32).map(|p| p.likes) else {
				return false;
			};
			let likers: Vec<String> = ds
				.likes
				.iter()
				.filter(|(post, _)| *post == i)
				.map(|(_, account)| ds.accounts[*account].0.clone())
				.collect();
			// Soundness: every listed username liked the post.
			let sound = likes.iter().all(|u| likers.contains(u));
			// Completeness: every stored like is listed.
			let complete = likers.iter().all(|u| likes.contains(u));
			// No duplicates (`no-duplicate-likes`).
			let mut sorted = likes.clone();
			sorted.sort_unstable();
			let n = sorted.len();
			sorted.dedup();
			let unique = sorted.len() == n;
			// Ascending by username: the accessor's total order.
			let mut asc = likes.clone();
			asc.sort_unstable();
			let ordered = asc == likes;
			if !sound || !complete || !unique || !ordered {
				return false;
			}
		}
		// `World::likes` agrees with `post-at`'s `likes` field, and an unused
		// id has no post and no likes.
		let agree = (0..ds.posts.len() as i32)
			.all(|pid| world.post_at(pid).map(|p| p.likes) == Some(world.likes(pid)));
		let unused = (0..3).all(|k| {
			world.likes(ds.posts.len() as i32 + k).is_empty()
		});
		agree && unused
	}

	/// `follows` holds exactly for the stored edges: duplicate follow commands
	/// collapse, because the relation is a set.
	/// Proof: `s-follows-iff-edge` in ImplProofs.agda.
	fn prop_follows_matches_the_stored_edges(ds: WorldModel) -> bool {
		let db = TempDb::new("follows");
		let mut conn = connect(&db.path).unwrap();
		store(&mut conn, &ds);
		let mut world = World::new(&mut conn);
		let edges: std::collections::BTreeSet<(String, String)> = distinct(&ds.follows)
			.into_iter()
			.map(|(f, e)| {
				(
					ds.accounts[f].0.clone(),
					ds.accounts[e].0.clone(),
				)
			})
			.collect();
		for (f, e) in &ds.follows {
			if world.follows(&ds.accounts[*f].0, &ds.accounts[*e].0) {
				continue;
			} else {
				return false;
			}
		}
		let mut universe: Vec<(String, String)> = ds
			.accounts
			.iter()
			.flat_map(|(a, _, _)| {
				ds.accounts
					.iter()
					.map(move |(b, _, _)| (a.clone(), b.clone()))
					.collect::<Vec<(String, String)>>()
			})
			.collect();
		universe.sort();
		universe.dedup();
		universe
			.into_iter()
			.all(|(f, e)| world.follows(&f, &e) == edges.contains(&(f, e)))
	}

	/// `newest-first` reads the timeline back newest first and lists every
	/// post at most once (`no-duplicate-posts`).
	/// Proof: `s-newest-first-uniq` in ImplProofs.agda.
	fn prop_newest_first_is_unique_and_ordered(ds: WorldModel) -> bool {
		let db = TempDb::new("newest-first");
		let mut conn = connect(&db.path).unwrap();
		store(&mut conn, &ds);
		let mut world = World::new(&mut conn);
		let expected: Vec<i32> = distinct(&ds.timelines)
			.into_iter()
			.map(|t| t as i32)
			.collect();
		let newest = world.newest_first();
		let mut sorted = newest.clone();
		sorted.sort_unstable();
		let unique = sorted.len() == newest.len();
		newest == expected && unique
	}

	/// Every post on the timeline is a stored post, so `post-at` answers
	/// something for it (`only-valid-posts`).
	/// Proof: `s-only-valid-posts` in ImplProofs.agda.
	fn prop_newest_first_posts_exist(ds: WorldModel) -> bool {
		let db = TempDb::new("newest-first-exists");
		let mut conn = connect(&db.path).unwrap();
		store(&mut conn, &ds);
		let mut world = World::new(&mut conn);
		let newest = world.newest_first();
		newest.iter().all(|pid| world.post_at(*pid).is_some())
	}

	/// `used-post-ids` and `used-session-ids` are exactly the stored rows, in
	/// id order and without gaps.
	/// Proof: `s-used-ids-are-the-rows` in ImplProofs.agda.
	fn prop_used_ids_are_exactly_the_rows(ds: WorldModel) -> bool {
		let db = TempDb::new("used-ids");
		let mut conn = connect(&db.path).unwrap();
		store(&mut conn, &ds);
		let mut world = World::new(&mut conn);
		let pids: Vec<i32> = (0..ds.posts.len() as i32).collect();
		let sids: Vec<i32> = (0..ds.sessions.len() as i32).collect();
		world.used_post_ids() == pids && world.used_session_ids() == sids
	}

	/// `only-used-pids` and `only-used-sids`: an id is used exactly when its
	/// accessor answers something other than `nothing`/`unused`.
	/// Proof: `s-only-used-pids` and `s-only-used-sids` in ImplProofs.agda.
	fn prop_only_used_pids_and_sids(ds: WorldModel) -> bool {
		let db = TempDb::new("only-used");
		let mut conn = connect(&db.path).unwrap();
		store(&mut conn, &ds);
		let mut world = World::new(&mut conn);
		let pids = world.used_post_ids();
		let sids = world.used_session_ids();
		let limit = ds.posts.len().max(ds.sessions.len()) as i32 + 2;
		(0..limit).all(|id| {
			world.post_at(id).is_some() == pids.contains(&id)
				&& (world.session_at(id) != SessionStatus::Unused) == sids.contains(&id)
		})
	}
}
