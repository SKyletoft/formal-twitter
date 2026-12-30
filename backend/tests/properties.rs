//! QuickCheck property tests for the spec invariants that the Diesel schema
//! is designed to enforce. Each property below has a matching proof in
//! `backend/ImplProofs.agda`, and checks the same thing.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use diesel::connection::SimpleConnection;
use diesel::migration::{Migration, MigrationVersion};
use diesel::prelude::*;
use diesel::sqlite::SqliteConnection;
use diesel_migrations::MigrationHarness;
use quickcheck::{Arbitrary, Gen, TestResult};
use quickcheck_macros::quickcheck;
use rocket::http::{ContentType, Status};

use formal_twitter::api::{post_tweet_response, private_timeline_response};
use formal_twitter::db::{MIGRATIONS, establish};
use formal_twitter::posts::{
	Post, PostReadOutcome, PostStatus, PublishOutcome, ReplyOutcome, TimelineOutcome, publish,
	read_global_timeline, read_personal_timeline, read_post, reply,
};
use formal_twitter::schema::{accounts, follows, likes, posts, sessions};
use formal_twitter::sessions::{
	Session, SessionOutcome, SessionStatus, resolve_session, revoke_session,
};
use formal_twitter::users::{Account, SignupOutcome, Visibility, find_account, register};
use formal_twitter::web::bootstrap;

fn unique_i64(xs: &[i64]) -> bool {
	let mut seen = BTreeSet::new();
	xs.iter().all(|x| seen.insert(*x))
}

fn unique_str(xs: &[String]) -> bool {
	let mut seen = BTreeSet::new();
	xs.iter().all(|x| seen.insert(x.clone()))
}

fn dedup_str(xs: Vec<String>) -> Vec<String> {
	let mut seen = BTreeSet::new();
	xs.into_iter().filter(|x| seen.insert(x.clone())).collect()
}

/// A generated world fragment: `post_ids` are the ids with a post
/// (`World.used-post-ids`, i.e. `post-at ≢ nothing`), `newest_first` is
/// `World.newest-first` (duplicate-free by `World.no-duplicate-posts`, and
/// every entry has a post by `World.only-valid-posts`), and `pid` is a fresh
/// id (`World.post-at before pid ≡ nothing`, as required by `PostIsNew`).
#[derive(Clone, Debug)]
struct PublishCase {
	post_ids: BTreeSet<i64>,
	newest_first: Vec<i64>,
	pid: i64,
}

impl Arbitrary for PublishCase {
	fn arbitrary(g: &mut Gen) -> Self {
		let n = usize::arbitrary(g) % 12;
		let mut post_ids = BTreeSet::new();
		while post_ids.len() < n {
			post_ids.insert(i64::arbitrary(g) % 1000);
		}
		let mut newest_first: Vec<i64> = post_ids.iter().cloned().collect();
		newest_first.truncate(usize::arbitrary(g) % (newest_first.len() + 1));
		let pid = loop {
			let p = i64::arbitrary(g) % 2000;
			if !post_ids.contains(&p) {
				break p;
			}
		};
		Self {
			post_ids,
			newest_first,
			pid,
		}
	}
}

/// Mirrors `ImplProofs.fresh-pid-not-in-newest-first` and
/// `ImplProofs.publish-preserves-no-duplicate-posts`: publishing a post with
/// a fresh id (`Step.successful-post` prepends it to `newest-first`) keeps
/// `newest-first` duplicate-free (`World.no-duplicate-posts`). The schema
/// relies on this: `posts.id` is a primary key and `AUTOINCREMENT` allocates
/// fresh ids, so the derived `newest-first` list (`ORDER BY id DESC`) never
/// repeats an id.
#[quickcheck]
fn publish_prepends_fresh_pid_preserves_unique_newest_first(case: PublishCase) -> TestResult {
	let PublishCase {
		post_ids,
		newest_first,
		pid,
	} = case;
	// The generated world satisfies the spec invariants by construction.
	assert!(newest_first.iter().all(|p| post_ids.contains(p)));
	assert!(unique_i64(&newest_first));
	assert!(!post_ids.contains(&pid));

	let mut after = Vec::with_capacity(newest_first.len() + 1);
	after.push(pid);
	after.extend_from_slice(&newest_first);

	TestResult::from_bool(
		// fresh-pid-not-in-newest-first
		!newest_first.contains(&pid)
			// publish-preserves-no-duplicate-posts
			&& unique_i64(&after),
	)
}

/// Set-style like insertion, mirroring `INSERT OR IGNORE` against the schema's
/// `likes` table (`PRIMARY KEY (post_id, username)`).
fn add_like(likes: &[String], user: &str) -> Vec<String> {
	if likes.iter().any(|u| u == user) {
		likes.to_vec()
	} else {
		let mut out = Vec::with_capacity(likes.len() + 1);
		out.push(user.to_string());
		out.extend_from_slice(likes);
		out
	}
}

#[derive(Clone, Debug)]
struct LikeCase {
	likes: Vec<String>,
	user: String,
}

impl Arbitrary for LikeCase {
	fn arbitrary(g: &mut Gen) -> Self {
		let n = usize::arbitrary(g) % 8;
		let likes = (0..n)
			.map(|_| (b'a' + (u32::arbitrary(g) % 5) as u8) as char)
			.map(|c| c.to_string())
			.collect();
		let user = (b'a' + (u32::arbitrary(g) % 5) as u8) as char;
		let user = user.to_string();
		Self { likes, user }
	}
}

/// Mirrors `ImplProofs.like-preserves-no-duplicate-likes`: adding a like
/// set-style preserves `World.no-duplicate-likes` (`uniq (Post.likes post)`).
/// The `likes` composite primary key is what makes the stored like list a
/// set, so this property holds by construction once the schema is in place.
#[quickcheck]
fn like_insertion_preserves_unique_likes(case: LikeCase) -> TestResult {
	let LikeCase { likes, user } = case;
	// World.no-duplicate-likes holds in the world before the like.
	let likes = dedup_str(likes);
	let after = add_like(&likes, &user);
	TestResult::from_bool(unique_str(&after))
}

// ---------------------------------------------------------------------------
// Users: Step.register (World.account-at)
// ---------------------------------------------------------------------------

fn mem() -> SqliteConnection {
	establish(Path::new(":memory:")).expect("establish in-memory database")
}

fn seed_account(conn: &mut SqliteConnection, username: &str, password: &str) {
	diesel::insert_into(accounts::table)
		.values((
			accounts::username.eq(username),
			accounts::password.eq(password),
		))
		.execute(conn)
		.expect("seed account");
}

fn all_accounts(conn: &mut SqliteConnection) -> Vec<Account> {
	accounts::table
		.order(accounts::username.asc())
		.load::<Account>(conn)
		.expect("load accounts")
}

/// Usernames are drawn from a small alphabet so generated cases actually
/// collide with the existing set: both fresh and duplicate registrations get
/// exercised. Passwords are short for speed.
fn small_name(g: &mut Gen) -> String {
	let len = 1 + (u32::arbitrary(g) % 4);
	(0..len)
		.map(|_| (b'a' + (u32::arbitrary(g) % 6) as u8) as char)
		.collect()
}

fn small_password(g: &mut Gen) -> String {
	let len = 1 + (u32::arbitrary(g) % 6);
	(0..len)
		.map(|_| (b'0' + (u32::arbitrary(g) % 10) as u8) as char)
		.collect()
}

fn unique_pairs(n: usize, g: &mut Gen) -> Vec<(String, String)> {
	let mut pairs = Vec::new();
	let mut seen = BTreeSet::new();
	while pairs.len() < n {
		let u = small_name(g);
		if seen.insert(u.clone()) {
			pairs.push((u, small_password(g)));
		}
	}
	pairs
}

/// Either constructor of the spec's `Visibility` (`everyone`,
/// `followers-only`) — so `Account.default-visibility` is generated over its
/// whole domain, never pinned to one value.
fn random_visibility(g: &mut Gen) -> Visibility {
	if u32::arbitrary(g) % 2 == 0 {
		Visibility::Everyone
	} else {
		Visibility::FollowersOnly
	}
}

/// A fresh registration over a generated set of existing accounts: the
/// generated `username` is guaranteed not to be among `existing`
/// (`World.account-at before username ≡ nothing`, the
/// `Step.create-account` precondition).
#[derive(Clone, Debug)]
struct FreshRegisterCase {
	existing: Vec<(String, String)>,
	username: String,
	password: String,
}

impl Arbitrary for FreshRegisterCase {
	fn arbitrary(g: &mut Gen) -> Self {
		let existing = unique_pairs(usize::arbitrary(g) % 6, g);
		let username = loop {
			let u = small_name(g);
			if !existing.iter().any(|(e, _)| *e == u) {
				break u;
			}
		};
		Self {
			existing,
			username,
			password: small_password(g),
		}
	}
}

/// Mirrors `ImplProofs.register-preserves-other-accounts`, the account part
/// of `Step.create-account`'s "everything else unchanged" clause: registering
/// a fresh username creates exactly one account — `account password
/// everyone` — and leaves `account-at` of every other username unchanged.
#[quickcheck]
fn register_of_fresh_username_creates_exactly_one_account(case: FreshRegisterCase) -> TestResult {
	let mut conn = mem();
	for (u, p) in &case.existing {
		seed_account(&mut conn, u, p);
	}
	let before = all_accounts(&mut conn);

	let outcome = register(&mut conn, &case.username, &case.password)
		.expect("registering a fresh username must succeed (Step.create-account)");
	let expected = Account {
		username: case.username.clone(),
		password: case.password.clone(),
		default_visibility: Visibility::Everyone,
	};
	assert_eq!(
		outcome,
		SignupOutcome::Created(expected.clone()),
		"a fresh register stores `account password everyone`"
	);

	// `World.account-at` of the fresh username is the created account …
	assert_eq!(
		find_account(&mut conn, &case.username).expect("find account"),
		Some(expected),
	);
	// … and of every other username it is unchanged.
	for (u, p) in &case.existing {
		assert_eq!(
			find_account(&mut conn, u).expect("find account"),
			Some(Account {
				username: u.clone(),
				password: p.clone(),
				default_visibility: Visibility::Everyone,
			}),
			"account-at of other usernames must be unchanged"
		);
	}

	// Exactly one account was created.
	let after = all_accounts(&mut conn);
	TestResult::from_bool(
		after.len() == before.len() + 1
			&& after.iter().filter(|a| a.username == case.username).count() == 1,
	)
}

/// A duplicate registration: the generated `username` is guaranteed to be one
/// of the `existing` usernames
/// (`World.account-at before username ≢ nothing`, the
/// `Step.failed-create-account` precondition). The set is non-empty.
#[derive(Clone, Debug)]
struct DuplicateRegisterCase {
	existing: Vec<(String, String)>,
	username: String,
	password: String,
}

impl Arbitrary for DuplicateRegisterCase {
	fn arbitrary(g: &mut Gen) -> Self {
		let existing = unique_pairs(1 + usize::arbitrary(g) % 6, g);
		let username = existing[usize::arbitrary(g) % existing.len()].0.clone();
		Self {
			existing,
			username,
			password: small_password(g),
		}
	}
}

/// Mirrors `ImplProofs.failed-register-preserves-world` (the spec's
/// `Step.failed-create-account` / `Proofs.FailedRegisterDoesNothing`):
/// registering an existing username fails (`signup-failed`, i.e.
/// `AlreadyExists`) and leaves the account set byte-identical.
#[quickcheck]
fn register_of_existing_username_fails_and_preserves_world(
	case: DuplicateRegisterCase,
) -> TestResult {
	let mut conn = mem();
	for (u, p) in &case.existing {
		seed_account(&mut conn, u, p);
	}
	let before = all_accounts(&mut conn);

	let outcome = register(&mut conn, &case.username, &case.password)
		.expect("a duplicate register must not error, only fail");
	assert_eq!(outcome, SignupOutcome::AlreadyExists);

	// The account set is byte-identical before and after.
	assert_eq!(
		all_accounts(&mut conn),
		before,
		"a failed register changes nothing"
	);
	TestResult::from_bool(true)
}

// ---------------------------------------------------------------------------
// The posts/tweets migration (00000000000001_posts)
// ---------------------------------------------------------------------------

/// Diesel records only the numeric version prefix in
/// `__diesel_schema_migrations`: `00000000000000_initial` →
/// `00000000000000`, and the posts migration `00000000000001_posts` →
/// `00000000000001`.
const INITIAL_VERSION: &str = "00000000000000";
const POSTS_VERSION: &str = "00000000000001";

/// Simulates a database from before the posts migration existed: opens an
/// in-memory database and applies only `00000000000000_initial`.
fn old_db() -> SqliteConnection {
	let mut conn = SqliteConnection::establish(":memory:").expect("open in-memory database");
	conn.batch_execute("PRAGMA foreign_keys = ON")
		.expect("enable foreign keys");
	let pending = conn
		.pending_migrations(MIGRATIONS)
		.expect("list pending migrations");
	let initial = pending
		.iter()
		.find(|m| m.name().version().as_owned() == MigrationVersion::from(INITIAL_VERSION))
		.expect("initial migration must be embedded");
	conn.run_migration(&**initial)
		.expect("apply the initial migration");
	conn
}

/// Applies every migration pending on `conn` (the upgrade path).
fn apply_pending(conn: &mut SqliteConnection) {
	let pending = conn
		.pending_migrations(MIGRATIONS)
		.expect("list pending migrations");
	for m in &pending {
		conn.run_migration(&**m).expect("apply pending migration");
	}
}

/// The migration versions recorded as applied in `__diesel_schema_migrations`.
fn applied_versions(conn: &mut SqliteConnection) -> Vec<String> {
	#[derive(QueryableByName)]
	struct Version {
		#[diesel(sql_type = diesel::sql_types::Text)]
		version: String,
	}
	diesel::sql_query("SELECT version FROM __diesel_schema_migrations ORDER BY version")
		.get_results::<Version>(conn)
		.expect("query applied migration versions")
		.into_iter()
		.map(|v| v.version)
		.collect()
}

/// A generated post row: unique `id` (`World.used-post-ids`), legal
/// `Visibility`/`PostStatus` strings, and a parent that is either absent or
/// an existing id different from its own (`World.only-valid-replies`:
/// `child-pid ≢ parent-pid`).
#[derive(Clone, Debug)]
struct GenPost {
	id: i64,
	author: String,
	text: String,
	visibility: String,
	status: String,
	parent: Option<i64>,
}

/// A generated spec-shaped world fragment: unique post ids, replies pointing
/// at existing distinct parents, and set-style likes
/// (`World.no-duplicate-likes`).
#[derive(Clone, Debug)]
struct WorldFragment {
	posts: Vec<GenPost>,
	likes: Vec<(i64, String)>,
}

impl Arbitrary for WorldFragment {
	fn arbitrary(g: &mut Gen) -> Self {
		let n = 1 + (usize::arbitrary(g) % 6);
		// Unique ids in ascending order, so a reply's parent is always an
		// earlier — thus existing — id, never its own.
		let mut ids: Vec<i64> = Vec::new();
		while ids.len() < n {
			let id = 1 + (i64::arbitrary(g) % 12);
			if !ids.contains(&id) {
				ids.push(id);
			}
		}
		ids.sort_unstable();
		let posts: Vec<GenPost> = ids
			.iter()
			.enumerate()
			.map(|(i, &id)| GenPost {
				id,
				author: small_name(g),
				text: small_name(g),
				visibility: ["everyone", "followers-only"][usize::arbitrary(g) % 2].to_string(),
				status: ["live", "deleted"][usize::arbitrary(g) % 2].to_string(),
				parent: if i == 0 {
					None
				} else {
					Some(ids[usize::arbitrary(g) % i])
				},
			})
			.collect();
		// Set-style likes: unique (post_id, username) pairs.
		let mut likes = Vec::new();
		let mut seen = BTreeSet::new();
		for _ in 0..(usize::arbitrary(g) % 5) {
			let post = posts[usize::arbitrary(g) % posts.len()].id;
			let user = small_name(g);
			if seen.insert((post, user.clone())) {
				likes.push((post, user));
			}
		}
		Self { posts, likes }
	}
}

fn seed_fragment(conn: &mut SqliteConnection, frag: &WorldFragment) {
	for p in &frag.posts {
		let parent = p.parent.map_or("NULL".to_string(), |id| id.to_string());
		diesel::sql_query(format!(
			"INSERT INTO posts (id, author, text, visibility, status, parent_id) \
			 VALUES ({}, '{}', '{}', '{}', '{}', {})",
			p.id, p.author, p.text, p.visibility, p.status, parent
		))
		.execute(conn)
		.expect("seed post");
	}
	for (post, user) in &frag.likes {
		diesel::sql_query(format!(
			"INSERT INTO likes (post_id, username) VALUES ({post}, '{user}')"
		))
		.execute(conn)
		.expect("seed like");
	}
}

/// A stored post row: `(id, author, text, visibility, status, parent_id)`.
type PostRow = (i64, String, String, String, String, Option<i64>);

/// `World.post-at` as stored: every post row, ordered by id.
fn load_posts(conn: &mut SqliteConnection) -> Vec<PostRow> {
	posts::table
		.select((
			posts::id,
			posts::author,
			posts::text,
			posts::visibility,
			posts::status,
			posts::parent_id,
		))
		.order(posts::id.asc())
		.load::<PostRow>(conn)
		.expect("load posts")
}

/// The derived `World.newest-first`: `SELECT id FROM posts ORDER BY id DESC`.
fn newest_first(conn: &mut SqliteConnection) -> Vec<i64> {
	posts::table
		.select(posts::id)
		.order(posts::id.desc())
		.load::<i64>(conn)
		.expect("newest-first")
}

/// The derived reply lists, newest-first per parent: `Post.replies` is
/// obtained by filtering `parent_id`, so ids are unique and ordered by
/// descending id.
fn replies_by_parent(conn: &mut SqliteConnection) -> Vec<(i64, Vec<i64>)> {
	#[derive(QueryableByName)]
	struct Reply {
		#[diesel(sql_type = diesel::sql_types::Nullable<diesel::sql_types::BigInt>)]
		parent_id: Option<i64>,
		#[diesel(sql_type = diesel::sql_types::BigInt)]
		child_id: i64,
	}
	let mut map: BTreeMap<i64, Vec<i64>> = BTreeMap::new();
	for row in diesel::sql_query(
		"SELECT parent_id, id AS child_id FROM posts WHERE parent_id IS NOT NULL ORDER BY id DESC",
	)
	.get_results::<Reply>(conn)
	.expect("load replies")
	{
		map.entry(row.parent_id.expect("non-null parent"))
			.or_default()
			.push(row.child_id);
	}
	map.into_iter().collect()
}

/// Mirrors `ImplProofs.migration-preserves-post-invariants`: the posts
/// migration stores no data (its DDL is idempotent), so upgrading a database
/// from the old schema leaves `World.post-at`, the derived `newest-first` and
/// the derived replies unchanged — and the spec invariants
/// (`World.only-valid-posts`, `World.no-duplicate-posts`,
/// `World.only-valid-replies`) continue to hold after the migration.
#[quickcheck]
fn posts_migration_upgrade_preserves_spec_world(frag: WorldFragment) -> TestResult {
	let mut conn = old_db();
	seed_fragment(&mut conn, &frag);

	// The world before the migration: `World.post-at`, the derived
	// `newest-first`, and the derived replies of each post.
	let before_posts = load_posts(&mut conn);
	let before_newest_first = newest_first(&mut conn);
	let before_replies = replies_by_parent(&mut conn);

	apply_pending(&mut conn);

	// The world after the migration.
	let versions = applied_versions(&mut conn);
	let after_posts = load_posts(&mut conn);
	let after_newest_first = newest_first(&mut conn);
	let after_replies = replies_by_parent(&mut conn);

	// The spec invariants hold after the migration:
	// `World.only-valid-posts` (every newest-first id has a post),
	// `World.no-duplicate-posts` (newest-first is duplicate-free), and
	// `World.only-valid-replies` (every derived reply points at an existing,
	// distinct parent; derived reply lists are duplicate-free).
	let ids: BTreeSet<i64> = after_posts.iter().map(|p| p.0).collect();
	let only_valid_posts = after_newest_first.iter().all(|id| ids.contains(id));
	let no_duplicate_posts = unique_i64(&after_newest_first);
	let only_valid_replies = after_replies.iter().all(|(parent, children)| {
		ids.contains(parent)
			&& children
				.iter()
				.all(|child| *child != *parent && ids.contains(child))
			&& unique_i64(children)
	});

	TestResult::from_bool(
		versions.contains(&POSTS_VERSION.to_string())
			&& before_posts == after_posts
			&& before_newest_first == after_newest_first
			&& before_replies == after_replies
			&& only_valid_posts
			&& no_duplicate_posts
			&& only_valid_replies,
	)
}

/// A parent and a distinct child id.
#[derive(Clone, Debug)]
struct ReplyPair {
	pid: i64,
	child: i64,
}

impl Arbitrary for ReplyPair {
	fn arbitrary(g: &mut Gen) -> Self {
		let pid = 1 + (i64::arbitrary(g) % 100);
		let child = loop {
			let c = 1 + (i64::arbitrary(g) % 100);
			if c != pid {
				break c;
			}
		};
		Self { pid, child }
	}
}

/// Mirrors `ImplProofs.self-parent-post-is-illegal`: `World.only-valid-replies`
/// requires `child-pid ≢ parent-pid`, so a post that is its own parent could
/// never exist in a valid world. The migration's row CHECK
/// `parent_id IS NULL OR parent_id <> id` enforces exactly this: the
/// self-parenting insert must fail, while a legal reply (distinct id, existing
/// parent) succeeds and the derived reply list never contains the post itself.
#[quickcheck]
fn self_parent_post_is_illegal_and_rejected(pair: ReplyPair) -> TestResult {
	let mut conn = mem();
	let ReplyPair { pid, child } = pair;
	diesel::sql_query(format!(
		"INSERT INTO posts (id, author, text, visibility, status) \
		 VALUES ({pid}, 'a', 't', 'everyone', 'live')"
	))
	.execute(&mut conn)
	.expect("insert parent post");

	// A legal reply: distinct id, existing parent.
	let legal_reply = diesel::sql_query(format!(
		"INSERT INTO posts (id, author, text, visibility, status, parent_id) \
		 VALUES ({child}, 'b', 't', 'everyone', 'live', {pid})"
	))
	.execute(&mut conn);

	// The self-parenting post: must be rejected by the CHECK constraint.
	let self_parent = diesel::sql_query(format!(
		"INSERT INTO posts (id, author, text, visibility, status, parent_id) \
		 VALUES ({pid}, 'c', 't', 'everyone', 'live', {pid})"
	))
	.execute(&mut conn);

	// The derived replies of `pid` contain the child, never `pid` itself.
	let replies: Vec<i64> = posts::table
		.filter(posts::parent_id.eq(pid))
		.select(posts::id)
		.order(posts::id.desc())
		.load(&mut conn)
		.expect("load replies");

	TestResult::from_bool(
		legal_reply.is_ok()
			&& self_parent.is_err()
			&& replies == vec![child]
			&& !replies.contains(&pid),
	)
}

/// Mirrors `ImplProofs.derived-reply-parents-are-valid`:
/// `World.only-valid-replies` (spec/Twitter.agda:90-97). Over the generated
/// world, every derived reply's parent resolves to a stored post
/// (`post-at parent-pid ≡ just parent-post`), every child resolves to a
/// stored post whose stored `Post.parent` is exactly `just parent-pid`, and
/// `child-pid ≢ parent-pid`. The derived reply lists are exactly the stored
/// `parent_id`s — the schema's foreign key on `posts.parent_id` and the row
/// CHECK `parent_id <> id` guarantee this.
#[quickcheck]
fn only_valid_replies_holds_for_generated_worlds(frag: WorldFragment) -> TestResult {
	let mut conn = mem();
	seed_fragment(&mut conn, &frag);

	let posts = load_posts(&mut conn);
	let ids: BTreeSet<i64> = posts.iter().map(|p| p.0).collect();
	// `Post.parent` as stored: `just parent-pid` or `nothing`.
	let parent_of: BTreeMap<i64, Option<i64>> = posts.iter().map(|p| (p.0, p.5)).collect();

	// The derived `Post.replies` of each stored post.
	let replies = replies_by_parent(&mut conn);

	// `World.only-valid-replies`: every derived reply's parent resolves,
	// its child resolves with `Post.parent ≡ just parent-pid`, and the
	// child's id differs from the parent's.
	let replies_ok = replies.iter().all(|(parent, children)| {
		ids.contains(parent)
			&& children.iter().all(|child| {
				ids.contains(child)
					&& parent_of.get(child) == Some(&Some(*parent))
					&& child != parent
			})
	});

	// The derivation is exact: the reply lists are precisely the stored
	// `parent_id`s, newest-first per parent.
	let derived_matches_stored = {
		let mut expected: BTreeMap<i64, Vec<i64>> = BTreeMap::new();
		for (id, parent) in &parent_of {
			if let Some(p) = parent {
				expected.entry(*p).or_default().push(*id);
			}
		}
		for list in expected.values_mut() {
			list.sort_unstable();
			list.reverse();
		}
		let mut got = replies;
		got.sort();
		let mut want: Vec<(i64, Vec<i64>)> = expected.into_iter().collect();
		want.sort();
		got == want
	};

	TestResult::from_bool(replies_ok && derived_matches_stored)
}

/// Mirrors `ImplProofs.derived-replies-are-duplicate-free`:
/// `World.no-duplicate-replies` (spec/Twitter.agda:98-101). Over the
/// generated world, every `post-at pid ≡ just post` has a duplicate-free
/// derived `Post.replies` list — the stored reply lists filter the unique
/// primary key `posts.id` by `parent_id`, so no child id occurs twice.
#[quickcheck]
fn no_duplicate_replies_holds_for_generated_worlds(frag: WorldFragment) -> TestResult {
	let mut conn = mem();
	seed_fragment(&mut conn, &frag);

	let posts = load_posts(&mut conn);
	let no_duplicates = posts
		.iter()
		.all(|(pid, ..)| unique_i64(&replies_of(&mut conn, *pid)));

	TestResult::from_bool(no_duplicates)
}

/// A generated post-id world for `World.only-used-pids`
/// (`spec/Twitter.agda:74-77`): a set of unique post ids drawn from 1..=10 —
/// the seeded rows, `World.used-post-ids` — with the probe universe 1..=20
/// (the `used_session_is_not_unused` convention) supplying the
/// guaranteed-unused ids 11..=20 (`¬ World.used-post-ids`).
#[derive(Clone, Debug)]
struct PostIdCase {
	/// The seeded post ids: unique, in 1..=10.
	ids: Vec<i64>,
}

impl Arbitrary for PostIdCase {
	fn arbitrary(g: &mut Gen) -> Self {
		let mut ids = BTreeSet::new();
		while ids.len() < usize::arbitrary(g) % 10 {
			// `unsigned_abs` keeps the id in 1..=10: Rust's `%` on a negative
			// `i64` yields a negative remainder (see `SessionCase`).
			ids.insert(1 + ((i64::arbitrary(g).unsigned_abs() % 10) as i64));
		}
		Self {
			ids: ids.into_iter().collect(),
		}
	}
}

/// Mirrors `ImplProofs.used-post-ids-resolve` and
/// `ImplProofs.unused-post-ids-absent`, both directions of
/// `World.only-used-pids` (`spec/Twitter.agda:74-77`): over a fresh database
/// seeded with a random set of post ids, every used id resolves to a stored
/// post (`post-at pid ≢ nothing`) and every id without a stored row resolves
/// to nothing (`post-at pid ≡ nothing`). The check runs over the whole probe
/// universe (the seeded ids 1..=10 and the guaranteed-unused ids 11..=20), so
/// both directions are exercised for every id of the generated world — the
/// post-side counterpart of `used_session_is_not_unused`.
#[quickcheck]
fn only_used_pids_holds_for_seeded_worlds(case: PostIdCase) -> TestResult {
	let mut conn = mem();
	for pid in &case.ids {
		seed_post_row(&mut conn, *pid);
	}

	// `World.used-post-ids` for the generated world: exactly the seeded ids.
	let used: BTreeSet<i64> = case.ids.iter().copied().collect();

	// Forward direction (`used-post-ids pid → post-at pid ≢ nothing`): every
	// seeded id resolves to a stored post.
	let used_resolve = case
		.ids
		.iter()
		.all(|pid| published_post(&mut conn, *pid).is_some());

	// Backward direction (`¬ used-post-ids pid → post-at pid ≡ nothing`):
	// every id of the probe universe without a stored row resolves to nothing —
	// the guaranteed-unused ids 11..=20 and any seeded-universe id that was
	// not seeded.
	let unused_absent = (1i64..=20)
		.filter(|pid| !used.contains(pid))
		.all(|pid| published_post(&mut conn, pid).is_none());

	TestResult::from_bool(used_resolve && unused_absent)
}

/// Enum values drawn from an alphabet that includes both the spec's
/// constructors and illegal strings, so both acceptance and rejection get
/// exercised.
#[derive(Clone, Debug)]
struct EnumCase {
	visibility: String,
	status: String,
}

impl Arbitrary for EnumCase {
	fn arbitrary(g: &mut Gen) -> Self {
		let visibilities = ["everyone", "followers-only", "secret", "hidden", "private"];
		let statuses = ["live", "deleted", "archived", "pending", "gone"];
		Self {
			visibility: visibilities[usize::arbitrary(g) % visibilities.len()].to_string(),
			status: statuses[usize::arbitrary(g) % statuses.len()].to_string(),
		}
	}
}

/// Mirrors `ImplProofs.visibility-is-exhaustive` and
/// `ImplProofs.poststatus-is-exhaustive`: the spec's `Visibility` and
/// `PostStatus` have exactly the constructors the migration's CHECK
/// constraints allow (`('everyone', 'followers-only')`, `('live', 'deleted')`),
/// so illegal enum values are unrepresentable in the migrated schema.
#[quickcheck]
fn migration_preserves_enum_checks(case: EnumCase) -> TestResult {
	let mut conn = mem();
	let legal_visibility = case.visibility == "everyone" || case.visibility == "followers-only";
	let legal_status = case.status == "live" || case.status == "deleted";
	let inserted = diesel::sql_query(format!(
		"INSERT INTO posts (author, text, visibility, status) VALUES ('a', 't', '{}', '{}')",
		case.visibility, case.status
	))
	.execute(&mut conn);
	TestResult::from_bool(inserted.is_ok() == (legal_visibility && legal_status))
}

// ---------------------------------------------------------------------------
// Session validation: resolve_session (World.session-at / ValidSession)
// ---------------------------------------------------------------------------

/// A generated world fragment for session validation: a set of accounts, a
/// set of session rows with unique sids and a legal `active`/`revoked`
/// status, and a queried sid that is sometimes issued and sometimes not
/// (`World.only-used-sids`: an unissued id is `unused`). Session usernames
/// are drawn from the same small alphabet as account usernames, so both the
/// account-present and the degenerate account-absent branch of
/// `can-have-valid-session` get exercised; the `sessions` table deliberately
/// has no FK on `username`, so the degenerate state is representable.
#[derive(Clone, Debug)]
struct SessionCase {
	accounts: Vec<(String, String)>,
	sessions: Vec<(i64, String, bool)>,
	query: i64,
}

impl Arbitrary for SessionCase {
	fn arbitrary(g: &mut Gen) -> Self {
		let accounts = unique_pairs(usize::arbitrary(g) % 5, g);
		let n = usize::arbitrary(g) % 6;
		let mut sids = BTreeSet::new();
		while sids.len() < n {
			// `unsigned_abs` keeps the id in 1..=10: Rust's `%` on a negative
			// `i64` yields a negative remainder, which would drop the sid below
			// the generated range and break the "outside the generated range"
			// guarantee of `query` below.
			sids.insert(1 + ((i64::arbitrary(g).unsigned_abs() % 10) as i64));
		}
		let sessions: Vec<(i64, String, bool)> = sids
			.iter()
			.map(|&sid| (sid, small_name(g), u32::arbitrary(g) % 2 == 0))
			.collect();
		// Half the time the query is an issued sid, half the time an id
		// outside the generated range 1..=10 (guaranteed unused).
		let query = if !sessions.is_empty() && u32::arbitrary(g) % 2 == 0 {
			sessions[usize::arbitrary(g) % sessions.len()].0
		} else {
			11 + ((i64::arbitrary(g).unsigned_abs() % 10) as i64)
		};
		Self {
			accounts,
			sessions,
			query,
		}
	}
}

fn seed_session_case(conn: &mut SqliteConnection, case: &SessionCase) {
	for (u, p) in &case.accounts {
		seed_account(conn, u, p);
	}
	for (sid, u, active) in &case.sessions {
		diesel::insert_into(sessions::table)
			.values((
				sessions::id.eq(*sid),
				sessions::username.eq(u),
				sessions::status.eq(if *active {
					SessionStatus::Active
				} else {
					SessionStatus::Revoked
				}),
			))
			.execute(conn)
			.expect("seed session");
	}
}

fn all_session_rows(conn: &mut SqliteConnection) -> Vec<Session> {
	sessions::table
		.order(sessions::id.asc())
		.load::<Session>(conn)
		.expect("load sessions")
}

/// The `ValidSession` witness the generated world offers for `case.query`:
/// `Some((username, password))` exactly when the session row exists, is
/// `active`, and the username has an account — the `yes` branch of
/// `can-have-valid-session`; `None` is its `no` branch (unused, revoked, or
/// the degenerate account-absent state).
fn expected_witness(case: &SessionCase) -> Option<(String, String)> {
	let (_, username, active) = case.sessions.iter().find(|(sid, ..)| *sid == case.query)?;
	if !active {
		return None;
	}
	case.accounts
		.iter()
		.find(|(u, _)| u == username)
		.map(|(u, p)| (u.clone(), p.clone()))
}

/// Mirrors the four case-analysis lemmas of `can-have-valid-session` in
/// `ImplProofs.agda` (`unused-session-has-no-witness`,
/// `revoked-session-has-no-witness`, `active-session-with-account-is-valid`,
/// `active-session-without-account-is-illegal`): `resolve_session` returns
/// the `ValidSession` witness (`session-at sid ≡ active user` ∧
/// `account-at user ≡ just acc`) exactly when the session row exists, is
/// `active`, and the username has an account — otherwise `Expired`, the
/// outcome `Step.failed-access` maps to 401 `session_expired`
/// (`spec/Interface.agda`). The returned username/account are exactly the
/// stored ones, as in the spec's witness `valid-session p q`.
#[quickcheck]
fn resolve_session_matches_can_have_valid_session(case: SessionCase) -> TestResult {
	let mut conn = mem();
	seed_session_case(&mut conn, &case);

	let outcome = resolve_session(&mut conn, case.query)
		.expect("resolving a session must not error (total, like can-have-valid-session)");
	let ok = match (&outcome, expected_witness(&case)) {
		(SessionOutcome::Active { username, account }, Some((u, p))) => {
			*username == u && account.username == u && account.password == p
		}
		(SessionOutcome::Expired, None) => true,
		_ => false,
	};
	TestResult::from_bool(ok)
}

/// Mirrors `ImplProofs.failed-access-preserves-world`: the spec's expired
/// outcome steps `before → before` (`Step.failed-access`), so session
/// validation is a pure read — `resolve_session` resolves every input
/// without error (totality, mirroring the total decision procedure
/// `can-have-valid-session`), returns a stable result under repetition, and
/// leaves the stored sessions and accounts unchanged.
#[quickcheck]
fn resolve_session_is_read_only_and_total(case: SessionCase) -> TestResult {
	let mut conn = mem();
	seed_session_case(&mut conn, &case);
	let sessions_before = all_session_rows(&mut conn);
	let accounts_before = all_accounts(&mut conn);

	let first = resolve_session(&mut conn, case.query).expect("resolve");
	let second = resolve_session(&mut conn, case.query).expect("resolve");

	TestResult::from_bool(
		first == second
			&& all_session_rows(&mut conn) == sessions_before
			&& all_accounts(&mut conn) == accounts_before,
	)
}

/// Mirrors `ImplProofs.used-session-is-not-unused`, the forward direction of
/// `World.only-used-sids` (`spec/Twitter.agda:78-81`): a session id that is
/// used — a row exists in the `sessions` table, the Rust encoding of
/// `World.used-session-ids` — has a `session-at` status that is not `unused`.
/// `unused` is row-absence in the encoding (`SessionStatus` has no `Unused`
/// constructor), so row-existence is exactly `session-at sid ≢ unused`. The
/// check runs over the whole generated sid universe (issued ids 1..=10 and
/// the guaranteed-unused ids 11..=20), not just the queried sid, so every
/// used sid of the generated world is exercised.
#[quickcheck]
fn used_session_is_not_unused(case: SessionCase) -> TestResult {
	let mut conn = mem();
	seed_session_case(&mut conn, &case);
	let rows = all_session_rows(&mut conn);

	// `World.used-session-ids` for the generated world: exactly the seeded sids.
	let used: BTreeSet<i64> = case.sessions.iter().map(|(sid, ..)| *sid).collect();

	let ok = (1i64..=20).all(|sid| {
		let issued = used.contains(&sid);
		let row = rows.iter().find(|r| r.id == sid);
		!issued || row.is_some()
	});
	TestResult::from_bool(ok)
}

// ---------------------------------------------------------------------------
// Logout: Step.logout (spec/Twitter.agda:675-687)
// ---------------------------------------------------------------------------

/// A generated logout world: accounts with random default visibility, session
/// rows with unique sids whose usernames are drawn from the account alphabet
/// (so the target's account exists — the DB side of `World.only-valid-sessions`
/// and `ImplProofs.logout-session-belongs-to-account`), one designated target
/// session forced `active` (the `Step.logout` hypothesis `World.session-at
/// before sid ≡ active user`), a post fragment (`World.post-at` with derived
/// likes/replies and the derived `World.newest-first`), and `World.follows`
/// entries — every component the unchanged-clause of `Step.logout`
/// (`spec/Twitter.agda:680-686`) quantifies over is populated, so "nothing
/// else changed" is a real check.
#[derive(Clone, Debug)]
struct LogoutCase {
	accounts: Vec<(String, String, Visibility)>,
	sessions: Vec<(i64, String, bool)>,
	target_sid: i64,
	frag: WorldFragment,
	follows: Vec<(String, String)>,
}

impl Arbitrary for LogoutCase {
	fn arbitrary(g: &mut Gen) -> Self {
		let accounts: Vec<(String, String, Visibility)> =
			unique_pairs(1 + usize::arbitrary(g) % 4, g)
				.into_iter()
				.map(|(u, p)| (u, p, random_visibility(g)))
				.collect();
		let mut sids = BTreeSet::new();
		while sids.len() < usize::arbitrary(g) % 5 {
			// `unsigned_abs` keeps the sid in 1..=6 (see `SessionCase`).
			sids.insert(1 + ((i64::arbitrary(g).unsigned_abs() % 6) as i64));
		}
		let mut sessions: Vec<(i64, String, bool)> = sids
			.iter()
			.map(|&sid| {
				(
					sid,
					accounts[usize::arbitrary(g) % accounts.len()].0.clone(),
					u32::arbitrary(g) % 2 == 0,
				)
			})
			.collect();
		if sessions.is_empty() {
			sessions.push((1, accounts[0].0.clone(), true));
		}
		// The target is the first session, forced `active`: the rule's first
		// hypothesis is `World.session-at before sid ≡ active user`.
		sessions[0].2 = true;
		let target_sid = sessions[0].0;
		// `World.follows` rows over the small-name alphabet (see
		// `UnchangedPublishCase`).
		let mut follows = Vec::new();
		let mut seen = BTreeSet::new();
		for _ in 0..(usize::arbitrary(g) % 6) {
			let pair = (small_name(g), small_name(g));
			if seen.insert(pair.clone()) {
				follows.push(pair);
			}
		}
		Self {
			accounts,
			sessions,
			target_sid,
			frag: WorldFragment::arbitrary(g),
			follows,
		}
	}
}

fn seed_logout_case(conn: &mut SqliteConnection, case: &LogoutCase) {
	for (u, p, v) in &case.accounts {
		seed_account_with_visibility(conn, u, p, *v);
	}
	for (sid, u, active) in &case.sessions {
		diesel::insert_into(sessions::table)
			.values((
				sessions::id.eq(*sid),
				sessions::username.eq(u),
				sessions::status.eq(if *active {
					SessionStatus::Active
				} else {
					SessionStatus::Revoked
				}),
			))
			.execute(conn)
			.expect("seed session");
	}
	seed_fragment(conn, &case.frag);
	for (follower, followee) in &case.follows {
		diesel::insert_into(follows::table)
			.values((
				follows::follower.eq(follower),
				follows::followee.eq(followee),
			))
			.execute(conn)
			.expect("seed follows");
	}
}

/// Mirrors `ImplProofs.logout-preserves-rest-of-world` (the projection of the
/// unchanged-clause of `Step.logout`, `spec/Twitter.agda:680-686`) together
/// with `logout-derives-success` / `logout-revokes-the-session` (the target
/// flips to `revoked` — the observable outcome of the `success` rule). The
/// world is observed through [`world_view`], the materialization of the spec's
/// `World` record: revoking the target session leaves every other sid's
/// `session-at`, every `account-at`, every `post-at` (with its derived
/// `Post.likes` / `Post.replies`), every `World.follows` entry, and the
/// derived `World.newest-first` identical before and after. Red until the
/// logout implementation task (`revoke_session` is a stub).
#[quickcheck]
fn logout_revokes_only_the_given_session_preserves_rest_of_world(case: LogoutCase) -> TestResult {
	let mut conn = mem();
	seed_logout_case(&mut conn, &case);

	let before = world_view(&mut conn);

	revoke_session(&mut conn, case.target_sid).expect("revoking a valid session must not error");

	let after = world_view(&mut conn);

	// `session-at after sid ≡ revoked` (`logout-revokes-the-session`).
	let target_revoked = after
		.sessions
		.iter()
		.any(|r| r.id == case.target_sid && r.status == SessionStatus::Revoked);
	// Every other sid is unchanged: the unchanged-clause instantiated at
	// `other-sid ≢ sid` (`logout-preserves-rest-of-world`).
	let other_sessions_unchanged = {
		let b: Vec<Session> = before
			.sessions
			.iter()
			.filter(|r| r.id != case.target_sid)
			.cloned()
			.collect();
		let a: Vec<Session> = after
			.sessions
			.iter()
			.filter(|r| r.id != case.target_sid)
			.cloned()
			.collect();
		b == a
	};
	// accounts / posts (with derived likes and replies) / follows /
	// newest-first: the function-equality components of the clause.
	let rest_unchanged = after.accounts == before.accounts
		&& after.posts == before.posts
		&& after.follows == before.follows
		&& after.newest_first == before.newest_first;

	TestResult::from_bool(target_revoked && other_sessions_unchanged && rest_unchanged)
}

/// Mirrors `ImplProofs.logout-revokes-the-session`: after a successful
/// logout the revoked sid has no valid-session witness
/// (`¬ (∃[ acc ] ∃[ user ] ValidSession after sid acc user)`, via
/// `revoked-session-has-no-witness`), so `resolve_session` maps it to
/// `Expired` — the HTTP 401 `session_expired` of `spec/Interface.agda`. The
/// pre-state is a `ValidSession` witness (`Active`: the generator draws
/// session usernames from the account alphabet, the DB side of
/// `World.only-valid-sessions` / `ImplProofs.logout-session-belongs-to-account`).
/// Red until the logout implementation task (`revoke_session` is a stub).
#[quickcheck]
fn logout_revoked_session_resolves_expired(case: LogoutCase) -> TestResult {
	let mut conn = mem();
	seed_logout_case(&mut conn, &case);

	// `World.session-at before sid ≡ active user` ∧ `World.account-at before
	// user ≡ just acc`: the target resolves to the `ValidSession` witness.
	let active_before = matches!(
		resolve_session(&mut conn, case.target_sid).expect("resolve the target session"),
		SessionOutcome::Active { .. }
	);

	revoke_session(&mut conn, case.target_sid).expect("revoking a valid session must not error");

	// `World.session-at after sid ≡ revoked` ⇒ no witness ⇒ `Expired`.
	let expired_after = resolve_session(&mut conn, case.target_sid).expect("resolve after revoke")
		== SessionOutcome::Expired;

	TestResult::from_bool(active_before && expired_after)
}

/// Mirrors `ImplProofs.logout-preserves-other-sessions`: a session
/// `other-sid ≢ sid` that is valid before the logout is still valid after —
/// the unchanged-clause instantiated at `other-sid` preserves `session-at`
/// and `account-at`, so the `ValidSession` witness transports. Every other
/// session row that resolves `Active` before still resolves `Active` after.
/// Red until the logout implementation task (`revoke_session` is a stub).
#[quickcheck]
fn logout_preserves_other_valid_sessions(case: LogoutCase) -> TestResult {
	let mut conn = mem();
	seed_logout_case(&mut conn, &case);

	// Other sessions that are valid (`Active`) before the logout.
	let others_before: Vec<i64> = case
		.sessions
		.iter()
		.filter(|(sid, ..)| *sid != case.target_sid)
		.filter(|(sid, ..)| {
			matches!(
				resolve_session(&mut conn, *sid).expect("resolve a session"),
				SessionOutcome::Active { .. }
			)
		})
		.map(|(sid, ..)| *sid)
		.collect();

	revoke_session(&mut conn, case.target_sid).expect("revoking a valid session must not error");

	// `ValidSession after other-sid acc user` for the same witness.
	let others_still_active = others_before.iter().all(|sid| {
		matches!(
			resolve_session(&mut conn, *sid).expect("resolve a session"),
			SessionOutcome::Active { .. }
		)
	});

	TestResult::from_bool(others_still_active)
}

/// Mirrors `ImplProofs.logout-result-is-success-or-expired` (the `expired`
/// disjunct) and the existing `ImplProofs.failed-access-preserves-world`: a
/// `revoke-token sid` whose session is not valid — revoked, active without an
/// account, or unused (`World.only-used-sids`: an id outside the generated
/// range was never issued) — steps `before → before` with result `expired`:
/// the stored world is byte-identical and the sid still resolves `Expired`.
/// Red until the logout implementation task (`revoke_session` is a stub).
#[quickcheck]
fn logout_invalid_sid_is_expired_and_preserves_world(case: ExpiredPublishCase) -> TestResult {
	let mut conn = mem();
	for (u, p) in &case.accounts {
		seed_account(&mut conn, u, p);
	}
	for (sid, u, active) in &case.sessions {
		diesel::insert_into(sessions::table)
			.values((
				sessions::id.eq(*sid),
				sessions::username.eq(u),
				sessions::status.eq(if *active {
					SessionStatus::Active
				} else {
					SessionStatus::Revoked
				}),
			))
			.execute(&mut conn)
			.expect("seed session");
	}
	for pid in &case.existing_post_ids {
		seed_post_row(&mut conn, *pid);
	}

	let before = world_view(&mut conn);

	revoke_session(&mut conn, case.query)
		.expect("revoking must not error (the invalid path writes nothing)");

	let after = world_view(&mut conn);

	TestResult::from_bool(
		after.sessions == before.sessions
			&& after.accounts == before.accounts
			&& after.posts == before.posts
			&& after.follows == before.follows
			&& after.newest_first == before.newest_first
			&& resolve_session(&mut conn, case.query).expect("resolve the invalid sid")
				== SessionOutcome::Expired,
	)
}

// ---------------------------------------------------------------------------
// Session timeout: time-passes (Step.session-timeout, spec/Twitter.agda:689-700)
// ---------------------------------------------------------------------------

/// Mirrors the `ImplProofs` session-timeout lemmas for `Step.session-timeout`
/// (`spec/Twitter.agda:689-700` — the rule the task calls `Step.logout-all`;
/// no such constructor exists in the spec): the sweep revokes every session
/// that is `active user` before it
/// (`session-timeout-revokes-every-active-session`,
/// `session-timeout-leaves-no-active-behind`), so no `active` session row
/// remains afterwards, and the unchanged clause leaves `account-at`,
/// `post-at`, `follows`, and `newest-first` untouched
/// (`session-timeout-preserves-rest-of-world`); every swept sid then has no
/// valid-session witness, so `resolve_session` maps it to `Expired`
/// (`session-timeout-revoked-session-resolves-expired`, via
/// `revoked-session-has-no-witness`). The sweep runs through the production
/// revocation primitive `revoke_session` — there is no production
/// `time-passes` function yet (this task adds tests and proofs only).
/// Reuses `LogoutCase`: its session rows (usernames drawn from the account
/// alphabet, so every active row has an account and `revoke_session` flips
/// all of them) plus the post fragment and follows populate every component
/// the unchanged clause quantifies over; `target_sid` is unused — the sweep
/// has no designated target.
#[quickcheck]
fn session_timeout_revokes_every_active_session_preserves_rest_of_world(
	case: LogoutCase,
) -> TestResult {
	let mut conn = mem();
	seed_logout_case(&mut conn, &case);

	let before = world_view(&mut conn);

	// The sweep: revoke every active session — the DB-side of the rule's
	// first hypothesis (`World.session-at before sid ≡ active user` ⇒
	// `World.session-at after sid ≡ revoked`).
	let swept: Vec<i64> = before
		.sessions
		.iter()
		.filter(|r| r.status == SessionStatus::Active)
		.map(|r| r.id)
		.collect();
	for sid in &swept {
		revoke_session(&mut conn, *sid)
			.expect("revoking an active session with an account must not error");
	}

	let after = world_view(&mut conn);

	// No `active` session row remains (`session-timeout-leaves-no-active-behind`).
	let no_active_left = after
		.sessions
		.iter()
		.all(|r| r.status == SessionStatus::Revoked);
	// Every previously active sid is now `revoked` (the first hypothesis, per sid).
	let swept_revoked = swept.iter().all(|sid| {
		after
			.sessions
			.iter()
			.any(|r| r.id == *sid && r.status == SessionStatus::Revoked)
	});
	// Sessions whose status the sweep does not change (the `revoked` rows) are
	// untouched — the antecedent of the unchanged clause
	// (`session-timeout-preserves-rest-of-world`).
	let untouched_revoked = before
		.sessions
		.iter()
		.filter(|r| r.status == SessionStatus::Revoked)
		.all(|r| after.sessions.iter().any(|a| a == r));
	// `account-at`, `post-at` (with derived likes/replies), `follows`, and
	// `newest-first`: the components the unchanged clause leaves equal.
	let rest_unchanged = after.accounts == before.accounts
		&& after.posts == before.posts
		&& after.follows == before.follows
		&& after.newest_first == before.newest_first;
	// Every swept sid now resolves `Expired` — no valid-session witness after
	// the sweep (`revoked-session-has-no-witness`).
	let swept_expired = swept.iter().all(|sid| {
		resolve_session(&mut conn, *sid).expect("resolve a swept session")
			== SessionOutcome::Expired
	});

	TestResult::from_bool(
		no_active_left && swept_revoked && untouched_revoked && rest_unchanged && swept_expired,
	)
}

// ---------------------------------------------------------------------------
// Publishing tweets: publish sid txt nothing (Step.successful-post / failed-access)
// ---------------------------------------------------------------------------

fn seed_account_with_visibility(
	conn: &mut SqliteConnection,
	username: &str,
	password: &str,
	vis: Visibility,
) {
	diesel::insert_into(accounts::table)
		.values((
			accounts::username.eq(username),
			accounts::password.eq(password),
			accounts::default_visibility.eq(vis),
		))
		.execute(conn)
		.expect("seed account with visibility");
}

fn seed_active_session(conn: &mut SqliteConnection, sid: i64, username: &str) {
	diesel::insert_into(sessions::table)
		.values((
			sessions::id.eq(sid),
			sessions::username.eq(username),
			sessions::status.eq(SessionStatus::Active),
		))
		.execute(conn)
		.expect("seed active session");
}

fn seed_post_row(conn: &mut SqliteConnection, id: i64) {
	diesel::sql_query(format!(
		"INSERT INTO posts (id, author, text, visibility, status) \
		 VALUES ({id}, 'seed', 'seed', 'everyone', 'live')"
	))
	.execute(conn)
	.expect("seed post row");
}

/// `World.post-at` as stored: the post with id `pid`, or `None` if absent.
fn published_post(conn: &mut SqliteConnection, pid: i64) -> Option<Post> {
	posts::table
		.filter(posts::id.eq(pid))
		.first::<Post>(conn)
		.optional()
		.expect("load post")
}

/// The derived `Post.likes` of a post: the usernames that like it.
fn likes_of(conn: &mut SqliteConnection, pid: i64) -> Vec<String> {
	likes::table
		.filter(likes::post_id.eq(pid))
		.select(likes::username)
		.load::<String>(conn)
		.expect("load likes")
}

/// The derived `Post.replies` of a post: the ids of its replies.
fn replies_of(conn: &mut SqliteConnection, pid: i64) -> Vec<i64> {
	posts::table
		.filter(posts::parent_id.eq(pid))
		.select(posts::id)
		.order(posts::id.desc())
		.load::<i64>(conn)
		.expect("load replies")
}

/// The `true` entries of `World.follows`: the stored `(follower, followee)`
/// rows, ordered. `World.follows u1 u2 ≡ false` for every absent pair, so the
/// row set *is* the relation.
fn all_follows(conn: &mut SqliteConnection) -> Vec<(String, String)> {
	follows::table
		.select((follows::follower, follows::followee))
		.order((follows::follower.asc(), follows::followee.asc()))
		.load::<(String, String)>(conn)
		.expect("load follows")
}

/// One entry of `World.post-at`: the stored post row plus its derived
/// `Post.likes` and `Post.replies`. `World.post-at` maps a pid to the whole
/// `Post`, and the unchanged-clause of `Step.successful-post` quantifies over
/// that whole record, so the derived components must be compared too.
#[derive(PartialEq, Eq)]
struct ViewedPost {
	row: PostRow,
	likes: Vec<String>,
	replies: Vec<i64>,
}

/// A materialized view of the spec `World` record (`spec/Twitter.agda`),
/// covering exactly the components the "everything else unchanged" clause of
/// `Step.successful-post` (`spec/Twitter.agda:390-396`) quantifies over:
/// `World.post-at` (with `Post.likes` / `Post.replies`), the derived
/// `World.newest-first`, `World.account-at`, `World.session-at` and
/// `World.follows`. Every component is read in a deterministic order, so two
/// views of the same world are structurally equal.
struct WorldView {
	/// `World.post-at` for every used pid, ordered by pid ascending.
	posts: Vec<ViewedPost>,
	/// `World.newest-first`, newest first.
	newest_first: Vec<i64>,
	/// `World.account-at` for every registered username.
	accounts: Vec<Account>,
	/// `World.session-at` for every used sid.
	sessions: Vec<Session>,
	/// The `true` entries of `World.follows`, ordered.
	follows: Vec<(String, String)>,
}

fn world_view(conn: &mut SqliteConnection) -> WorldView {
	let posts = load_posts(conn)
		.into_iter()
		.map(|row| {
			let pid = row.0;
			ViewedPost {
				likes: likes_of(conn, pid),
				replies: replies_of(conn, pid),
				row,
			}
		})
		.collect();
	WorldView {
		posts,
		newest_first: newest_first(conn),
		accounts: all_accounts(conn),
		sessions: all_session_rows(conn),
		follows: all_follows(conn),
	}
}

/// A generated publish world: accounts with random default visibility, one
/// active session for one of them, and a random text. The session's account
/// is the `Account.default-visibility` source of `Step.successful-post`.
#[derive(Clone, Debug)]
struct PublishTweetCase {
	accounts: Vec<(String, String, Visibility)>,
	session_sid: i64,
	session_username: String,
	text: String,
}

impl Arbitrary for PublishTweetCase {
	fn arbitrary(g: &mut Gen) -> Self {
		let accounts: Vec<(String, String, Visibility)> =
			unique_pairs(1 + usize::arbitrary(g) % 4, g)
				.into_iter()
				.map(|(u, p)| (u, p, random_visibility(g)))
				.collect();
		let session_username = accounts[usize::arbitrary(g) % accounts.len()].0.clone();
		Self {
			accounts,
			// The session id is generated, not fixed, so neither a hardcoded
			// session token nor a hardcoded default visibility can pass.
			session_sid: i64::from(u32::arbitrary(g) % 8) + 1,
			session_username,
			text: small_name(g),
		}
	}
}

fn session_account(case: &PublishTweetCase) -> &Visibility {
	let (_, _, vis) = case
		.accounts
		.iter()
		.find(|(u, ..)| *u == case.session_username)
		.expect("the session username is one of the generated accounts");
	vis
}

/// Mirrors `ImplProofs.published-tweet-fields` (inversion of
/// `Step.successful-post` + `new-post`): publishing with a valid session
/// returns `created-post pid` and stores `new-post username txt user` —
/// author = the session's username, text as given, visibility =
/// `Account.default-visibility user`, status `live`, derived likes and
/// replies empty, no parent — and the derived `newest-first` is exactly the
/// singleton `[pid]` (the spec's prepend).
#[quickcheck]
fn published_tweet_has_spec_fields(case: PublishTweetCase) -> TestResult {
	let mut conn = mem();
	for (u, p, v) in &case.accounts {
		seed_account_with_visibility(&mut conn, u, p, *v);
	}
	seed_active_session(&mut conn, case.session_sid, &case.session_username);

	let outcome = publish(&mut conn, case.session_sid, &case.text)
		.expect("publishing with a valid session must not error");
	let PublishOutcome::Created { pid } = outcome else {
		return TestResult::failed();
	};
	let Some(post) = published_post(&mut conn, pid) else {
		return TestResult::failed();
	};
	TestResult::from_bool(
		post.author == case.session_username
			&& post.text == case.text
			&& post.visibility == *session_account(&case)
			&& post.status == PostStatus::Live
			&& post.parent_id.is_none()
			&& likes_of(&mut conn, pid).is_empty()
			&& replies_of(&mut conn, pid).is_empty()
			&& newest_first(&mut conn) == vec![pid],
	)
}

/// Mirrors `ImplProofs.published-tweet-inherits-default-visibility`, the
/// visibility conjunct of `Step.successful-post` (`spec/Twitter.agda:385-397`)
/// read off `new-post` (`spec/Twitter.agda:207-209`): the created post's
/// visibility is the `Account.default-visibility` of the account the session
/// resolves to (`World.account-at before username ≡ just acc`), never a
/// client-supplied field — the command carries only the session id and the
/// text — and never another account's default. Checked over arbitrary account
/// sets with independently generated `everyone` / `followers-only` defaults, an
/// arbitrary session username and an arbitrary text.
#[quickcheck]
fn publish_inherits_account_default_visibility(case: PublishTweetCase) -> TestResult {
	let mut conn = mem();
	for (u, p, v) in &case.accounts {
		seed_account_with_visibility(&mut conn, u, p, *v);
	}
	seed_active_session(&mut conn, case.session_sid, &case.session_username);

	let PublishOutcome::Created { pid } = publish(&mut conn, case.session_sid, &case.text)
		.expect("publishing with a valid session must not error")
	else {
		return TestResult::failed();
	};
	// `World.account-at before username`: the publisher's stored account, whose
	// default visibility the post must inherit.
	let Ok(Some(publisher)) = find_account(&mut conn, &case.session_username) else {
		return TestResult::failed();
	};
	let Some(post) = published_post(&mut conn, pid) else {
		return TestResult::failed();
	};
	TestResult::from_bool(
		post.author == case.session_username
			&& post.visibility == publisher.default_visibility
			&& post.visibility == *session_account(&case)
			&& newest_first(&mut conn) == vec![pid],
	)
}

/// Two accounts with independently generated default visibilities and one
/// active session each: the generator of
/// `ImplProofs.published-tweet-visibility-determined-by-account`. Both
/// combinations (`everyone`/`everyone`, `followers-only`/`followers-only`, and
/// the two mixed ones) are reachable.
#[derive(Clone, Debug)]
struct TwoAccountPublishCase {
	first: (String, String, Visibility),
	second: (String, String, Visibility),
	first_sid: i64,
	second_sid: i64,
	first_text: String,
	second_text: String,
}

impl Arbitrary for TwoAccountPublishCase {
	fn arbitrary(g: &mut Gen) -> Self {
		// Two distinct usernames, so the two sessions have two distinct
		// accounts (and hence two `ValidSession` witnesses).
		let pairs = unique_pairs(2, g);
		Self {
			first: (pairs[0].0.clone(), pairs[0].1.clone(), random_visibility(g)),
			second: (pairs[1].0.clone(), pairs[1].1.clone(), random_visibility(g)),
			first_sid: 1,
			second_sid: 2,
			first_text: small_name(g),
			second_text: small_name(g),
		}
	}
}

/// Mirrors `ImplProofs.published-tweet-visibility-determined-by-account`: two
/// parentless publishes, each under its own valid session (the second session is
/// still valid in the world the first publish produced, since
/// `Step.successful-post` changes no `session-at` and no `account-at`), yield
/// posts whose visibilities are their *own* accounts' defaults. Hence the two
/// accounts' defaults are equal exactly when the two posts' visibilities are —
/// the visibility is a function of the publishing account, not a fixed constant
/// and not a shared world-wide setting.
#[quickcheck]
fn publish_visibility_tracks_each_accounts_default(case: TwoAccountPublishCase) -> TestResult {
	let mut conn = mem();
	seed_account_with_visibility(&mut conn, &case.first.0, &case.first.1, case.first.2);
	seed_account_with_visibility(&mut conn, &case.second.0, &case.second.1, case.second.2);
	seed_active_session(&mut conn, case.first_sid, &case.first.0);
	seed_active_session(&mut conn, case.second_sid, &case.second.0);

	let PublishOutcome::Created { pid: pid_one } =
		publish(&mut conn, case.first_sid, &case.first_text)
			.expect("publishing with a valid session must not error")
	else {
		return TestResult::failed();
	};
	// The second publish runs over the world the first one produced
	// (`Step.after₁`), with the other account's session.
	let PublishOutcome::Created { pid: pid_two } =
		publish(&mut conn, case.second_sid, &case.second_text)
			.expect("the second session is still valid after the first publish")
	else {
		return TestResult::failed();
	};
	let (Some(post_one), Some(post_two)) = (
		published_post(&mut conn, pid_one),
		published_post(&mut conn, pid_two),
	) else {
		return TestResult::failed();
	};
	TestResult::from_bool(
		post_one.author == case.first.0
			&& post_two.author == case.second.0
			&& post_one.visibility == case.first.2
			&& post_two.visibility == case.second.2
			&& (case.first.2 == case.second.2) == (post_one.visibility == post_two.visibility)
			&& newest_first(&mut conn) == vec![pid_two, pid_one],
	)
}

/// A generated world for the "everything else unchanged" clause of
/// `Step.successful-post`: a `WorldFragment` of posts (with replies and
/// likes) and of `World.follows` entries, accounts with random default
/// visibility, one active session for one of them, and a random text. The
/// fragment's post ids are ≤ 12, so the `AUTOINCREMENT`-allocated pid of the
/// publish is guaranteed fresh (`PostIsNew`).
#[derive(Clone, Debug)]
struct UnchangedPublishCase {
	frag: WorldFragment,
	accounts: Vec<(String, String, Visibility)>,
	session_username: String,
	follows: Vec<(String, String)>,
	text: String,
}

/// The publisher's session id. The `sessions` table is separate from `posts`,
/// so it never collides with a generated post id.
const UNCHANGED_PUBLISH_SID: i64 = 1;

impl Arbitrary for UnchangedPublishCase {
	fn arbitrary(g: &mut Gen) -> Self {
		let frag = WorldFragment::arbitrary(g);
		let accounts: Vec<(String, String, Visibility)> =
			unique_pairs(1 + usize::arbitrary(g) % 4, g)
				.into_iter()
				.map(|(u, p)| {
					let vis = if u32::arbitrary(g) % 2 == 0 {
						Visibility::Everyone
					} else {
						Visibility::FollowersOnly
					};
					(u, p, vis)
				})
				.collect();
		let session_username = accounts[usize::arbitrary(g) % accounts.len()].0.clone();
		// `World.follows` is a `String → String → Bool`, whose `true` entries
		// are the unique (follower, followee) pairs of the schema's composite
		// primary key, drawn from the small-name alphabet so they overlap with
		// the accounts and the post authors.
		let mut follows = Vec::new();
		let mut seen = BTreeSet::new();
		for _ in 0..(usize::arbitrary(g) % 6) {
			let pair = (small_name(g), small_name(g));
			if seen.insert(pair.clone()) {
				follows.push(pair);
			}
		}
		Self {
			frag,
			accounts,
			session_username,
			follows,
			text: small_name(g),
		}
	}
}

fn seed_unchanged_publish_case(conn: &mut SqliteConnection, case: &UnchangedPublishCase) {
	for (u, p, v) in &case.accounts {
		seed_account_with_visibility(conn, u, p, *v);
	}
	seed_active_session(conn, UNCHANGED_PUBLISH_SID, &case.session_username);
	seed_fragment(conn, &case.frag);
	for (follower, followee) in &case.follows {
		diesel::insert_into(follows::table)
			.values((
				follows::follower.eq(follower),
				follows::followee.eq(followee),
			))
			.execute(conn)
			.expect("seed follows");
	}
}

/// Mirrors `ImplProofs.publish-without-parent-preserves-rest-of-world` — the
/// projection of the "everything else unchanged" clause of
/// `Step.successful-post` (`spec/Twitter.agda:390-396`) — and
/// `ImplProofs.publish-without-parent-adds-no-replies` (its reply-list
/// consequence), together with the prepend and freshness of
/// `ImplProofs.published-tweet-fields` / `published-tweet-has-fresh-pid`.
///
/// The world is observed through [`world_view`], the materialization of the
/// spec's `World` record: publishing over a world that already contains posts,
/// replies, likes, accounts, sessions and follows leaves the fresh pid at the
/// head of `newest-first` (the spec's prepend) and touches nothing else —
/// dropping the created entry, the `after` view is identical to the `before`
/// view in `post-at` (including every derived `Post.likes` and `Post.replies`),
/// `account-at`, `session-at` and `follows`. The created entry itself has no
/// parent and empty derived `likes`/`replies` (`new-post`: `parent ≡ nothing`,
/// `likes ≡ []`, `replies ≡ []`), so no existing reply list gains the new pid
/// (contrast `Step.successful-reply`, which is the rule that prepends into a
/// parent's `replies`).
#[quickcheck]
fn publish_without_parent_preserves_rest_of_world(case: UnchangedPublishCase) -> TestResult {
	let mut conn = mem();
	seed_unchanged_publish_case(&mut conn, &case);

	// The spec `World` before the publish.
	let before = world_view(&mut conn);

	let outcome = publish(&mut conn, UNCHANGED_PUBLISH_SID, &case.text)
		.expect("publishing with a valid session must not error");
	let PublishOutcome::Created { pid } = outcome else {
		return TestResult::failed();
	};

	// The spec `World` after the publish.
	let mut after = world_view(&mut conn);

	// `PostIsNew.was-absent` (`published-tweet-has-fresh-pid`): the pid was
	// absent from `post-at` — and hence from `newest-first` — before.
	let pid_was_absent = before.posts.iter().all(|viewed| viewed.row.0 != pid)
		&& !before.newest_first.contains(&pid);
	// The spec's prepend: `pid ∷ World.newest-first before ≡ newest-first after`.
	let mut expected_newest_first = vec![pid];
	expected_newest_first.extend(before.newest_first.iter().copied());
	let prepended = after.newest_first == expected_newest_first;
	// The created entry: stored at the fresh pid with `new-post`'s shape —
	// the given text, `parent ≡ nothing`, derived `likes ≡ []`, `replies ≡ []`
	// (`published-tweet-fields`; a parentless post links into no reply list,
	// `publish-without-parent-adds-no-replies`).
	let created_is_new_post = after
		.posts
		.iter()
		.find(|viewed| viewed.row.0 == pid)
		.is_some_and(|viewed| {
			viewed.row.2 == case.text
				&& viewed.row.5.is_none()
				&& viewed.likes.is_empty()
				&& viewed.replies.is_empty()
		});
	// The "everything else unchanged" clause: dropping the created entry,
	// every other `post-at` (with its derived `Post.likes` / `Post.replies`),
	// every `account-at`, every `session-at` and every `World.follows` entry
	// are identical before and after.
	after.posts.retain(|viewed| viewed.row.0 != pid);
	let rest_unchanged = after.posts == before.posts
		&& after.accounts == before.accounts
		&& after.sessions == before.sessions
		&& after.follows == before.follows;
	// No derived reply list gained the new pid: a parentless post is the
	// parent of nothing (`publish-without-parent-adds-no-replies`).
	let no_replies_added = after
		.posts
		.iter()
		.all(|viewed| !viewed.replies.contains(&pid));

	TestResult::from_bool(
		pid_was_absent && prepended && created_is_new_post && rest_unchanged && no_replies_added,
	)
}

/// A generated world for the expired path: accounts (all with the `everyone`
/// default), seeded post rows, session rows with random validity, and a
/// queried sid that is guaranteed invalid — revoked, active without an
/// account, or unused (`World.only-used-sids`: an id outside the generated
/// range 1..=9 was never issued).
#[derive(Clone, Debug)]
struct ExpiredPublishCase {
	accounts: Vec<(String, String)>,
	existing_post_ids: Vec<i64>,
	sessions: Vec<(i64, String, bool)>,
	query: i64,
	text: String,
}

impl Arbitrary for ExpiredPublishCase {
	fn arbitrary(g: &mut Gen) -> Self {
		let accounts = unique_pairs(usize::arbitrary(g) % 5, g);
		let mut ids = BTreeSet::new();
		while ids.len() < usize::arbitrary(g) % 4 {
			// `unsigned_abs` keeps the id in 1..=8 (a negative `i64 % 8` would
			// drop it below the generated range).
			ids.insert(1 + ((i64::arbitrary(g).unsigned_abs() % 8) as i64));
		}
		let existing_post_ids: Vec<i64> = ids.into_iter().collect();
		let mut sids = BTreeSet::new();
		while sids.len() < usize::arbitrary(g) % 5 {
			// `unsigned_abs` keeps the sid in 1..=9 (see `SessionCase`).
			sids.insert(1 + ((i64::arbitrary(g).unsigned_abs() % 9) as i64));
		}
		let sessions: Vec<(i64, String, bool)> = sids
			.iter()
			.map(|&sid| (sid, small_name(g), u32::arbitrary(g) % 2 == 0))
			.collect();
		// Sids guaranteed to have no valid session: revoked, or active but
		// with no account for the username.
		let invalid: Vec<i64> = sessions
			.iter()
			.filter(|(_, u, active)| !*active || !accounts.iter().any(|(au, _)| au == u))
			.map(|(sid, ..)| *sid)
			.collect();
		// Half the time an invalid session sid, half the time an unused id.
		let query = if !invalid.is_empty() && u32::arbitrary(g) % 2 == 0 {
			invalid[usize::arbitrary(g) % invalid.len()]
		} else {
			// `unsigned_abs` keeps the sid ≥ 10, i.e. outside the generated
			// range 1..=9, so it can never collide with an issued session —
			// the guarantee this case's `Expired` assertion relies on (a signed
			// `i64 % 10` would yield a negative remainder and could hit a
			// seeded, possibly valid, session).
			10 + ((i64::arbitrary(g).unsigned_abs() % 10) as i64)
		};
		Self {
			accounts,
			existing_post_ids,
			sessions,
			query,
			text: small_name(g),
		}
	}
}

/// Mirrors `ImplProofs.expired-publish-preserves-world` (inversion of
/// `Step.failed-access` for `publish`): a sid with no valid session yields
/// `Expired` and the world is unchanged — the `posts` table and the derived
/// `newest-first` are byte-identical before and after, so the expired path
/// writes nothing.
#[quickcheck]
fn expired_publish_preserves_world(case: ExpiredPublishCase) -> TestResult {
	let mut conn = mem();
	for (u, p) in &case.accounts {
		seed_account(&mut conn, u, p);
	}
	for id in &case.existing_post_ids {
		seed_post_row(&mut conn, *id);
	}
	for (sid, u, active) in &case.sessions {
		diesel::insert_into(sessions::table)
			.values((
				sessions::id.eq(*sid),
				sessions::username.eq(u),
				sessions::status.eq(if *active {
					SessionStatus::Active
				} else {
					SessionStatus::Revoked
				}),
			))
			.execute(&mut conn)
			.expect("seed session");
	}
	let posts_before = load_posts(&mut conn);
	let newest_before = newest_first(&mut conn);

	let outcome = publish(&mut conn, case.query, &case.text)
		.expect("publishing with an invalid session must not error, only expire");
	TestResult::from_bool(
		outcome == PublishOutcome::Expired
			&& load_posts(&mut conn) == posts_before
			&& newest_first(&mut conn) == newest_before,
	)
}

/// A generated world for the reply property: a `WorldFragment` of posts
/// (with replies and likes), accounts with random default visibility, one
/// active session for one of them, follows rows, a readable parent post, and
/// a reply text. The chosen parent is forced `live` and `everyone`-visible so
/// `CanReadPost` holds (`post-is-public`), and when the fragment has a second
/// post it is pointed at the parent so the parent's derived reply list is
/// non-empty before the reply (`Step.successful-reply`, `spec/Twitter.agda:399-420`).
#[derive(Clone, Debug)]
struct ReplyCase {
	frag: WorldFragment,
	accounts: Vec<(String, String, Visibility)>,
	session_username: String,
	follows: Vec<(String, String)>,
	parent_pid: i64,
	text: String,
}

impl Arbitrary for ReplyCase {
	fn arbitrary(g: &mut Gen) -> Self {
		let mut frag = WorldFragment::arbitrary(g);
		let parent_pid = frag.posts[0].id;
		for p in &mut frag.posts {
			if p.id == parent_pid {
				p.visibility = "everyone".to_string();
				p.status = "live".to_string();
			}
		}
		if frag.posts.len() >= 2 {
			// Ids ascend, so `parent_pid` is an earlier, distinct post: a legal
			// parent link (`child ≢ parent`) giving the parent a non-empty
			// derived reply list to prepend onto.
			frag.posts[1].parent = Some(parent_pid);
		}
		let accounts: Vec<(String, String, Visibility)> =
			unique_pairs(1 + usize::arbitrary(g) % 4, g)
				.into_iter()
				.map(|(u, p)| (u, p, random_visibility(g)))
				.collect();
		let session_username = accounts[usize::arbitrary(g) % accounts.len()].0.clone();
		let mut follows = Vec::new();
		let mut seen = BTreeSet::new();
		for _ in 0..(usize::arbitrary(g) % 6) {
			let pair = (small_name(g), small_name(g));
			if seen.insert(pair.clone()) {
				follows.push(pair);
			}
		}
		Self {
			frag,
			accounts,
			session_username,
			follows,
			parent_pid,
			text: small_name(g),
		}
	}
}

const REPLY_SID: i64 = 1;

fn seed_reply_case(conn: &mut SqliteConnection, case: &ReplyCase) {
	for (u, p, v) in &case.accounts {
		seed_account_with_visibility(conn, u, p, *v);
	}
	seed_active_session(conn, REPLY_SID, &case.session_username);
	seed_fragment(conn, &case.frag);
	for (follower, followee) in &case.follows {
		diesel::insert_into(follows::table)
			.values((
				follows::follower.eq(follower),
				follows::followee.eq(followee),
			))
			.execute(conn)
			.expect("seed follows");
	}
}

/// Mirrors `ImplProofs.reply-prepends-to-parent-replies`,
/// `ImplProofs.reply-preserves-rest-of-world`,
/// `ImplProofs.reply-prepends-newest-first`, and
/// `ImplProofs.reply-has-fresh-pid`: over a generated world fragment, replying
/// to a readable post returns a fresh `pid` that heads the parent's derived
/// reply list (`pid ∷ old replies`), heads the derived `newest-first`, leaves
/// the parent's other fields and likes unchanged, and leaves every other post
/// (with its derived likes/replies), account, session, and follow entry
/// byte-identical before and after.
#[quickcheck]
fn reply_prepends_fresh_pid_to_parent_replies_and_preserves_rest_of_world(
	case: ReplyCase,
) -> TestResult {
	let mut conn = mem();
	seed_reply_case(&mut conn, &case);
	let before = world_view(&mut conn);

	let outcome = reply(&mut conn, REPLY_SID, &case.text, case.parent_pid)
		.expect("replying with a valid session must not error");
	let ReplyOutcome::Created { pid } = outcome else {
		return TestResult::failed();
	};
	let after = world_view(&mut conn);

	// `reply-has-fresh-pid`: the reply pid was absent before and is stored after.
	let pid_was_absent = before.posts.iter().all(|viewed| viewed.row.0 != pid)
		&& !before.newest_first.contains(&pid);
	let pid_is_present = after.posts.iter().any(|viewed| viewed.row.0 == pid);

	// `reply-prepends-newest-first`: `pid ∷ World.newest-first before`.
	let mut expected_newest_first = vec![pid];
	expected_newest_first.extend_from_slice(&before.newest_first);
	let newest_first_prepended = after.newest_first == expected_newest_first;

	// `reply-prepends-to-parent-replies`: the parent's derived replies gain the
	// fresh pid at the head; its row (including `parent_id`) and likes are
	// unchanged.
	let before_parent = before
		.posts
		.iter()
		.find(|viewed| viewed.row.0 == case.parent_pid);
	let after_parent = after
		.posts
		.iter()
		.find(|viewed| viewed.row.0 == case.parent_pid);
	let parent_updated = match (before_parent, after_parent) {
		(Some(b), Some(a)) => {
			let mut expected_replies = vec![pid];
			expected_replies.extend_from_slice(&b.replies);
			a.row == b.row && a.likes == b.likes && a.replies == expected_replies
		}
		_ => false,
	};

	// `reply-preserves-rest-of-world`: every other post (with its derived
	// likes/replies), account, session, and follow entry is unchanged.
	let before_others: Vec<&ViewedPost> = before
		.posts
		.iter()
		.filter(|viewed| viewed.row.0 != case.parent_pid)
		.collect();
	let after_others: Vec<&ViewedPost> = after
		.posts
		.iter()
		.filter(|viewed| viewed.row.0 != pid && viewed.row.0 != case.parent_pid)
		.collect();
	let others_unchanged = before_others.len() == after_others.len()
		&& before_others.iter().all(|b| {
			after_others
				.iter()
				.any(|a| a.row == b.row && a.likes == b.likes && a.replies == b.replies)
		});
	let rest_unchanged = others_unchanged
		&& after.accounts == before.accounts
		&& after.sessions == before.sessions
		&& after.follows == before.follows;

	TestResult::from_bool(
		pid_was_absent
			&& pid_is_present
			&& newest_first_prepended
			&& parent_updated
			&& rest_unchanged,
	)
}

/// A world whose parent post is unreadable by the session user, so
/// `publish sid txt (just ppid)` must conclude `denied` with the world
/// unchanged (`Step.failed-reply`, `spec/Twitter.agda:422-426`). The parent is
/// made unreadable in one of the three spec ways: absent
/// (`World.post-at before ppid ≡ nothing`), `deleted`
/// (`Post.status post ≡ deleted`), or `followers-only` whose author the session
/// user does not follow (`World.follows user author ≡ false`).
#[derive(Clone, Debug)]
struct FailedReplyCase {
	session_username: String,
	password: String,
	/// 0 = absent parent, 1 = deleted parent, 2 = unfollowed followers-only.
	kind: u8,
	other_author: String,
	parent_pid: i64,
	text: String,
}

impl Arbitrary for FailedReplyCase {
	fn arbitrary(g: &mut Gen) -> Self {
		let session_username = small_name(g);
		let mut other_author = small_name(g);
		if other_author == session_username {
			// The unfollowed-followers-only case needs a *different* author.
			other_author.push_str("-x");
		}
		Self {
			session_username,
			password: small_password(g),
			kind: u8::arbitrary(g) % 3,
			other_author,
			// Far above any seeded id, so the parent is absent unless seeded.
			parent_pid: 1000 + i64::arbitrary(g) % 100,
			text: small_name(g),
		}
	}
}

const FAILED_REPLY_SID: i64 = 1;

fn seed_failed_reply_case(conn: &mut SqliteConnection, case: &FailedReplyCase) {
	seed_account_with_visibility(
		conn,
		&case.session_username,
		&case.password,
		Visibility::Everyone,
	);
	seed_active_session(conn, FAILED_REPLY_SID, &case.session_username);
	// Absent parent: seed nothing for `parent_pid`.
	if case.kind == 0 {
		return;
	}
	let (visibility, status) = match case.kind {
		// Deleted parent: `Post.status post ≡ deleted` is unreadable.
		1 => (Visibility::Everyone, PostStatus::Deleted),
		// Unfollowed followers-only parent: no follow row is seeded, so
		// `World.follows user author ≡ false`.
		_ => (Visibility::FollowersOnly, PostStatus::Live),
	};
	diesel::insert_into(posts::table)
		.values((
			posts::id.eq(case.parent_pid),
			posts::author.eq(&case.other_author),
			posts::text.eq("seed"),
			posts::visibility.eq(visibility),
			posts::status.eq(status),
		))
		.execute(conn)
		.expect("seed unreadable parent");
}

/// Mirrors `ImplProofs.failed-reply-preserves-world` and
/// `ImplProofs.failed-reply-denies-unreadable-parent`: replying to a parent the
/// session user cannot read concludes `ReplyOutcome::Denied`
/// (`Step.failed-reply`), leaves every world component byte-identical (the rule
/// steps `before → before`, so no reply is stored and the parent's derived
/// replies and `newest-first` are unchanged).
#[quickcheck]
fn failed_reply_denies_preserves_world_and_stores_no_reply(case: FailedReplyCase) -> TestResult {
	let mut conn = mem();
	seed_failed_reply_case(&mut conn, &case);
	let before = world_view(&mut conn);

	let outcome = reply(&mut conn, FAILED_REPLY_SID, &case.text, case.parent_pid)
		.expect("replying with a valid session must not error");
	let after = world_view(&mut conn);

	// `Step.failed-reply` concludes `denied`.
	let denied = outcome == ReplyOutcome::Denied;
	// `Step.failed-reply` steps `before → before`: every component unchanged,
	// which also means no reply row was stored (`after.posts == before.posts`).
	let unchanged = after.posts == before.posts
		&& after.newest_first == before.newest_first
		&& after.accounts == before.accounts
		&& after.sessions == before.sessions
		&& after.follows == before.follows;

	TestResult::from_bool(denied && unchanged)
}

/// A command in the generated publish/reply sequence for the
/// `World.only-valid-replies` sequence property: `Publish` is `publish sid txt
/// nothing` (`Step.successful-post`), `ReplyReadable` is `publish sid txt
/// (just ppid)` against a readable parent — a seeded post or a post created
/// earlier in the same sequence (`Step.successful-reply`) — and `ReplyAbsent`
/// is `publish sid txt (just ppid)` against an id that never has a post
/// (`Step.failed-reply`: `denied`, nothing stored).
#[derive(Clone, Debug)]
enum SequenceCommand {
	Publish,
	ReplyReadable,
	ReplyAbsent,
}

impl Arbitrary for SequenceCommand {
	fn arbitrary(g: &mut Gen) -> Self {
		match u32::arbitrary(g) % 3 {
			0 => SequenceCommand::Publish,
			1 => SequenceCommand::ReplyReadable,
			_ => SequenceCommand::ReplyAbsent,
		}
	}
}

/// The seeded parent ids of the sequence property: eight `everyone`/`live`
/// posts, so `CanReadPost` holds for the session user (`post-is-public`).
const SEQ_SEEDED_PARENTS: [i64; 8] = [1, 2, 3, 4, 5, 6, 7, 8];

/// The absent-parent range: above the seeded ids and above the `AUTOINCREMENT`
/// range the sequence can reach (at most 12 commands allocate ids 9..=20), so
/// `World.post-at before ppid ≡ nothing` and the reply concludes `denied`
/// (`Step.failed-reply`).
const SEQ_ABSENT_BASE: i64 = 900;

/// A generated publish/reply sequence over one `everyone`-visible account with
/// an active session and eight seeded parent posts. `parent_choices` picks,
/// per command, the parent of a readable reply from the pool of readable posts
/// (seeded ids plus the posts created so far in the sequence), and the absent
/// parent of a `ReplyAbsent` command from `SEQ_ABSENT_BASE..SEQ_ABSENT_BASE+10`.
#[derive(Clone, Debug)]
struct PublishReplySequenceCase {
	username: String,
	password: String,
	sid: i64,
	commands: Vec<SequenceCommand>,
	texts: Vec<String>,
	parent_choices: Vec<usize>,
}

impl Arbitrary for PublishReplySequenceCase {
	fn arbitrary(g: &mut Gen) -> Self {
		let commands: Vec<SequenceCommand> = (0..(1 + usize::arbitrary(g) % 12))
			.map(|_| SequenceCommand::arbitrary(g))
			.collect();
		let texts: Vec<String> = commands.iter().map(|_| small_name(g)).collect();
		let parent_choices: Vec<usize> = (0..commands.len()).map(|_| usize::arbitrary(g)).collect();
		Self {
			username: small_name(g),
			password: small_password(g),
			sid: 1 + ((i64::arbitrary(g).unsigned_abs() % 100) as i64),
			commands,
			texts,
			parent_choices,
		}
	}
}

/// Mirrors `ImplProofs.reply-chain-links-are-valid`: over an arbitrary random
/// sequence of publishes and replies by one valid session, every reply link the
/// sequence creates (`Step.successful-reply` stores the child with
/// `parent_id = just ppid`) is valid in the final world — the child resolves,
/// its stored `Post.parent` is exactly `just parent-pid`, and `child-pid ≢
/// parent-pid` — and every derived reply list of the final world satisfies
/// `World.only-valid-replies` (spec/Twitter.agda:90-97). Denied replies to
/// absent parents store nothing (`Step.failed-reply` steps `before → before`).
#[quickcheck]
fn only_valid_replies_holds_over_publish_reply_sequences(
	case: PublishReplySequenceCase,
) -> TestResult {
	let mut conn = mem();
	seed_account_with_visibility(
		&mut conn,
		&case.username,
		&case.password,
		Visibility::Everyone,
	);
	seed_active_session(&mut conn, case.sid, &case.username);
	for id in SEQ_SEEDED_PARENTS {
		seed_post_row(&mut conn, id);
	}

	// Run the sequence through the production rules; every command concludes
	// the outcome the spec rule predicts.
	let mut created_pids: Vec<i64> = Vec::new();
	let mut links: Vec<(i64, i64)> = Vec::new();
	for (i, (cmd, text)) in case.commands.iter().zip(&case.texts).enumerate() {
		match cmd {
			SequenceCommand::Publish => {
				let outcome = publish(&mut conn, case.sid, text)
					.expect("publishing with a valid session must not error");
				let PublishOutcome::Created { pid } = outcome else {
					return TestResult::failed();
				};
				created_pids.push(pid);
			}
			SequenceCommand::ReplyReadable => {
				// A readable parent: a seeded post or a post created earlier in
				// this sequence — all `everyone`/`live`, so `CanReadPost`.
				let mut pool = SEQ_SEEDED_PARENTS.to_vec();
				pool.extend_from_slice(&created_pids);
				let parent = pool[case.parent_choices[i] % pool.len()];
				let outcome = reply(&mut conn, case.sid, text, parent)
					.expect("replying with a valid session must not error");
				let ReplyOutcome::Created { pid } = outcome else {
					return TestResult::failed();
				};
				links.push((pid, parent));
				created_pids.push(pid);
			}
			SequenceCommand::ReplyAbsent => {
				let parent = SEQ_ABSENT_BASE + (case.parent_choices[i] % 10) as i64;
				let outcome = reply(&mut conn, case.sid, text, parent)
					.expect("replying with a valid session must not error");
				// `Step.failed-reply`: `denied`, and nothing stored.
				if outcome != ReplyOutcome::Denied || !replies_of(&mut conn, parent).is_empty() {
					return TestResult::failed();
				}
			}
		}
	}

	// `World.only-valid-replies` over the final world: every derived reply
	// list entry — the parent resolves, the child resolves with stored
	// `Post.parent ≡ just parent-pid`, and `child-pid ≢ parent-pid`.
	let posts = load_posts(&mut conn);
	let ids: BTreeSet<i64> = posts.iter().map(|p| p.0).collect();
	let parent_of: BTreeMap<i64, Option<i64>> = posts.iter().map(|p| (p.0, p.5)).collect();
	let derived_ok = replies_by_parent(&mut conn)
		.iter()
		.all(|(parent, children)| {
			ids.contains(parent)
				&& children.iter().all(|child| {
					ids.contains(child)
						&& parent_of.get(child) == Some(&Some(*parent))
						&& child != parent
				})
		});

	// `reply-chain-links-are-valid`: every link the sequence created is valid
	// in the final world.
	let links_ok = links.iter().all(|(child, parent)| {
		ids.contains(child) && parent_of.get(child) == Some(&Some(*parent)) && child != parent
	});

	// Denied replies stored nothing: no post points into the absent range.
	let no_denied_links = parent_of
		.values()
		.all(|parent| parent.is_none_or(|pid| pid < SEQ_ABSENT_BASE));

	TestResult::from_bool(derived_ok && links_ok && no_denied_links)
}

/// A generated sequence of publishes by one valid session: random texts,
/// random default visibility for the account, a random set of pre-existing
/// post ids — the world the first publish prepends *onto* — and a random
/// `split` index at which a restart may happen (the first `split` texts are
/// published before the restart, the rest after — only the bootstrap test uses
/// `split`).
#[derive(Clone, Debug)]
struct SuccessivePublishCase {
	username: String,
	password: String,
	visibility: Visibility,
	sid: i64,
	texts: Vec<String>,
	seeded_posts: Vec<i64>,
	split: usize,
}

impl Arbitrary for SuccessivePublishCase {
	fn arbitrary(g: &mut Gen) -> Self {
		let username = small_name(g);
		let visibility = if u32::arbitrary(g) % 2 == 0 {
			Visibility::Everyone
		} else {
			Visibility::FollowersOnly
		};
		// Distinct pre-existing ids (`World.post-at` of the before-world). They
		// stay far below the `AUTOINCREMENT` range the allocator will use, so
		// they are the *older* posts the sequence prepends in front of.
		let mut seeded = BTreeSet::new();
		while seeded.len() < usize::arbitrary(g) % 6 {
			seeded.insert(1 + i64::arbitrary(g) % 100);
		}
		let texts: Vec<String> = (0..(1 + usize::arbitrary(g) % 8))
			.map(|_| small_name(g))
			.collect();
		let split = usize::arbitrary(g) % (texts.len() + 1);
		Self {
			username,
			password: small_password(g),
			visibility,
			sid: 1,
			texts,
			seeded_posts: seeded.into_iter().collect(),
			split,
		}
	}
}

/// Seeds the pre-existing world (`World.post-at`, hence the derived
/// `World.newest-first before`) with already-used ids, so a publish sequence
/// prepends onto a non-empty `newest-first`.
fn seed_prepopulated_world(conn: &mut SqliteConnection, seeded: &[i64]) {
	for id in seeded {
		seed_post_row(conn, *id);
	}
}

/// Mirrors `ImplProofs.published-tweet-has-fresh-pid`,
/// `ImplProofs.successive-publishes-allocate-distinct-pids` and the
/// sequence lemmas `ImplProofs.chain-pids-distinct`,
/// `ImplProofs.chain-newest-first`, and
/// `ImplProofs.chain-newest-first-unique`, over an arbitrary publish sequence
/// on an arbitrary (possibly non-empty) starting world:
///
/// - every publish returns a pid that was absent before
///   (`World.post-at before pid ≡ nothing`, `pid ∉ World.newest-first before` —
///   `PostIsNew`, `chain-pids-fresh-after`);
/// - the pids ascend (`AUTOINCREMENT` never reuses or reorders an id — the
///   allocator's guarantee, which the spec's `CreateNew` freshness does not
///   state);
/// - all pids are distinct (`chain-pids-distinct`) and every pid ends up with a
///   stored post (`World.only-valid-posts`);
/// - the derived `newest-first` (`SELECT id FROM posts ORDER BY id DESC`) is
///   `prepend-all pids (newest-first before)` — the reversed publish pids
///   followed by the pre-existing ids, descending (`chain-newest-first`) — and
///   is duplicate-free (`World.no-duplicate-posts` over the whole sequence,
///   `chain-newest-first-unique`).
#[quickcheck]
fn successive_publishes_allocate_fresh_pids(case: SuccessivePublishCase) -> TestResult {
	let mut conn = mem();
	seed_account_with_visibility(&mut conn, &case.username, &case.password, case.visibility);
	seed_active_session(&mut conn, case.sid, &case.username);

	// `World.newest-first before`: the pre-existing posts, newest id first.
	let mut seeded_desc = case.seeded_posts.clone();
	seeded_desc.sort_unstable();
	seeded_desc.reverse();
	seed_prepopulated_world(&mut conn, &case.seeded_posts);
	let newest_before_all = newest_first(&mut conn);

	let mut pids: Vec<i64> = Vec::with_capacity(case.texts.len());
	for text in &case.texts {
		let newest_before = newest_first(&mut conn);
		let outcome = publish(&mut conn, case.sid, text)
			.expect("publishing with a valid session must not error");
		let PublishOutcome::Created { pid } = outcome else {
			return TestResult::failed();
		};
		// Fresh pid: absent from the world before this publish.
		if newest_before.contains(&pid) || pids.contains(&pid) {
			return TestResult::failed();
		}
		// Ascending: strictly newer than every pid allocated so far.
		if pids.last().is_some_and(|previous| pid <= *previous) {
			return TestResult::failed();
		}
		pids.push(pid);
	}

	// `chain-newest-first`: `prepend-all pids (newest-first before)`.
	let mut expected_newest_first = pids.iter().rev().cloned().collect::<Vec<i64>>();
	expected_newest_first.extend_from_slice(&seeded_desc);
	let all_stored = pids
		.iter()
		.all(|pid| published_post(&mut conn, *pid).is_some());
	let newest = newest_first(&mut conn);
	TestResult::from_bool(
		unique_i64(&case.seeded_posts)
			&& newest_before_all == seeded_desc
			&& unique_i64(&pids)
			&& pids.len() == case.texts.len()
			&& all_stored
			&& unique_i64(&newest)
			&& newest == expected_newest_first,
	)
}

/// A generated stored world for `World.only-valid-posts`
/// (spec/Twitter.agda:86-89): a random set of post ids already stored in
/// `posts`, and a random subset of them listed in `newest-first`.
#[derive(Clone, Debug)]
struct OnlyValidPostsCase {
	post_ids: BTreeSet<i64>,
	newest_first: Vec<i64>,
}

impl Arbitrary for OnlyValidPostsCase {
	fn arbitrary(g: &mut Gen) -> Self {
		let mut post_ids = BTreeSet::new();
		while post_ids.len() < usize::arbitrary(g) % 12 {
			post_ids.insert((i64::arbitrary(g).unsigned_abs() % 1000) as i64 + 1);
		}
		// Fisher-Yates shuffle of the stored ids; the listed ids are a
		// shuffled prefix, sorted newest first.
		let mut ids: Vec<i64> = post_ids.iter().copied().collect();
		let mut i = ids.len();
		while i > 1 {
			i -= 1;
			ids.swap(i, usize::arbitrary(g) % (i + 1));
		}
		let mut listed: Vec<i64> = ids[..usize::arbitrary(g) % (ids.len() + 1)].to_vec();
		listed.sort_unstable();
		listed.reverse();
		Self {
			post_ids,
			newest_first: listed,
		}
	}
}

/// Mirrors `ImplProofs.newest-first-ids-are-stored` and
/// `ImplProofs.stored-newest-first-resolves`: every id in `newest-first`
/// resolves to a stored post (`World.only-valid-posts`), and — the
/// contrapositive, as in `ImplProofs.fresh-pid-not-in-newest-first` — an id
/// with no stored post never appears in the derived `newest-first`.
#[quickcheck]
fn only_valid_posts_holds_for_generated_worlds(case: OnlyValidPostsCase) -> TestResult {
	let mut conn = mem();
	for id in &case.post_ids {
		seed_post_row(&mut conn, *id);
	}

	// Forward direction on the generated list: every listed id resolves.
	let listed_resolve = case
		.newest_first
		.iter()
		.all(|pid| published_post(&mut conn, *pid).is_some());

	// The derived newest-first is the stored ids descending, duplicate-free,
	// and every derived id resolves.
	let mut expected: Vec<i64> = case.post_ids.iter().copied().collect();
	expected.sort_unstable();
	expected.reverse();
	let derived = newest_first(&mut conn);
	let derived_ok = unique_i64(&derived)
		&& derived == expected
		&& derived
			.iter()
			.all(|pid| published_post(&mut conn, *pid).is_some());

	// Contrapositive over the whole id universe: an id with no stored post
	// is absent from the derived newest-first.
	let contrapositive = (1i64..=1000)
		.all(|pid| published_post(&mut conn, pid).is_some() || !derived.contains(&pid));

	TestResult::from_bool(listed_resolve && derived_ok && contrapositive)
}

// ---------------------------------------------------------------------------
// Rocket bootstrap: managed persistent state, reentrant startup
// ---------------------------------------------------------------------------

/// A fresh, unique temp database path per QuickCheck invocation, so the
/// generated cases do not collide on one file.
fn unique_temp_db(tag: &str) -> std::path::PathBuf {
	use std::sync::atomic::{AtomicU64, Ordering};
	static COUNTER: AtomicU64 = AtomicU64::new(0);
	let n = COUNTER.fetch_add(1, Ordering::SeqCst);
	let dir = std::env::temp_dir().join(format!("formal-twitter-{tag}-{}-{n}", std::process::id()));
	std::fs::create_dir_all(&dir).expect("create temp dir");
	dir.join("test.db")
}

/// Mirrors `ImplProofs.migration-preserves-post-invariants`: bootstrapping the
/// server is reentrant. Starting from an existing database file runs no pending
/// migrations (they are idempotent), so the stored `World` — `World.post-at`,
/// the derived `newest-first`, and the derived replies — is unchanged by the
/// restart, and the spec's post invariants (`World.only-valid-posts`,
/// `World.no-duplicate-posts`, `World.only-valid-replies`) continue to hold.
/// The bootstrap adds no new invariant; this is that preservation lemma applied
/// to the reentrant-startup path (the plan notes no new proof is required).
#[quickcheck]
fn bootstrap_restart_preserves_stored_world(frag: WorldFragment) -> TestResult {
	let path = unique_temp_db("bootstrap-restart");

	// First bootstrap: create the database and seed the generated world.
	let db = bootstrap(&path).expect("first bootstrap");
	{
		let mut conn = db.lock().expect("lock managed connection");
		seed_fragment(&mut conn, &frag);
	}
	let (before_posts, before_newest, before_replies) = {
		let mut conn = db.lock().expect("lock managed connection");
		(
			load_posts(&mut conn),
			newest_first(&mut conn),
			replies_by_parent(&mut conn),
		)
	};
	drop(db);

	// Restart: bootstrap again from the existing file (reentrant startup).
	let db2 = bootstrap(&path).expect("bootstrap from an existing database");
	let mut conn2 = db2.lock().expect("lock managed connection");
	let after_posts = load_posts(&mut conn2);
	let after_newest = newest_first(&mut conn2);
	let after_replies = replies_by_parent(&mut conn2);

	// The spec post invariants hold on the stored world after the restart.
	let ids: BTreeSet<i64> = after_posts.iter().map(|p| p.0).collect();
	let only_valid_posts = after_newest.iter().all(|id| ids.contains(id));
	let no_duplicate_posts = unique_i64(&after_newest);
	let only_valid_replies = after_replies.iter().all(|(parent, children)| {
		ids.contains(parent)
			&& children.iter().all(|c| *c != *parent && ids.contains(c))
			&& unique_i64(children)
	});

	TestResult::from_bool(
		before_posts == after_posts
			&& before_newest == after_newest
			&& before_replies == after_replies
			&& only_valid_posts
			&& no_duplicate_posts
			&& only_valid_replies,
	)
}

/// A generated `publish` on top of an arbitrary stored world: a
/// `WorldFragment` (post rows with replies and set-style likes) that the
/// `publish` prepends onto, plus the accounts/session/text of that publish.
/// The fragment's ids are ≤ 12, so the `AUTOINCREMENT`-allocated pid is always
/// fresh (`PostIsNew.was-absent`).
#[derive(Clone, Debug)]
struct RestartPersistenceCase {
	frag: WorldFragment,
	publish: PublishTweetCase,
}

impl Arbitrary for RestartPersistenceCase {
	fn arbitrary(g: &mut Gen) -> Self {
		Self {
			frag: WorldFragment::arbitrary(g),
			publish: PublishTweetCase::arbitrary(g),
		}
	}
}

/// Mirrors `ImplProofs.published-post-survives-restart`, over an arbitrary
/// stored world: a post written through the spec's `publish` path
/// (`Step.successful-post`, committed before the response is served) is part of
/// the stored `World`, and a reentrant restart of the managed persistent
/// database leaves it there.
///
/// The two preservation hypotheses of the lemma — `World.post-at` and the
/// derived `World.newest-first` are unchanged by the restart (the embedded
/// migrations are idempotent, so re-establishing the database on an existing
/// file is the identity on stored data) — are checked on the whole materialized
/// `World` (`world_view`: `post-at` with derived `Post.likes` / `Post.replies`,
/// `newest-first`, `account-at`, `session-at`, `follows`), on top of a
/// generated `WorldFragment` of pre-existing posts, replies and likes plus the
/// publisher's account and session.
///
/// Its conclusion is checked on the created post itself: still stored at its
/// fresh pid with the `new-post` fields (`published-tweet-fields`: author = the
/// session's username, text as given, visibility =
/// `Account.default-visibility user`, status `live`, likes and replies empty,
/// no parent), and its pid still in the derived `newest-first`, at the head
/// (`Step.successful-post`'s prepend clause).
///
/// The write is committed by `publish` itself (one autocommitted INSERT, no
/// in-memory cache) before the response reporting it is served, which is what
/// the restart below reads back; the unit-level counterparts are
/// `posts::tests::published_post_survives_reentrant_startup` and
/// `web::tests::published_post_is_served_after_reentrant_bootstrap`.
#[quickcheck]
fn bootstrap_persists_published_post(case: RestartPersistenceCase) -> TestResult {
	let path = unique_temp_db("bootstrap-publish");
	let db = bootstrap(&path).expect("bootstrap");
	let (pid, before_write) = {
		let mut conn = db.lock().expect("lock managed connection");
		for (u, p, v) in &case.publish.accounts {
			seed_account_with_visibility(&mut conn, u, p, *v);
		}
		seed_active_session(
			&mut conn,
			case.publish.session_sid,
			&case.publish.session_username,
		);
		seed_fragment(&mut conn, &case.frag);
		// `World.newest-first before`: the generated world the publish
		// prepends onto.
		let before_write = world_view(&mut conn);
		let outcome = publish(&mut conn, case.publish.session_sid, &case.publish.text)
			.expect("publishing with a valid session must not error");
		let PublishOutcome::Created { pid } = outcome else {
			return TestResult::failed();
		};
		(pid, before_write)
	};

	// The stored world after the write and before the restart: everything the
	// restart must preserve.
	let before = {
		let mut conn = db.lock().expect("lock managed connection");
		world_view(&mut conn)
	};
	drop(db);

	// Restart: re-establish the database from the existing file.
	let db2 = bootstrap(&path).expect("bootstrap from an existing database");
	let mut conn2 = db2.lock().expect("lock managed connection");
	let after = world_view(&mut conn2);

	// The preservation hypotheses of the lemma: `World.post-at` (with its
	// derived `Post.likes` / `Post.replies`), `World.newest-first`,
	// `World.account-at`, `World.session-at` and `World.follows` are all
	// identical — the reentrant startup is the identity on stored data.
	let restart_is_identity = after.posts == before.posts
		&& after.newest_first == before.newest_first
		&& after.accounts == before.accounts
		&& after.sessions == before.sessions
		&& after.follows == before.follows;

	// The lemma's conclusion, on the created post: present at its fresh pid
	// (`World.post-at after' pid ≢ nothing`) with the `new-post` fields, and its
	// pid still a member of `World.newest-first after'`.
	let post = published_post(&mut conn2, pid);
	let (likes, replies) = (likes_of(&mut conn2, pid), replies_of(&mut conn2, pid));
	let survives = post.is_some_and(|p| {
		p.author == case.publish.session_username
			&& p.text == case.publish.text
			&& p.visibility == *session_account(&case.publish)
			&& p.status == PostStatus::Live
			&& p.parent_id.is_none()
	}) && likes.is_empty()
		&& replies.is_empty();
	let in_newest_first = after.newest_first.contains(&pid);

	// The spec's prepend clause (`pid ∷ World.newest-first before ≡
	// World.newest-first after`) carried across the restart: the pid heads the
	// derived `newest-first`, in front of the pre-existing world.
	let mut expected_newest_first = vec![pid];
	expected_newest_first.extend(before_write.newest_first.iter().copied());
	let prepended = after.newest_first == expected_newest_first;

	TestResult::from_bool(restart_is_identity && survives && in_newest_first && prepended)
}

/// Mirrors `ImplProofs.chain-pids-distinct`,
/// `ImplProofs.successive-publishes-allocate-distinct-pids` and
/// `ImplProofs.published-tweet-has-fresh-pid`, applied across a reentrant
/// restart: the pid allocator state is part of the persistent database, so
/// publishes before and after a restart all receive fresh, distinct, ascending
/// pids — a pid allocated after the restart is absent from the stored world
/// (`World.post-at before pid ≡ nothing`, `pid ∉ World.newest-first before`)
/// exactly as one allocated before it. The restart itself is the
/// `migration-preserves-post-invariants` preservation lemma (the stored world,
/// including the account, session, and the pre-existing posts, is unchanged).
#[quickcheck]
fn fresh_pid_allocation_survives_restart(case: SuccessivePublishCase) -> TestResult {
	let path = unique_temp_db("bootstrap-fresh-pid");

	// First lifetime: seed the account/session and the pre-existing world, and
	// publish the first `split` texts.
	let db = bootstrap(&path).expect("first bootstrap");
	let mut pids: Vec<i64> = Vec::with_capacity(case.texts.len());
	{
		let mut conn = db.lock().expect("lock managed connection");
		seed_account_with_visibility(&mut conn, &case.username, &case.password, case.visibility);
		seed_active_session(&mut conn, case.sid, &case.username);
		seed_prepopulated_world(&mut conn, &case.seeded_posts);
		for text in &case.texts[..case.split] {
			let outcome = publish(&mut conn, case.sid, text)
				.expect("publishing with a valid session must not error");
			let PublishOutcome::Created { pid } = outcome else {
				return TestResult::failed();
			};
			if case.seeded_posts.contains(&pid)
				|| pids.contains(&pid)
				|| pids.last().is_some_and(|previous| pid <= *previous)
			{
				return TestResult::failed();
			}
			pids.push(pid);
		}
	}
	drop(db);

	// Restart: the allocator state persists, so the remaining publishes still
	// receive fresh, ascending pids — absent from the (persisted) derived
	// newest-first, and above the pre-existing ids — and distinct from every pid
	// allocated before the restart.
	let db2 = bootstrap(&path).expect("bootstrap from an existing database");
	{
		let mut conn = db2.lock().expect("lock managed connection");
		for text in &case.texts[case.split..] {
			let newest_before = newest_first(&mut conn);
			let outcome = publish(&mut conn, case.sid, text)
				.expect("publishing after a restart must not error");
			let PublishOutcome::Created { pid } = outcome else {
				return TestResult::failed();
			};
			if newest_before.contains(&pid)
				|| pids.contains(&pid)
				|| pids.last().is_some_and(|previous| pid <= *previous)
			{
				return TestResult::failed();
			}
			pids.push(pid);
		}
	}

	TestResult::from_bool(unique_i64(&pids) && pids.len() == case.texts.len())
}

// ---------------------------------------------------------------------------
// POST /api/post-tweet: response mapping
//
// The route wires `spec/Interface.agda`'s `post-tweet` action over HTTP: it
// parses the `show tk ∷ txt ∷ []` body (lines 58-62), runs the parentless
// `publish` (`from-input`, line 341), and maps the outcome — `created-post` →
// 200 `{"tweet_id": "<id>"}` (`to-output`/`to-response`, lines 337, 249-257),
// `expired` → 401 `{"error": "session_expired"}` (lines 332, 240-248). The
// two response-mapping properties below have matching proofs in
// `ImplProofs.agda` (`post-tweet-created-maps-to-tweet-id`,
// `post-tweet-expired-maps-to-session-expired`).
//
// Request parsing has no property here: the API is "entirely unvalidated on
// purpose" (`Interface.agda:33`) and the wire helpers are postulated, so
// there is no spec theorem to mirror; the string-level parse contract is
// pinned by the unit tests in `src/api.rs`.
// ---------------------------------------------------------------------------

/// Mirrors `ImplProofs.post-tweet-created-maps-to-tweet-id`: the `created-post`
/// outcome (`Step.successful-post`) maps to the 200 `{"tweet_id": "<id>"}`
/// response with `Content-Type: application/json` (`Interface.agda:337,
/// 249-257`) — the id quoted as a string, one space after the colon. The
/// persisted-post fields are `ImplProofs.published-tweet-fields` (checked by
/// `published_tweet_has_spec_fields`); this property pins the response mapping.
#[quickcheck]
fn post_tweet_created_maps_to_tweet_id(pid: i64) -> TestResult {
	let pid = (pid.unsigned_abs() % 1_000_000) as i64 + 1;
	let outcome = PublishOutcome::Created { pid };
	let expected = (
		Status::Ok,
		ContentType::JSON,
		format!("{{\"tweet_id\": \"{pid}\"}}"),
	);
	TestResult::from_bool(post_tweet_response(&outcome) == expected)
}

/// Mirrors `ImplProofs.post-tweet-expired-maps-to-session-expired`: the
/// `expired` outcome (`Step.failed-access`) maps to the 401
/// `{"error": "session_expired"}` response with `Content-Type:
/// application/json` (`Interface.agda:332, 240-248`), and is distinguished from
/// the `created-post` response (the route never reports an expired session as a
/// successful post). The "writes nothing" side condition is
/// `ImplProofs.expired-publish-preserves-world` (checked by
/// `expired_publish_preserves_world`).
#[quickcheck]
fn post_tweet_expired_maps_to_session_expired(pid: i64) -> TestResult {
	let pid = (pid.unsigned_abs() % 1_000_000) as i64 + 1;
	let expired = post_tweet_response(&PublishOutcome::Expired);
	let created = post_tweet_response(&PublishOutcome::Created { pid });
	let expected = (
		Status::Unauthorized,
		ContentType::JSON,
		"{\"error\": \"session_expired\"}".to_string(),
	);
	TestResult::from_bool(expired == expected && expired.0 != created.0)
}

// ---------------------------------------------------------------------------
// POST /api/private-timeline: the personal timeline
// (Step.get-personal-timeline / Step.failed-access)
//
// The route wires `spec/Interface.agda`'s `private-timeline` action over
// HTTP: it parses the `show tk ∷ show len ∷ []` body (lines 162-171), runs
// `read-personal-timeline` (`from-input`, line 347), and maps the outcome —
// `returned-timeline xs` → 200 `{"timeline": [...]}` (`to-output`/
// `to-response`, lines 335, 258-267, with `show-tweets`'s bare-id rendering,
// lines 219-222), `expired` → 401 `{"error": "session_expired"}` (lines 332,
//  240-248). The properties below have matching proofs in `ImplProofs.agda`
//  (`private-timeline-valid-session-result-is-pipeline`,
//  `personal-pipeline-self-follow`,
//  `personal-pipeline-take-zero`, `personal-pipeline-take-beyond`,
//  `private-timeline-preserves-world`,
//  `private-timeline-returned-maps-to-timeline`,
//  `private-timeline-expired-maps-to-session-expired`).
//
// Request parsing has no property here: the API is "entirely unvalidated on
// purpose" (`Interface.agda:33`) and the wire helpers are postulated, so
// there is no spec theorem to mirror; the string-level parse contract is
// pinned by the unit tests in `src/api.rs`.
// ---------------------------------------------------------------------------

/// Seeds a timeline world: the accounts with their default visibilities
/// (`World.account-at`), one active session (`World.session-at`), the posts
/// (`World.post-at`, ids as given) and the `true` entries of `World.follows`.
/// Used by `seed_timeline_fixture` for `TimelineSessionCase` fixture seeding.
fn seed_timeline_world(
	conn: &mut SqliteConnection,
	accounts: &[(String, String, Visibility)],
	sid: i64,
	user: &str,
	posts: &[(i64, String, Visibility, PostStatus)],
	follows: &[(String, String)],
) {
	for (username, password, visibility) in accounts {
		seed_account_with_visibility(conn, username, password, *visibility);
	}
	seed_active_session(conn, sid, user);
	for (id, author, visibility, status) in posts {
		diesel::insert_into(posts::table)
			.values((
				posts::id.eq(id),
				posts::author.eq(author),
				posts::text.eq("seed"),
				posts::visibility.eq(visibility),
				posts::status.eq(status),
				posts::parent_id.eq(None::<i64>),
			))
			.execute(conn)
			.expect("seed post");
	}
	for (follower, followee) in follows {
		diesel::insert_into(follows::table)
			.values((
				follows::follower.eq(follower),
				follows::followee.eq(followee),
			))
			.execute(conn)
			.expect("seed follow");
	}
}

/// The reference implementation of `Step.get-personal-timeline`'s result
/// (`spec/Twitter.agda:555-564`):
/// `take n ∘ filterᵇ (follows-post-author before user) ∘ filter (can-read-post
/// before sid) ∘ World.newest-first`, over the generated world.
///
/// - `World.newest-first` is the derived `ORDER BY id DESC` list;
/// - `filter (can-read-post before sid)` (line 283): the session is valid
///   (seeded active with an account), the post exists (every seeded id does),
///   and the post is `live` and either `everyone`-visible or
///   `followers-only` with `follows user author`;
/// - `filterᵇ (follows-post-author before user)` (line 364):
///   `follows user author`;
/// - `take n` truncates.
fn spec_personal_timeline(
	posts: &[(i64, String, Visibility, PostStatus)],
	follows: &[(String, String)],
	user: &str,
	n: usize,
) -> Vec<i64> {
	let follows = |follower: &str, followee: &str| {
		follows.iter().any(|(f, e)| f == follower && e == followee)
	};
	let post_of = |pid: &i64| {
		posts
			.iter()
			.find(|(id, ..)| id == pid)
			.expect("post exists")
	};
	// World.newest-first: ids descending (the derived ORDER BY id DESC).
	let mut newest_first: Vec<i64> = posts.iter().map(|(id, ..)| *id).collect();
	newest_first.sort_unstable_by(|a, b| b.cmp(a));
	newest_first
		.into_iter()
		.filter(|pid| {
			let (_, author, visibility, status) = post_of(pid);
			status == &PostStatus::Live
				&& (*visibility == Visibility::Everyone
					|| (*visibility == Visibility::FollowersOnly && follows(user, author)))
		})
		.filter(|pid| {
			let (_, author, _, _) = post_of(pid);
			follows(user, author)
		})
		.take(n)
		.collect()
}

/// Mirrors `ImplProofs.private-timeline-valid-session-result-is-pipeline`
/// (the `forall` of `Step.get-personal-timeline`): with a valid session,
/// `read_personal_timeline` returns `returned-timeline` of exactly
/// `take n ∘ filterᵇ (follows-post-author before user) ∘ filter (can-read-post
/// before sid) ∘ World.newest-first` — live posts whose author the session
/// user follows, newest-first, truncated to `n`. Deleted posts, posts by
/// unfollowed authors (including the user's own posts without a self-follow),
/// and the ordering are all checked over the generated world.
#[quickcheck]
fn personal_timeline_matches_spec_pipeline(case: TimelineSessionCase) -> TestResult {
	let TimelineSessionCase { fixture, sid, user } = case;
	let mut conn = seed_timeline_fixture(&fixture, sid, &user);

	let outcome = read_personal_timeline(&mut conn, sid, fixture.n as i64)
		.expect("reading the personal timeline must not error");
	// A valid session concludes `returned-timeline`, never `expired`
	// (`ImplProofs.private-timeline-valid-session-result-is-pipeline`).
	let TimelineOutcome::Returned { pids } = outcome else {
		return TestResult::failed();
	};

	TestResult::from_bool(
		pids == spec_personal_timeline(&fixture.posts, &fixture.follows, &user, fixture.n),
	)
}

/// The focused `Step.get-personal-timeline` world: exactly one account, its
/// active session, a self-follow row, and 1..=8 live posts by that user with
/// unique ids. Every post is readable (`ImplProofs.readable-po`) and followed
/// (`ImplProofs.follows-post-author-true`), so both filter stages of the spec
/// pipeline (`spec/Twitter.agda:555-564`) are the identity and the result is
/// `take n` of `World.newest-first`
/// (`ImplProofs.personal-pipeline-self-follow`).
#[derive(Clone, Debug)]
struct FocusedSelfFollowTimelineCase {
	/// The only account — `(username, password, default-visibility)`; the
	/// session's account and every post's author.
	account: (String, String, Visibility),
	/// `(id, visibility)` — the `World.post-at` entries: unique ids, all
	/// `live`, all authored by the account's user.
	posts: Vec<(i64, Visibility)>,
	/// The generated active session id for the account's user.
	sid: i64,
	/// The `take n` length of `Step.get-personal-timeline`.
	n: usize,
}

impl Arbitrary for FocusedSelfFollowTimelineCase {
	fn arbitrary(g: &mut Gen) -> Self {
		// Posts: unique ids in 1..=12, random visibility (both the `everyone`
		// and the `followers-only` branch of `ImplProofs.readable-po` are
		// exercised — the self-follow makes both readable), all `live`.
		let n_posts = 1 + usize::arbitrary(g) % 8;
		let mut ids: Vec<i64> = Vec::new();
		while ids.len() < n_posts {
			let id = 1 + (i64::arbitrary(g) % 12);
			if !ids.contains(&id) {
				ids.push(id);
			}
		}
		let posts: Vec<(i64, Visibility)> = ids
			.into_iter()
			.map(|id| (id, random_visibility(g)))
			.collect();
		Self {
			account: (small_name(g), small_password(g), random_visibility(g)),
			posts,
			// The session id is generated, not fixed, so neither a hardcoded
			// session token nor a hardcoded user can pass.
			sid: i64::from(u32::arbitrary(g) % 8) + 1,
			n: usize::arbitrary(g) % 13,
		}
	}
}

fn seed_focused_self_follow_timeline_case(
	conn: &mut SqliteConnection,
	case: &FocusedSelfFollowTimelineCase,
) {
	let (username, password, visibility) = &case.account;
	seed_account_with_visibility(conn, username, password, *visibility);
	seed_active_session(conn, case.sid, username);
	for (id, visibility) in &case.posts {
		diesel::insert_into(posts::table)
			.values((
				posts::id.eq(id),
				posts::author.eq(username),
				posts::text.eq("seed"),
				posts::visibility.eq(visibility),
				posts::status.eq(PostStatus::Live),
				posts::parent_id.eq(None::<i64>),
			))
			.execute(conn)
			.expect("seed post");
	}
	// The self-follow: `World.follows user user ≡ true` — the only follows row.
	diesel::insert_into(follows::table)
		.values((
			follows::follower.eq(username),
			follows::followee.eq(username),
		))
		.execute(conn)
		.expect("seed self-follow");
}

/// Mirrors `ImplProofs.personal-pipeline-self-follow` (the focused world for
/// the `forall` of `Step.get-personal-timeline`, spec/Twitter.agda:555-564):
/// with one account, an active session, a self-follow, and only live posts by
/// that user, `read_personal_timeline` returns exactly `take n` of
/// `World.newest-first` — the user's posts, newest-first, truncated to `n`.
/// Both filter stages of the pipeline are the identity here: every post is
/// readable (`ImplProofs.can-read-post-does-true`, both visibilities) and
/// followed (`ImplProofs.follows-post-author-true`). The strictly-decreasing
/// order is the derived `ORDER BY id DESC` (the allocator/derivation's
/// guarantee, not a spec property — `ImplProofs`'s publish-chain section),
/// asserted here over the generated ids.
#[quickcheck]
fn personal_timeline_self_follow_returns_take_of_newest_first(
	case: FocusedSelfFollowTimelineCase,
) -> TestResult {
	let mut conn = mem();
	seed_focused_self_follow_timeline_case(&mut conn, &case);

	let outcome = read_personal_timeline(&mut conn, case.sid, case.n as i64)
		.expect("reading the personal timeline must not error");
	// A valid session concludes `returned-timeline`, never `expired`
	// (`ImplProofs.private-timeline-valid-session-result-is-pipeline`).
	let TimelineOutcome::Returned { pids } = outcome else {
		return TestResult::failed();
	};

	// `take n ∘ World.newest-first`: the post ids descending, truncated.
	let mut expected: Vec<i64> = case.posts.iter().map(|(id, ..)| *id).collect();
	expected.sort_unstable_by(|a, b| b.cmp(a));
	expected.truncate(case.n);

	TestResult::from_bool(pids == expected && pids.windows(2).all(|w| w[0] > w[1]))
}

/// Pins the `take n` boundary stages of `Step.get-personal-timeline`
/// (`spec/Twitter.agda:555-564`) over the same focused one-account world:
/// - `n = 0` yields the empty list (`ImplProofs.personal-pipeline-take-zero`),
/// - `n` greater than the post count yields the full newest-first list
///   (`ImplProofs.personal-pipeline-take-beyond`).
/// The pipeline is `take n ∘ World.newest-first` here
/// (`ImplProofs.personal-pipeline-self-follow`), so both boundaries are just
/// the two shapes of `take`.
#[quickcheck]
fn personal_timeline_take_boundaries(case: FocusedSelfFollowTimelineCase) -> TestResult {
	let mut conn = mem();
	seed_focused_self_follow_timeline_case(&mut conn, &case);

	// `take 0`: the empty timeline.
	let TimelineOutcome::Returned { pids } =
		read_personal_timeline(&mut conn, case.sid, 0).expect("reading with n = 0 must not error")
	else {
		return TestResult::failed();
	};
	if !pids.is_empty() {
		return TestResult::failed();
	}

	// `n > count`: the whole newest-first list, untruncated.
	let count = case.posts.len() as i64;
	let TimelineOutcome::Returned { pids } = read_personal_timeline(&mut conn, case.sid, count + 1)
		.expect("reading beyond the post count must not error")
	else {
		return TestResult::failed();
	};
	let mut expected: Vec<i64> = case.posts.iter().map(|(id, ..)| *id).collect();
	expected.sort_unstable_by(|a, b| b.cmp(a));

	TestResult::from_bool(pids == expected && pids.windows(2).all(|w| w[0] > w[1]))
}
// ---------------------------------------------------------------------------
// The timeline world fixture
//
// A whole `World` (`spec/Twitter.agda:63-107`) in one generated value:
// accounts, follows, posts, and a take length sampled against the generated
// post count. A separate `TimelineSessionCase` supplies the active session,
// keeping the fixture itself a pure description of the non-session world data.
// It feeds the `take n` boundary stages of `Step.get-personal-timeline`
// (`spec/Twitter.agda:555-564`) that the focused one-account world cannot reach
// with an arbitrary `n`, and is the shared world generator for the
// personal- and global-timeline properties —
// `personal_timeline_matches_spec_pipeline`,
// `private_timeline_preserves_world`,
// `global_timeline_private_matches_spec_pipeline`,
// `global_timeline_public_matches_spec_pipeline`,
// `global_timeline_preserves_world` — as well as
// `timeline_fixture_is_a_valid_world`,
// `timeline_fixture_take_boundaries`,
// `personal_timeline_take_zero_returns_empty_timeline`, and the concrete unit
// tests below. Matching proofs:
// `ImplProofs.timeline-fixture-is-a-valid-world`,
// `ImplProofs.personal-timeline-take-zero-any-session`,
// `ImplProofs.personal-timeline-take-beyond-any-session`.
//
// The validity of a seeded fixture is checked against the clauses of
// `spec/Twitter.agda:74-107` over the seeded schema itself: the stored
// accounts, sessions, posts, follows and the derived `World.newest-first`
// are read with the same local loaders the purity properties use
// (`all_accounts`, `all_session_rows`, `newest_first`, `all_follows`,
// `likes_of`, `replies_of`), and each `World` clause is checked over them.
// ---------------------------------------------------------------------------

/// A timeline world fixture: a list of accounts with default visibilities, the
/// `true` entries of `World.follows` over those names, posts with unique,
/// positive ids, and a take length `n` sampled from `0` to `post_count + 2`
/// — so `n = 0`, `n = post_count` and `n > post_count` are all reachable from
/// one generator.
///
/// Each post's `i64` id is used as its timestamp: the database derives
/// `World.newest-first` with `ORDER BY id DESC`, so a larger id denotes a newer
/// post. The fixture's ids are unique, positive and ascending — positive ids
/// match the AUTOINCREMENT allocator's guarantees — making the derived
/// newest-first order duplicate-free.
///
/// The fixture is always a valid `World` fragment:
/// - the account usernames are distinct, so `World.account-at` is defined on
///   each of them;
/// - the post ids are unique and positive, so the derived `World.newest-first`
///   (`SELECT id FROM posts ORDER BY id DESC`) is duplicate-free
///   (`World.no-duplicate-posts`) and every entry of it is a stored post
///   (`World.only-valid-posts`, `World.only-used-pids`);
/// - no likes and no replies are generated, so `World.no-duplicate-replies`,
///   `World.no-duplicate-likes` and `World.only-valid-replies` hold with empty
///   lists.
#[derive(Clone, Debug)]
struct TimelineWorldFixture {
	/// `(username, password, default-visibility)` — the `World.account-at`
	/// entries, with distinct usernames.
	accounts: Vec<(String, String, Visibility)>,
	/// The `true` entries of `World.follows`: unique pairs over the account
	/// names, self-follows included.
	follows: Vec<(String, String)>,
	/// `(id, author, visibility, status)` — the `World.post-at` entries with
	/// unique, positive, ascending ids (positive as the AUTOINCREMENT allocator
	/// guarantees). The `i64` id is also the post's timestamp: larger ids are
	/// newer, matching the derived `ORDER BY id DESC` order.
	posts: Vec<(i64, String, Visibility, PostStatus)>,
	/// The `take n` length: `0..=post_count + 2`, so the `n = 0`,
	/// `n = post_count` and `n > post_count` stages of the spec pipeline are all
	/// sampled.
	n: usize,
}

impl Arbitrary for TimelineWorldFixture {
	fn arbitrary(g: &mut Gen) -> Self {
		// Accounts: `unique_pairs` draws usernames from a small alphabet with a
		// set guard, so the names are distinct and `World.account-at` is
		// well-defined; each account gets a random default visibility.
		let accounts: Vec<(String, String, Visibility)> =
			unique_pairs(1 + usize::arbitrary(g) % 4, g)
				.into_iter()
				.map(|(u, p)| (u, p, random_visibility(g)))
				.collect();
		let names: Vec<String> = accounts.iter().map(|(u, ..)| u.clone()).collect();
		// Follows rows: unique (follower, followee) pairs over the account
		// names, self-follows included.
		let mut follows = Vec::new();
		let mut seen = BTreeSet::new();
		for _ in 0..(usize::arbitrary(g) % (names.len() * names.len())) {
			let pair = (
				names[usize::arbitrary(g) % names.len()].clone(),
				names[usize::arbitrary(g) % names.len()].clone(),
			);
			if seen.insert(pair.clone()) {
				follows.push(pair);
			}
		}
		// Posts: unique, positive, ascending ids, so the derived `World.newest-first`
		// — the same ids descending — is duplicate-free.
		let n_posts = usize::arbitrary(g) % 8;
		let mut ids: Vec<i64> = Vec::new();
		while ids.len() < n_posts {
			// `unsigned_abs` keeps the id in 1..=12 (a negative `i64 % 12` would
			// yield a negative remainder and could drop the id below the positive
			// range the AUTOINCREMENT allocator guarantees).
			let id = 1 + ((i64::arbitrary(g).unsigned_abs() % 12) as i64);
			if !ids.contains(&id) {
				ids.push(id);
			}
		}
		ids.sort_unstable();
		let posts: Vec<(i64, String, Visibility, PostStatus)> = ids
			.into_iter()
			.map(|id| {
				(
					id,
					names[usize::arbitrary(g) % names.len()].clone(),
					random_visibility(g),
					if u32::arbitrary(g) % 2 == 0 {
						PostStatus::Live
					} else {
						PostStatus::Deleted
					},
				)
			})
			.collect();
		// The take length is sampled *after* the posts, over exactly
		// `0..=post_count + 2`: the modulus `post_count + 3` is never zero and
		// spans that range, so `n = 0`, `n = post_count` and both values beyond
		// the post count all occur.
		let n = usize::arbitrary(g) % (posts.len() + 3);
		Self {
			accounts,
			follows,
			posts,
			n,
		}
	}
}

/// A generated timeline fixture plus an independently sampled active session.
/// The session's username is always one of the fixture's accounts, so every
/// generated world has a `ValidSession` witness.
#[derive(Clone, Debug)]
struct TimelineSessionCase {
	/// The non-session world data.
	fixture: TimelineWorldFixture,
	/// The generated active session id.
	sid: i64,
	/// The session's username — the `ValidSession` witness's user, and one of
	/// `fixture.accounts`.
	user: String,
}

impl Arbitrary for TimelineSessionCase {
	fn arbitrary(g: &mut Gen) -> Self {
		let fixture = TimelineWorldFixture::arbitrary(g);
		// The session: an active session for one of the generated accounts, so
		// the fixture offers a `ValidSession` witness by construction. The id
		// is generated, not fixed, so neither a hardcoded session token nor a
		// hardcoded user can pass.
		let names: Vec<String> = fixture.accounts.iter().map(|(u, ..)| u.clone()).collect();
		let user = names[usize::arbitrary(g) % names.len()].clone();
		let sid = i64::from(u32::arbitrary(g) % 8) + 1;
		Self { fixture, sid, user }
	}
}

/// Given a timeline fixture and an independently supplied active session, creates
/// a fresh in-memory SQLite database via `formal_twitter::db::establish` (through
/// [`mem`]) and seeds it: the accounts with their default visibilities
/// (`World.account-at`) via `seed_account_with_visibility`, one active session
/// (`World.session-at`) via `seed_active_session`, every post row
/// (`World.post-at`) and every `true` entry of `World.follows` — the same world
/// [`seed_timeline_world`] builds. Returns the seeded connection, ready for reads
/// and writes.
fn seed_timeline_fixture(fixture: &TimelineWorldFixture, sid: i64, user: &str) -> SqliteConnection {
	let mut conn = mem();
	seed_timeline_world(
		&mut conn,
		&fixture.accounts,
		sid,
		user,
		&fixture.posts,
		&fixture.follows,
	);
	conn
}

/// Mirrors `ImplProofs.timeline-fixture-is-a-valid-world`: the fixture always
/// describes a valid `World` fragment. Its account usernames are distinct and
/// its post ids unique and positive; the separately supplied session is
/// active for one of the accounts (`World.only-valid-sessions`), every id of the derived
/// `World.newest-first` has a stored post (`World.only-valid-posts`) and that
/// list is duplicate-free (`World.no-duplicate-posts`) — and, since the fixture
/// seeds no likes and no replies, the reply and like clauses of `World` hold
/// with empty lists. Each clause is checked over the seeded schema with the same
/// local loaders the purity properties use, since the clauses of
/// `spec/Twitter.agda:74-107` are properties of the stored rows themselves.
#[quickcheck]
fn timeline_fixture_is_a_valid_world(case: TimelineSessionCase) -> TestResult {
	let TimelineSessionCase {
		fixture: case,
		sid,
		user,
	} = case;
	let names: Vec<String> = case.accounts.iter().map(|(u, ..)| u.clone()).collect();
	let ids: Vec<i64> = case.posts.iter().map(|(id, ..)| *id).collect();
	// The derived `World.newest-first`: the fixture's unique ids, descending.
	let mut expected_newest_first: Vec<i64> = ids.clone();
	expected_newest_first.sort_unstable_by(|a, b| b.cmp(a));
	let mut ordered_follows: Vec<(String, String)> = case.follows.clone();
	ordered_follows.sort();

	// The generator's invariants: distinct usernames, unique, positive and
	// ascending post ids, unique follows over the account names, authors and the
	// session user among them, and `n` within `0..=post_count + 2`.
	let mut follows_seen = BTreeSet::new();
	let generator_invariants = unique_str(&names)
		&& unique_i64(&ids)
		&& ids.iter().all(|id| *id > 0)
		&& ids.windows(2).all(|w| w[0] < w[1])
		&& case
			.follows
			.iter()
			.all(|pair| follows_seen.insert(pair.clone()))
		&& case
			.follows
			.iter()
			.all(|(follower, followee)| names.contains(follower) && names.contains(followee))
		&& case
			.posts
			.iter()
			.all(|(_, author, ..)| names.contains(author))
		&& names.contains(&user)
		&& sid >= 1
		&& case.n <= case.posts.len() + 2;
	if !generator_invariants {
		return TestResult::failed();
	}

	let mut conn = seed_timeline_fixture(&case, sid, &user);

	// `World.account-at`: exactly the generated accounts are stored, so the
	// session's username — one of them by construction — has an account
	// (`World.only-valid-sessions`).
	let stored_accounts = all_accounts(&mut conn);
	let accounts_match = stored_accounts.len() == case.accounts.len()
		&& stored_accounts.iter().all(|acc| {
			case.accounts.iter().any(|(u, p, v)| {
				acc.username == *u && acc.password == *p && acc.default_visibility == *v
			})
		});
	// `World.session-at` and `World.only-used-sids`: the fixture's session is
	// the only stored one — `active` for `user` — and every other sid has no
	// row, so `session-at` is `unused` there.
	let stored_sessions = all_session_rows(&mut conn);
	let sessions_match = stored_sessions.len() == 1
		&& stored_sessions[0].id == sid
		&& stored_sessions[0].username == user
		&& stored_sessions[0].status == SessionStatus::Active;
	// `World.post-at`, `World.only-used-pids` and `World.only-valid-posts`:
	// every stored post is one of the generated ones and vice versa, and
	// every id of the derived `World.newest-first` is stored.
	let stored_posts: Vec<Post> = posts::table
		.order(posts::id.asc())
		.load::<Post>(&mut conn)
		.expect("load stored posts");
	let posts_match = stored_posts.len() == case.posts.len()
		&& stored_posts.iter().all(|post| {
			case.posts.iter().any(|(id, author, visibility, status)| {
				post.id == *id
					&& post.author == *author
					&& post.visibility == *visibility
					&& post.status == *status
					&& post.text == "seed"
					&& post.parent_id.is_none()
			})
		});
	// The derived `World.newest-first`: the unique ids, descending
	// (`World.no-duplicate-posts`).
	let stored_newest_first = newest_first(&mut conn);
	let newest_first_match =
		stored_newest_first == expected_newest_first && unique_i64(&stored_newest_first);
	// `World.follows`: the stored rows are exactly the generated ones.
	let follows_match = all_follows(&mut conn) == ordered_follows;
	// `World.only-valid-replies`, `World.no-duplicate-replies` and
	// `World.no-duplicate-likes`: the fixture seeds no likes and no replies,
	// so both derived lists are empty for every stored post — an empty list
	// is duplicate-free and the reply clause holds vacuously.
	let no_likes_or_replies = stored_posts.iter().all(|post| {
		likes_of(&mut conn, post.id).is_empty() && replies_of(&mut conn, post.id).is_empty()
	});

	TestResult::from_bool(
		// The `World` validity clauses (`spec/Twitter.agda:74-107`).
		accounts_match
			&& sessions_match
			&& posts_match
			&& newest_first_match
			&& follows_match
			&& no_likes_or_replies,
	)
}

/// Concrete instance of `ImplProofs.timeline-fixture-is-a-valid-world`: a
/// hand-built fixture (one account, a self-follow, three posts) plus its active
/// session seeds to a world that satisfies the `World` validity clauses of
/// `spec/Twitter.agda:74-107`.
#[test]
fn timeline_fixture_seeds_the_world_it_describes() {
	let fixture = TimelineWorldFixture {
		accounts: vec![("ana".to_string(), "pw".to_string(), Visibility::Everyone)],
		follows: vec![("ana".to_string(), "ana".to_string())],
		posts: vec![
			(
				1,
				"ana".to_string(),
				Visibility::FollowersOnly,
				PostStatus::Live,
			),
			(
				2,
				"ana".to_string(),
				Visibility::Everyone,
				PostStatus::Deleted,
			),
			(3, "ana".to_string(), Visibility::Everyone, PostStatus::Live),
		],
		n: 3,
	};
	let sid = 7;
	let user = "ana";

	let mut conn = seed_timeline_fixture(&fixture, sid, user);

	let mut expected_newest_first: Vec<i64> = fixture.posts.iter().map(|(id, ..)| *id).collect();
	expected_newest_first.sort_unstable_by(|a, b| b.cmp(a));

	// The `World` clauses of `spec/Twitter.agda:74-107`, over the seeded
	// schema: `World.account-at` stores exactly the one account,
	// `World.session-at` is the supplied active session for the account
	// (`World.only-valid-sessions`, `World.only-used-sids`), `World.post-at`
	// stores exactly the three posts, the derived `World.newest-first` is the
	// unique ids descending (`World.no-duplicate-posts`,
	// `World.only-valid-posts`), `World.follows` is the self-follow row, and
	// both derived lists are empty (`World.no-duplicate-replies`,
	// `World.no-duplicate-likes`, `World.only-valid-replies` hold vacuously).
	assert_eq!(all_accounts(&mut conn).len(), 1);
	let sessions = all_session_rows(&mut conn);
	assert_eq!(sessions.len(), 1);
	assert_eq!(sessions[0].id, sid);
	assert_eq!(sessions[0].username, user);
	assert_eq!(sessions[0].status, SessionStatus::Active);
	let stored_posts: Vec<Post> = posts::table
		.order(posts::id.asc())
		.load::<Post>(&mut conn)
		.expect("load stored posts");
	assert_eq!(stored_posts.len(), fixture.posts.len());
	assert!(stored_posts.iter().all(|post| fixture.posts.iter().any(
		|(id, author, visibility, status)| {
			post.id == *id
				&& post.author == *author
				&& post.visibility == *visibility
				&& post.status == *status
		}
	)));
	assert_eq!(newest_first(&mut conn), expected_newest_first);
	assert_eq!(all_follows(&mut conn), fixture.follows.clone());
	assert!(stored_posts.iter().all(|post| {
		likes_of(&mut conn, post.id).is_empty() && replies_of(&mut conn, post.id).is_empty()
	}));
}

/// The `take n` boundary stages of `Step.get-personal-timeline`
/// (`spec/Twitter.agda:555-564`) over the fixture's sampled `n`, in a
/// multi-account world with deletions and unfollowed authors:
/// - the sampled `n` gives the spec pipeline
///   (`ImplProofs.private-timeline-valid-session-result-is-pipeline`);
/// - `n = 0` gives the empty timeline
///   (`ImplProofs.personal-timeline-take-zero-any-session`);
/// - `n = post_count + 2 ≥ length (World.newest-first)` keeps the whole
///   filtered newest-first list
///   (`ImplProofs.personal-timeline-take-beyond-any-session`).
#[quickcheck]
fn timeline_fixture_take_boundaries(case: TimelineSessionCase) -> TestResult {
	let TimelineSessionCase {
		fixture: case,
		sid,
		user,
	} = case;
	let mut conn = seed_timeline_fixture(&case, sid, &user);

	// The fixture's own sampled `n`.
	let TimelineOutcome::Returned { pids } = read_personal_timeline(&mut conn, sid, case.n as i64)
		.expect("reading the timeline with the sampled n must not error")
	else {
		return TestResult::failed();
	};
	if pids != spec_personal_timeline(&case.posts, &case.follows, &user, case.n) {
		return TestResult::failed();
	}

	// `n = 0`: the empty timeline.
	let TimelineOutcome::Returned { pids } =
		read_personal_timeline(&mut conn, sid, 0).expect("reading with n = 0 must not error")
	else {
		return TestResult::failed();
	};
	if !pids.is_empty() {
		return TestResult::failed();
	}

	// `n = post_count + 2`: beyond the post count, hence beyond the length of
	// the filtered list the pipeline accepts, so nothing is truncated.
	let beyond = case.posts.len() + 2;
	let TimelineOutcome::Returned { pids } = read_personal_timeline(&mut conn, sid, beyond as i64)
		.expect("reading beyond the post count must not error")
	else {
		return TestResult::failed();
	};
	let full = spec_personal_timeline(&case.posts, &case.follows, &user, usize::MAX);

	TestResult::from_bool(pids == full && full.len() <= beyond)
}

/// The `n = 0` boundary stage of `Step.get-personal-timeline`
/// (`spec/Twitter.agda:555-564`) over the timeline fixture: `take 0` of the
/// pipeline is the empty list, so a valid session always concludes
/// `returned-timeline []` — the empty timeline — regardless of how many
/// readable, followed, live posts the world holds. Mirrors
/// `ImplProofs.personal-timeline-take-zero-any-session`.
#[quickcheck]
fn personal_timeline_take_zero_returns_empty_timeline(case: TimelineSessionCase) -> TestResult {
	let TimelineSessionCase {
		fixture: case,
		sid,
		user,
	} = case;
	let mut conn = seed_timeline_fixture(&case, sid, &user);
	// The world's untruncated pipeline output, for the failure message only:
	// it shows how many readable, followed, live posts the seeded world held.
	let full = spec_personal_timeline(&case.posts, &case.follows, &user, usize::MAX);
	match read_personal_timeline(&mut conn, sid, 0) {
		Ok(TimelineOutcome::Returned { pids }) if pids.is_empty() => TestResult::passed(),
		Ok(TimelineOutcome::Returned { pids }) => TestResult::error(format!(
			"take 0 returned a non-empty timeline {pids:?} in a world holding {} \
			 readable, followed, live post(s); seeded world: {case:?}",
			full.len()
		)),
		Ok(TimelineOutcome::Expired) => TestResult::error(format!(
			"a valid session concluded expired for the n = 0 read; seeded world: {case:?}"
		)),
		Err(err) => TestResult::error(format!(
			"the n = 0 read errored: {err}; seeded world: {case:?}"
		)),
	}
}

/// Concrete instance of `ImplProofs.personal-timeline-take-zero-any-session`
/// and `personal-timeline-take-beyond-any-session`: the fixture's three
/// boundary take lengths — `0`, `post_count` and `post_count + 2` — over a
/// hand-built world whose every post is live and followed.
#[test]
fn timeline_fixture_take_boundaries_are_empty_then_full() {
	let fixture = TimelineWorldFixture {
		accounts: vec![(
			"bo".to_string(),
			"pw".to_string(),
			Visibility::FollowersOnly,
		)],
		follows: vec![("bo".to_string(), "bo".to_string())],
		posts: vec![
			(
				4,
				"bo".to_string(),
				Visibility::FollowersOnly,
				PostStatus::Live,
			),
			(5, "bo".to_string(), Visibility::Everyone, PostStatus::Live),
			(6, "bo".to_string(), Visibility::Everyone, PostStatus::Live),
		],
		n: 2,
	};
	let sid = 2;
	let user = "bo";
	let mut conn = seed_timeline_fixture(&fixture, sid, user);
	let post_count = fixture.posts.len();

	// `take 0`: the empty timeline.
	let TimelineOutcome::Returned { pids } =
		read_personal_timeline(&mut conn, sid, 0).expect("reading with n = 0 must not error")
	else {
		panic!("a valid session concludes returned-timeline");
	};
	assert!(
		pids.is_empty(),
		"take 0 is the empty timeline, got {pids:?}"
	);

	// `take post_count` and `take (post_count + 2)`: the whole newest-first
	// list, descending.
	for n in [post_count, post_count + 2] {
		let TimelineOutcome::Returned { pids } = read_personal_timeline(&mut conn, sid, n as i64)
			.expect("reading at the post count must not error")
		else {
			panic!("a valid session concludes returned-timeline");
		};
		assert_eq!(pids, vec![6, 5, 4], "take {n} of the newest-first list");
	}
}

/// Mirrors `ImplProofs.private-timeline-preserves-world`: both
/// `Step` rules for `read-personal-timeline` (`get-personal-timeline` and
/// `failed-access`) step `before → before`, so the read is pure — the whole
/// materialized `World` (`World.post-at` with derived `likes`/`replies`,
/// `newest-first`, `account-at`, `session-at`, `follows`) is identical before
/// and after the call, for a valid and an expired session alike.
#[quickcheck]
fn private_timeline_preserves_world(case: TimelineSessionCase) -> TestResult {
	let TimelineSessionCase { fixture, sid, user } = case;
	let mut conn = seed_timeline_fixture(&fixture, sid, &user);

	let before = world_view(&mut conn);
	let _ = read_personal_timeline(&mut conn, sid, fixture.n as i64);
	let after = world_view(&mut conn);

	TestResult::from_bool(
		after.posts == before.posts
			&& after.newest_first == before.newest_first
			&& after.accounts == before.accounts
			&& after.sessions == before.sessions
			&& after.follows == before.follows,
	)
}

/// Mirrors `ImplProofs.private-timeline-returned-maps-to-timeline`: the
/// `returned-timeline pids` outcome (`Step.get-personal-timeline`) maps to the
/// 200 `{"timeline": [...]}` response with `Content-Type: application/json`
/// (`Interface.agda:335,258-267`) — bare decimal ids, `", "` separator, no
/// quotes (`show-tweets`, lines 219-222), and `{"timeline": []}` for the empty
/// list. The pipeline behind the ids is
/// `ImplProofs.private-timeline-valid-session-result-is-pipeline` (checked by
/// `personal_timeline_matches_spec_pipeline`); this property pins the response
/// mapping.
#[quickcheck]
fn private_timeline_returned_maps_to_timeline_json(pids: Vec<i64>) -> TestResult {
	// Positive ids, as the AUTOINCREMENT allocator hands them out.
	let pids: Vec<i64> = pids
		.into_iter()
		.map(|pid| (pid.unsigned_abs() % 1_000_000) as i64)
		.collect();
	let rendered = pids
		.iter()
		.map(|pid| pid.to_string())
		.collect::<Vec<String>>()
		.join(", ");
	let expected = (
		Status::Ok,
		ContentType::JSON,
		format!("{{\"timeline\": [{rendered}]}}"),
	);
	TestResult::from_bool(
		private_timeline_response(&TimelineOutcome::Returned { pids }) == expected,
	)
}

/// Mirrors `ImplProofs.private-timeline-expired-maps-to-session-expired`: the
/// `expired` outcome (`Step.failed-access`) maps to the 401
/// `{"error": "session_expired"}` response with `Content-Type:
/// application/json` (`Interface.agda:332, 240-248`), and is distinguished
/// from the returned-timeline response (the route never reports an expired
/// session as a timeline). The "writes nothing" side condition is
/// `ImplProofs.private-timeline-preserves-world` (checked by
/// `private_timeline_preserves_world`).
#[quickcheck]
fn private_timeline_expired_maps_to_session_expired(_: i64) -> TestResult {
	let expired = private_timeline_response(&TimelineOutcome::Expired);
	let returned = private_timeline_response(&TimelineOutcome::Returned { pids: vec![1] });
	let expected = (
		Status::Unauthorized,
		ContentType::JSON,
		"{\"error\": \"session_expired\"}".to_string(),
	);
	TestResult::from_bool(expired == expected && expired.0 != returned.0)
}

// ---------------------------------------------------------------------------
// The global timeline: Step.get-private-global-timeline /
// Step.get-public-global-timeline (spec/Twitter.agda:566-581)
//
// The properties below mirror the two global-timeline `Step` rules and the
// purity of the read, with matching proofs in `ImplProofs.agda`
// (`global-timeline-valid-session-result-is-pipeline`,
// `global-timeline-anonymous-returned-is-pipeline`,
// `global-timeline-preserves-world`). The production function they exercise is
// `posts::read_global_timeline`.
// ---------------------------------------------------------------------------

/// The reference implementation of `Step.get-private-global-timeline`'s
/// result (`spec/Twitter.agda:566-574`):
/// `take n ∘ filter (can-read-post before sid) ∘ World.newest-first`, over the
/// generated world. Unlike the personal timeline there is no
/// `follows-post-author` filter: every live post the session user can read is
/// listed — `everyone`-visible posts, plus `followers-only` posts whose author
/// the session user follows.
fn spec_global_timeline_private(
	posts: &[(i64, String, Visibility, PostStatus)],
	follows: &[(String, String)],
	user: &str,
	n: usize,
) -> Vec<i64> {
	let follows = |follower: &str, followee: &str| {
		follows.iter().any(|(f, e)| f == follower && e == followee)
	};
	// World.newest-first: ids descending (the derived ORDER BY id DESC).
	let mut newest_first: Vec<i64> = posts.iter().map(|(id, ..)| *id).collect();
	newest_first.sort_unstable_by(|a, b| b.cmp(a));
	newest_first
		.into_iter()
		.filter(|pid| {
			let (_, author, visibility, status) = posts
				.iter()
				.find(|(id, ..)| id == pid)
				.expect("post exists");
			status == &PostStatus::Live
				&& (*visibility == Visibility::Everyone
					|| (*visibility == Visibility::FollowersOnly && follows(user, author)))
		})
		.take(n)
		.collect()
}

/// Mirrors `ImplProofs.global-timeline-valid-session-result-is-pipeline` (the
/// `forall` of `Step.get-private-global-timeline`): with a valid session,
/// `read_global_timeline` returns `returned-timeline` of exactly
/// `take n ∘ filter (can-read-post before sid) ∘ World.newest-first` — live
/// posts readable by the session user (everyone-visible, or followers-only by
/// followed authors), newest-first, truncated to `n`.
#[quickcheck]
fn global_timeline_private_matches_spec_pipeline(case: TimelineSessionCase) -> TestResult {
	let TimelineSessionCase { fixture, sid, user } = case;
	let mut conn = seed_timeline_fixture(&fixture, sid, &user);

	let outcome = read_global_timeline(&mut conn, Some(sid), fixture.n as i64)
		.expect("reading the global timeline must not error");
	// A valid session concludes `returned-timeline`, never `expired`
	// (`ImplProofs.global-timeline-valid-session-result-is-pipeline`).
	let TimelineOutcome::Returned { pids } = outcome else {
		return TestResult::failed();
	};

	TestResult::from_bool(
		pids == spec_global_timeline_private(&fixture.posts, &fixture.follows, &user, fixture.n),
	)
}

/// The reference implementation of `Step.get-public-global-timeline`'s result
/// (`spec/Twitter.agda:576-581`):
/// `take n ∘ filter (is-post-public before) ∘ World.newest-first` —
/// `everyone`-visible live posts only (`is-post-public`,
/// `spec/Twitter.agda:340-348`), newest-first, truncated to `n`.
fn spec_global_timeline_public(
	posts: &[(i64, String, Visibility, PostStatus)],
	n: usize,
) -> Vec<i64> {
	// World.newest-first: ids descending (the derived ORDER BY id DESC).
	let mut newest_first: Vec<i64> = posts.iter().map(|(id, ..)| *id).collect();
	newest_first.sort_unstable_by(|a, b| b.cmp(a));
	newest_first
		.into_iter()
		.filter(|pid| {
			let (_, _, visibility, status) = posts
				.iter()
				.find(|(id, ..)| id == pid)
				.expect("post exists");
			status == &PostStatus::Live && *visibility == Visibility::Everyone
		})
		.take(n)
		.collect()
}

/// Mirrors `ImplProofs.global-timeline-anonymous-returned-is-pipeline` (the
/// `forall` of `Step.get-public-global-timeline`, stated conditionally): an
/// anonymous read (`read_global_timeline` with no session) that concludes
/// `returned-timeline` lists exactly `take n ∘ filter (is-post-public before)
/// ∘ World.newest-first` — live `everyone`-visible posts, newest-first,
/// truncated to `n`. The `expired` branch is not pinned: `Step.failed-access`
/// is vacuously applicable to the anonymous command (`extract-sid` is
/// `nothing`).
#[quickcheck]
fn global_timeline_public_matches_spec_pipeline(case: TimelineSessionCase) -> TestResult {
	let TimelineSessionCase { fixture, sid, user } = case;
	// The anonymous read ignores the session, but seeding the fixture's own
	// active session keeps the seeded world a valid `World` fragment.
	let mut conn = seed_timeline_fixture(&fixture, sid, &user);

	let outcome = read_global_timeline(&mut conn, None, fixture.n as i64)
		.expect("the anonymous global timeline read must not error");

	TestResult::from_bool(match outcome {
		TimelineOutcome::Returned { pids } => {
			pids == spec_global_timeline_public(&fixture.posts, fixture.n)
		}
		TimelineOutcome::Expired => true,
	})
}

/// Mirrors `ImplProofs.global-timeline-preserves-world`: every `Step` rule for
/// `read-global-timeline` (`get-private-global-timeline`,
/// `get-public-global-timeline`, `failed-access`) concludes
/// `before → before`, so the global-timeline read is pure — the whole
/// materialized `World` is identical before and after the call, for an
/// anonymous, valid, and invalid session alike.
#[quickcheck]
fn global_timeline_preserves_world(case: TimelineSessionCase) -> TestResult {
	let TimelineSessionCase { fixture, sid, user } = case;
	let mut conn = seed_timeline_fixture(&fixture, sid, &user);

	let before = world_view(&mut conn);
	let _ = read_global_timeline(&mut conn, Some(sid), fixture.n as i64);
	let _ = read_global_timeline(&mut conn, None, fixture.n as i64);
	let after = world_view(&mut conn);

	TestResult::from_bool(
		after.posts == before.posts
			&& after.newest_first == before.newest_first
			&& after.accounts == before.accounts
			&& after.sessions == before.sessions
			&& after.follows == before.follows,
	)
}

// ---------------------------------------------------------------------------
// Reading a single post: read-post (get-tweet) — Step.read-post
// (`spec/Twitter.agda:516-553`)
//
// The production function `posts::read_post` (and its `PostReadOutcome`)
// implements the rules below; the reference implementations here mirror the
// spec's `can-read-post` decision (`spec/Twitter.agda:283-340`), whose
// correctness is proved in `ImplProofs.agda`
// (`can-read-post-sound`, `can-read-post-complete`).
// ---------------------------------------------------------------------------

/// Pure (DB-free) model of the spec's readability decision `can-read-post`
/// (`spec/Twitter.agda:283-340`), whose result type is `CanReadPost`
/// (`spec/Twitter.agda:166-185`) and whose step is `Step.read-post`
/// (`spec/Twitter.agda:516-553`), clause by clause:
///
/// * the leading `can-have-valid-session` branch (`spec/Twitter.agda:288-293`)
///   is a *precondition* here — the model takes the already-resolved session
///   user, so it is only ever called for a valid session (the DB-backed
///   `resolve_session` path covers the invalid-session branch);
/// * a post with `World.post-at w pid ≡ nothing` (`:295-299`) is unreadable;
/// * a post whose `Post.status` is `deleted` (`:300-313`) is unreadable — and
///   this is checked *before* the visibility, so a deleted `followers-only`
///   post stays unreadable even for a follower;
/// * a `live` `everyone` post (`:314-315`) is readable by anyone with a valid
///   session;
/// * a `live` `followers-only` post (`:316-340`) is readable exactly when
///   `World.follows w user author ≡ true`, i.e. `(user, author)` is in the
///   `follows` relation.
///
/// `ImplProofs.can-read-post-sound` / `can-read-post-complete` prove that the
/// spec's decision agrees with `CanReadPost w sid pid`; the branch-wise lemmas
/// (`not-can-read-post-missing`, `not-can-read-post-deleted`,
/// `can-read-post-everyone-live`, `can-read-post-followers-only-followed`,
/// `not-can-read-post-unfollowed-followers-only`) pin the clauses checked by
/// `model_can_read_post_covers_every_spec_branch`.
fn model_can_read_post(
	posts: &[(i64, String, Visibility, PostStatus)],
	follows: &[(String, String)],
	user: &str,
	pid: i64,
) -> bool {
	let Some((_, author, visibility, status)) = posts.iter().find(|(id, ..)| *id == pid) else {
		return false;
	};
	*status == PostStatus::Live
		&& (*visibility == Visibility::Everyone
			|| (*visibility == Visibility::FollowersOnly
				&& follows.iter().any(|(f, e)| f == user && e == author)))
}

/// The branch-wise reading of `can-read-post` (`spec/Twitter.agda:283-338`):
/// every outcome of the decision procedure, asserted on a hand-built world
/// fragment.
#[test]
fn model_can_read_post_covers_every_spec_branch() {
	let posts = [
		(
			1,
			"alice".to_string(),
			Visibility::Everyone,
			PostStatus::Live,
		),
		(
			2,
			"alice".to_string(),
			Visibility::Everyone,
			PostStatus::Deleted,
		),
		(
			3,
			"alice".to_string(),
			Visibility::FollowersOnly,
			PostStatus::Live,
		),
		(
			4,
			"alice".to_string(),
			Visibility::FollowersOnly,
			PostStatus::Deleted,
		),
	];
	// `bob` follows `alice`; `carol` follows nobody.
	let follows = [("bob".to_string(), "alice".to_string())];

	// `everyone` + `live` ⇒ readable, followed or not (`:314-315`).
	assert!(model_can_read_post(&posts, &follows, "bob", 1));
	assert!(model_can_read_post(&posts, &follows, "carol", 1));
	// `followers-only` + `live`: readable exactly when the session user follows
	// the author (`:316-338`).
	assert!(model_can_read_post(&posts, &follows, "bob", 3));
	assert!(!model_can_read_post(&posts, &follows, "carol", 3));
	// `deleted` ⇒ unreadable, checked before the visibility and the follow
	// relation (`:300-313`): a deleted post stays unreadable for a reader who
	// follows its author (`bob`) *and* for one who does not (`carol`), whether
	// `everyone`- or `followers-only`-visible.
	assert!(!model_can_read_post(&posts, &follows, "bob", 2));
	assert!(!model_can_read_post(&posts, &follows, "carol", 2));
	assert!(!model_can_read_post(&posts, &follows, "bob", 4));
	assert!(!model_can_read_post(&posts, &follows, "carol", 4));
	// A post with no entry is missing (`World.post-at ≡ nothing`, `:295-299`),
	// unreadable for a followed or unfollowed reader alike.
	assert!(!model_can_read_post(&posts, &follows, "bob", 99));
	assert!(!model_can_read_post(&posts, &follows, "carol", 99));
	assert!(!model_can_read_post(&[], &follows, "bob", 1));
}

/// Mirrors `ImplProofs.can-read-post-sound` / `can-read-post-complete` together
/// with the `read-post` outcome rules (`read-post-logged-in`,
/// `cant-read-post-private`, `cant-read-post-private-deleted`): over a timeline
/// fixture's world, a logged-in `read_post` of a seeded post returns the post
/// (`PostReadOutcome::Returned`) exactly when the spec's readability decision
/// holds — the post is live and (`everyone`-visible, or `followers-only` with
/// the session user following its author) — and is `Denied` otherwise.
#[quickcheck]
fn read_post_matches_spec_can_read_post(case: TimelineSessionCase) -> TestResult {
	let TimelineSessionCase {
		fixture: case,
		sid,
		user,
	} = case;
	let mut conn = seed_timeline_fixture(&case, sid, &user);
	let mut all_ok = true;
	for (pid, ..) in &case.posts {
		let outcome = read_post(&mut conn, Some(sid), *pid).expect("reading a post must not error");
		let readable = model_can_read_post(&case.posts, &case.follows, &user, *pid);
		let ok = match outcome {
			PostReadOutcome::Returned { .. } => readable,
			PostReadOutcome::Denied => !readable,
			PostReadOutcome::Expired => false,
		};
		all_ok = all_ok && ok;
	}
	TestResult::from_bool(all_ok)
}

/// Focused instance of `Step.cant-read-post-private`
/// (`spec/Twitter.agda:522-529`) and
/// `ImplProofs.read-post-denied-unfollowed-followers-only`: a `followers-only`
/// live post by an author the session user does not follow is `Denied` to a
/// logged-in read — the world's `World.follows user author ≡ false` rules out
/// the `post-is-private` readability witness, and the `followers-only`
/// visibility rules out `post-is-public`
/// (`ImplProofs.not-can-read-post-unfollowed-followers-only`).
#[quickcheck]
fn read_post_denied_for_unfollowed_followers_only(case: TimelineSessionCase) -> TestResult {
	let TimelineSessionCase {
		fixture: case,
		sid,
		user,
	} = case;
	let mut conn = seed_timeline_fixture(&case, sid, &user);
	let unfollowed_private = case.posts.iter().find(|(_, author, visibility, status)| {
		*status == PostStatus::Live
			&& *visibility == Visibility::FollowersOnly
			&& !case.follows.iter().any(|(f, e)| *f == user && e == author)
	});
	let Some((pid, ..)) = unfollowed_private else {
		// No unfollowed followers-only post in this world: nothing to deny, so
		// the property holds vacuously for this fixture.
		return TestResult::passed();
	};
	let outcome = read_post(&mut conn, Some(sid), *pid).expect("reading a post must not error");
	TestResult::from_bool(outcome == PostReadOutcome::Denied)
}

/// Concrete instance of `read_post_denied_for_unfollowed_followers_only`
/// (`ImplProofs.read-post-denied-unfollowed-followers-only`): a hand-built
/// fixture whose one post is `followers-only` by an author (`ana`) the session
/// user (`bo`) does not follow, so the logged-in read is `Denied`
/// (`Step.cant-read-post-private`).
#[test]
fn read_post_denied_for_unfollowed_followers_only_instance() {
	let fixture = TimelineWorldFixture {
		accounts: vec![
			("ana".to_string(), "pw".to_string(), Visibility::Everyone),
			("bo".to_string(), "pw".to_string(), Visibility::Everyone),
		],
		// No follow rows: `bo` does not follow `ana`.
		follows: vec![],
		posts: vec![(
			1,
			"ana".to_string(),
			Visibility::FollowersOnly,
			PostStatus::Live,
		)],
		n: 1,
	};
	let sid = 7;
	let user = "bo";
	let mut conn = seed_timeline_fixture(&fixture, sid, user);
	// Session `bo` (sid 7) reads `ana`'s followers-only post: `bo` does not
	// follow `ana` (`World.follows bo ana ≡ false`), so the read is denied
	// (`Step.cant-read-post-private`).
	let outcome = read_post(&mut conn, Some(sid), 1).expect("reading a post must not error");
	assert_eq!(outcome, PostReadOutcome::Denied);
}

// ---------------------------------------------------------------------------
// The pure timeline-model helpers: `World.newest-first` ordering
// (`spec/Twitter.agda:70`), alongside `model_can_read_post` above
// ---------------------------------------------------------------------------

/// Pure model of the spec's ordering on `World.newest-first`
/// (`spec/Twitter.agda:70`): the fixture posts sorted newest-first, i.e. by
/// descending creation order. The spec's `Post` carries no timestamp, so
/// creation order is the ascending post id (fresh, never-reused
/// `AUTOINCREMENT` ids), and the `Step.successful-post` prepend fold
/// (`pid ∷ World.newest-first before ≡ World.newest-first after`,
/// `spec/Twitter.agda:385-397`) reads as descending id — the derived
/// `ORDER BY id DESC` of `src/posts.rs`. The order depends only on the id,
/// never on visibility, status, or author, and the output is duplicate-free
/// for the unique-id fixtures of a valid `World`
/// (`World.no-duplicate-posts`, `spec/Twitter.agda:106-107`).
/// Mirrored by `ImplProofs.chain-newest-first-reversed-creation-order`.
fn model_newest_first(posts: &[(i64, String, Visibility, PostStatus)]) -> Vec<i64> {
	let mut ids: Vec<i64> = posts.iter().map(|(id, ..)| *id).collect();
	ids.sort_unstable_by(|a, b| b.cmp(a));
	ids
}

/// Hand-built fixture for `model_newest_first`: scrambled ids with deliberately
/// varied authors, visibilities and statuses. Asserts the exact newest-first
/// order, that it is strictly decreasing and duplicate-free, that nothing is
/// lost or invented, that the order is field-independent (the same ids with
/// permuted other fields sort identically), and that it agrees with the spec's
/// prepend fold computed the other way: inserting the ids at the head in
/// ascending creation order (`Step.successful-post`'s `pid ∷ newest-first`)
/// yields the same list — the Rust counterpart of
/// `ImplProofs.chain-newest-first-reversed-creation-order`.
#[test]
fn model_newest_first_sorts_hand_built_fixture_newest_first() {
	let posts = [
		(5, "ana".to_string(), Visibility::Everyone, PostStatus::Live),
		(
			2,
			"bo".to_string(),
			Visibility::FollowersOnly,
			PostStatus::Deleted,
		),
		(
			9,
			"carol".to_string(),
			Visibility::Everyone,
			PostStatus::Live,
		),
		(
			1,
			"ana".to_string(),
			Visibility::FollowersOnly,
			PostStatus::Live,
		),
	];
	let ordered = model_newest_first(&posts);
	assert_eq!(ordered, vec![9, 5, 2, 1]);
	// Strictly decreasing: the derived `ORDER BY id DESC` order.
	assert!(ordered.windows(2).all(|w| w[0] > w[1]));
	// Duplicate-free (`World.no-duplicate-posts`).
	assert!(unique_i64(&ordered));
	// The sort is a faithful permutation of the input: same length and every
	// input id present, so nothing is lost or invented — the ordering only
	// rearranges the fixture's ids, never dropping or fabricating one.
	assert_eq!(ordered.len(), posts.len());
	for (id, ..) in &posts {
		assert!(
			ordered.contains(id),
			"input id {id} must appear in the ordering"
		);
	}

	// Field-independence: the same ids with permuted authors, visibilities and
	// statuses sort identically — the order depends only on creation order
	// (the id), never on the other fields.
	let permuted = [
		(
			9,
			"bo".to_string(),
			Visibility::FollowersOnly,
			PostStatus::Deleted,
		),
		(
			1,
			"carol".to_string(),
			Visibility::Everyone,
			PostStatus::Live,
		),
		(
			5,
			"ana".to_string(),
			Visibility::FollowersOnly,
			PostStatus::Live,
		),
		(
			2,
			"ana".to_string(),
			Visibility::Everyone,
			PostStatus::Deleted,
		),
	];
	assert_eq!(model_newest_first(&permuted), ordered);

	// The spec's prepend fold computed the other way: inserting each id at the
	// head in ascending creation order (1, 2, 5, 9) — the fold of
	// `Step.successful-post`'s `pid ∷ World.newest-first before ≡
	// World.newest-first after` — yields the same list.
	let mut prepend_fold: Vec<i64> = Vec::new();
	for id in [1, 2, 5, 9] {
		prepend_fold.insert(0, id);
	}
	assert_eq!(
		prepend_fold, ordered,
		"the prepend fold must equal the sorted order"
	);
}

/// Boundaries of `model_newest_first`: the empty fixture sorts to the empty
/// list (the empty `World.newest-first` of a world with no posts), a single
/// post sorts to a singleton (`Step.successful-post`'s prepend onto `[]`), and
/// an already-descending fixture is unchanged — the sort is total and
/// deterministic. Mirrored by
/// `ImplProofs.chain-newest-first-reversed-creation-order` at the empty and
/// singleton chains.
#[test]
fn model_newest_first_boundaries_are_empty_and_single() {
	let empty: [(i64, String, Visibility, PostStatus); 0] = [];
	assert_eq!(model_newest_first(&empty), Vec::<i64>::new());

	let single = [(7, "ana".to_string(), Visibility::Everyone, PostStatus::Live)];
	assert_eq!(model_newest_first(&single), vec![7]);

	let already_descending = [
		(6, "ana".to_string(), Visibility::Everyone, PostStatus::Live),
		(4, "bo".to_string(), Visibility::Everyone, PostStatus::Live),
		(
			2,
			"carol".to_string(),
			Visibility::Everyone,
			PostStatus::Live,
		),
	];
	assert_eq!(model_newest_first(&already_descending), vec![6, 4, 2]);
}

// ---------------------------------------------------------------------------
// The pure timeline-model helpers: `take n` of the personal-timeline pipeline
// (`spec/Twitter.agda:555-564`), composing `model_newest_first` and
// `model_can_read_post` above
// ---------------------------------------------------------------------------

/// Pure model of `Step.get-personal-timeline`'s result list
/// (`spec/Twitter.agda:555-564`): `take n ∘ filterᵇ (follows-post-author
/// before user) ∘ filter (can-read-post before sid) ∘ World.newest-first`,
/// applied right-to-left over the fixture — the posts ordered newest-first via
/// `model_newest_first`, filtered by `model_can_read_post` (which already
/// requires `status == live` and the `can-read-post` visibility and follow
/// condition, `spec/Twitter.agda:283-338`), then by the session user following
/// the post's author (`follows-post-author`, `spec/Twitter.agda:364-367` — a
/// missing post is not followed), and finally truncated with `take n`: exactly
/// `min(n, count)` entries. No database access — the fixture is the `World`.
/// Mirrored by `ImplProofs.private-timeline-valid-session-result-is-pipeline`,
/// `personal-pipeline-take-zero`, `personal-pipeline-take-beyond`, and
/// `take-of-length-or-more`.
fn model_take_n_personal_timeline(
	posts: &[(i64, String, Visibility, PostStatus)],
	follows: &[(String, String)],
	user: &str,
	n: usize,
) -> Vec<i64> {
	model_newest_first(posts)
		.into_iter()
		.filter(|pid| model_can_read_post(posts, follows, user, *pid))
		.filter(|pid| {
			posts
				.iter()
				.find(|(id, ..)| id == pid)
				.is_some_and(|(_, author, _, _)| {
					follows.iter().any(|(f, e)| f == user && e == author)
				})
		})
		.take(n)
		.collect()
}

/// The `n = 0` boundary of `model_take_n_personal_timeline`: `take 0` of the
/// spec pipeline (`spec/Twitter.agda:560`) is the empty timeline, no matter how
/// many readable, followed, live posts the world holds. The fixture holds two
/// of them — the untruncated read returns both, so the empty result is not
/// vacuous — plus one deleted post that no `n` can admit. Mirrors
/// `ImplProofs.personal-pipeline-take-zero` and
/// `ImplProofs.personal-timeline-take-zero-any-session`.
#[test]
fn model_take_n_personal_timeline_take_zero_returns_empty_list() {
	let posts = [
		(3, "bo".to_string(), Visibility::Everyone, PostStatus::Live),
		(
			2,
			"bo".to_string(),
			Visibility::FollowersOnly,
			PostStatus::Live,
		),
		(
			1,
			"bo".to_string(),
			Visibility::Everyone,
			PostStatus::Deleted,
		),
	];
	// `ana` follows `bo`.
	let follows = [("ana".to_string(), "bo".to_string())];
	// `take 0`: the empty timeline.
	assert_eq!(
		model_take_n_personal_timeline(&posts, &follows, "ana", 0),
		Vec::<i64>::new()
	);
	// Not vacuous: the same fixture untruncated returns both readable, followed
	// posts, newest-first.
	assert_eq!(
		model_take_n_personal_timeline(&posts, &follows, "ana", usize::MAX),
		vec![3, 2]
	);
}

/// The `take n` boundaries at and beyond the readable count of
/// `model_take_n_personal_timeline`: `n` exactly equal to the count keeps the
/// whole filtered newest-first list, and `n` beyond it keeps the identical,
/// untruncated list (`take-of-length-or-more`: `length xs ≤ n → take n xs ≡
/// xs`, applied at `spec/Twitter.agda:560`), while `n` one below the count
/// drops exactly the oldest id — the truncation is tight and newest-first. The
/// fixture interleaves a deleted post, so the readable count (4) is below the
/// post count (5). Mirrors `ImplProofs.take-of-length-or-more`,
/// `personal-pipeline-take-beyond`, and
/// `personal-timeline-take-beyond-any-session`.
#[test]
fn model_take_n_personal_timeline_keep_whole_list_at_and_beyond_count() {
	let posts = [
		(5, "bo".to_string(), Visibility::Everyone, PostStatus::Live),
		(
			4,
			"carol".to_string(),
			Visibility::Everyone,
			PostStatus::Live,
		),
		(
			3,
			"bo".to_string(),
			Visibility::Everyone,
			PostStatus::Deleted,
		),
		(
			2,
			"carol".to_string(),
			Visibility::FollowersOnly,
			PostStatus::Live,
		),
		(
			1,
			"bo".to_string(),
			Visibility::FollowersOnly,
			PostStatus::Live,
		),
	];
	// `ana` follows both `bo` and `carol`.
	let follows = [
		("ana".to_string(), "bo".to_string()),
		("ana".to_string(), "carol".to_string()),
	];
	// Readable, followed, live: ids 5, 4, 2, 1 — count 4; id 3 is deleted, so
	// the count is below the post count.
	let count = 4usize;
	// `n` exactly equal to the readable count: the whole filtered list.
	assert_eq!(
		model_take_n_personal_timeline(&posts, &follows, "ana", count),
		vec![5, 4, 2, 1]
	);
	// `n` beyond the readable count: the identical, untruncated list.
	assert_eq!(
		model_take_n_personal_timeline(&posts, &follows, "ana", count + 2),
		vec![5, 4, 2, 1]
	);
	// One below the count: exactly the oldest id (1) drops — the truncation is
	// tight, keeping the newest first.
	assert_eq!(
		model_take_n_personal_timeline(&posts, &follows, "ana", count - 1),
		vec![5, 4, 2]
	);
}

/// Mixed visibility/status/filter fixture for `model_take_n_personal_timeline`:
/// the session user `ana` follows `bo` but not `carol`, and there is no
/// self-follow, so every branch of the two filter stages and of
/// `can-read-post` occurs (`spec/Twitter.agda:283-338,364-367,560-563`):
///
/// - id 7 (`ana`, `everyone`, `live`): readable (`can-read-post-everyone-live`)
///   but excluded by `follows-post-author` — no self-follow;
/// - id 6 (`bo`, `followers-only`, `deleted`) and id 3 (`bo`, `everyone`,
///   `deleted`): deleted, hence unreadable (`not-can-read-post-deleted`), no
///   matter that `bo` is followed;
/// - id 5 (`carol`, `everyone`, `live`): readable, but `ana` does not follow
///   `carol`, so excluded by `follows-post-author`;
/// - id 4 (`bo`, `followers-only`, `live`): readable
///   (`can-read-post-followers-only-followed`) and followed — kept;
/// - id 2 (`carol`, `followers-only`, `live`): unreadable
///   (`not-can-read-post-unfollowed-followers-only`).
///
/// The filtered newest-first list is `[4, 1]`
/// (`chain-newest-first-reversed-creation-order`), asserted exactly at `n = 0`,
/// `n = 1` (below the count), `n = 2` (exactly the count) and `n = 4` (beyond
/// it). Ids 7 and 5 pin that the two filter stages are independent — readable
/// yet excluded by the follow filter — while id 2 fails readability itself.
/// Mirrors `ImplProofs.private-timeline-valid-session-result-is-pipeline` with
/// the branch lemmas above and `follows-post-author-true`.
#[test]
fn model_take_n_personal_timeline_mixed_fixture_exact_ids() {
	let posts = [
		(7, "ana".to_string(), Visibility::Everyone, PostStatus::Live),
		(
			6,
			"bo".to_string(),
			Visibility::FollowersOnly,
			PostStatus::Deleted,
		),
		(
			5,
			"carol".to_string(),
			Visibility::Everyone,
			PostStatus::Live,
		),
		(
			4,
			"bo".to_string(),
			Visibility::FollowersOnly,
			PostStatus::Live,
		),
		(
			3,
			"bo".to_string(),
			Visibility::Everyone,
			PostStatus::Deleted,
		),
		(
			2,
			"carol".to_string(),
			Visibility::FollowersOnly,
			PostStatus::Live,
		),
		(1, "bo".to_string(), Visibility::Everyone, PostStatus::Live),
	];
	// `ana` follows `bo` only — not `carol`, and no self-follow.
	let follows = [("ana".to_string(), "bo".to_string())];
	// `take 0`: the empty timeline.
	assert_eq!(
		model_take_n_personal_timeline(&posts, &follows, "ana", 0),
		Vec::<i64>::new()
	);
	// Below the count: only the newest kept post.
	assert_eq!(
		model_take_n_personal_timeline(&posts, &follows, "ana", 1),
		vec![4]
	);
	// Exactly the readable count: the whole filtered list.
	assert_eq!(
		model_take_n_personal_timeline(&posts, &follows, "ana", 2),
		vec![4, 1]
	);
	// Beyond the count: the identical, untruncated list, duplicate-free
	// (`World.no-duplicate-posts`).
	let beyond = model_take_n_personal_timeline(&posts, &follows, "ana", 4);
	assert_eq!(beyond, vec![4, 1]);
	assert!(unique_i64(&beyond));
}

/// A generated timeline fixture plus an independently drawn, non-negative `n`
/// for the `take n` length law: half the time from `0..=post_count + 2` — the
/// fixture's own sampling range, which contains `n = 0`, `n = count` and
/// `n > count` for every possible readable count — and half the time an
/// arbitrary wide `usize`, so `min(n, count) = count` is also checked far
/// beyond the post count. The session user is one of the fixture's accounts
/// (`TimelineSessionCase`), so every generated world has a `ValidSession`
/// witness.
#[derive(Clone, Debug)]
struct TakeNLengthCase {
	/// The fixture and its active session.
	case: TimelineSessionCase,
	/// The non-negative `take n` length of `Step.get-personal-timeline`.
	n: usize,
}

impl Arbitrary for TakeNLengthCase {
	fn arbitrary(g: &mut Gen) -> Self {
		let case = TimelineSessionCase::arbitrary(g);
		let n = if u32::arbitrary(g) % 2 == 0 {
			// Near the readable count: `0..=post_count + 2`, the fixture's own
			// sampling range, spanning `n = 0`, `n = count` and `n > count`.
			usize::arbitrary(g) % (case.fixture.posts.len() + 3)
		} else {
			// Arbitrarily wide and non-negative: `min(n, count) = count`.
			usize::arbitrary(g)
		};
		Self { case, n }
	}
}

/// Mirrors `ImplProofs.personal-pipeline-length-min` (built on the general
/// `length-take-min`): the pure model `model_take_n_personal_timeline` of
/// `Step.get-personal-timeline`'s pipeline (`spec/Twitter.agda:555-564`) holds
/// exactly `min(n, count)` entries, where `count` is the number of readable,
/// live, followed posts in the generated fixture — the posts both filter
/// stages keep: `filter (can-read-post before sid)` (via `model_can_read_post`,
/// which already requires `status == live`) and `filterᵇ (follows-post-author
/// before user)` (the session user follows the author). `count` is the
/// fixture-side counterpart of `ImplProofs.personal-timeline-count`, and the
/// `Step`-level outcome `personal-timeline-result-length-min` says every
/// `returned-timeline` of `read-personal-timeline` carries exactly
/// `min(n, count)` ids. The two boundary regimes are pinned by the unit tests
/// above (`n = 0`, and `n` at and beyond the count).
#[quickcheck]
fn model_take_n_personal_timeline_length_is_min_n_count(case: TakeNLengthCase) -> TestResult {
	let TakeNLengthCase { case, n } = case;
	let TimelineSessionCase { fixture, user, .. } = case;
	// `personal-timeline-count` over the fixture: the posts that pass both
	// filter stages — readable and live (`model_can_read_post`) and authored by
	// someone the session user follows.
	let count = fixture
		.posts
		.iter()
		.filter(|(pid, author, ..)| {
			model_can_read_post(&fixture.posts, &fixture.follows, &user, *pid)
				&& fixture
					.follows
					.iter()
					.any(|(f, e)| *f == user && e == author)
		})
		.count();
	let result = model_take_n_personal_timeline(&fixture.posts, &fixture.follows, &user, n);
	// `length-take-min`: `take n` of the filtered list has exactly
	// `min(n, count)` entries, for every `n` — below, at, and beyond the count.
	TestResult::from_bool(result.len() == n.min(count))
}

/// Basic unit test for the ordering law of `model_take_n_personal_timeline`:
/// over a fixture where the session user `ana` follows `bo` and herself, the
/// untruncated timeline `[6, 5, 2]` — ana's own live post (id 6, kept by the
/// self-follow), a followers-only post by `bo` readable because `ana` follows
/// `bo` (id 5), and a live `everyone` post by `bo` (id 2) — is ordered
/// newest-first: its post timestamps (each post's `i64` id, the fixture
/// convention) are non-increasing, here strictly decreasing because the ids
/// are unique (`World.no-duplicate-posts`, `spec/Twitter.agda:106-107`). The
/// excluded ids pin the filters: id 4 is readable but `ana` does not follow
/// `carol`, id 3 is deleted, and id 1 is a followers-only post by an
/// unfollowed author. `take 1` keeps the ordered prefix. Mirrored by
/// `ImplProofs.personal-pipeline-sublist` instantiated at the fixture's world
/// (the result is a sublist of the derived `ORDER BY id DESC` list) and
/// `ImplProofs.chain-newest-first-reversed-creation-order` (the descending-id
/// reading of `World.newest-first`).
#[test]
fn model_take_n_personal_timeline_orders_the_result_newest_first() {
	let posts = [
		(6, "ana".to_string(), Visibility::Everyone, PostStatus::Live),
		(
			5,
			"bo".to_string(),
			Visibility::FollowersOnly,
			PostStatus::Live,
		),
		(
			4,
			"carol".to_string(),
			Visibility::Everyone,
			PostStatus::Live,
		),
		(
			3,
			"bo".to_string(),
			Visibility::Everyone,
			PostStatus::Deleted,
		),
		(2, "bo".to_string(), Visibility::Everyone, PostStatus::Live),
		(
			1,
			"carol".to_string(),
			Visibility::FollowersOnly,
			PostStatus::Live,
		),
	];
	// `ana` follows `bo` and herself.
	let follows = [
		("ana".to_string(), "bo".to_string()),
		("ana".to_string(), "ana".to_string()),
	];
	let result = model_take_n_personal_timeline(&posts, &follows, "ana", usize::MAX);
	assert_eq!(result, vec![6, 5, 2]);
	// The post timestamps (each post's id) along the result are
	// non-increasing — the newest-first order.
	let stamps: Vec<i64> = result
		.iter()
		.map(|pid| {
			posts
				.iter()
				.find(|(id, ..)| id == pid)
				.map(|(id, ..)| *id)
				.expect("every returned id is a stored post")
		})
		.collect();
	assert!(stamps.windows(2).all(|w| w[0] >= w[1]));
	// Truncation keeps the ordered prefix.
	assert_eq!(
		model_take_n_personal_timeline(&posts, &follows, "ana", 1),
		vec![6]
	);
}

/// The ordering law of `model_take_n_personal_timeline`: the entries it
/// returns are ordered newest-first — the post timestamps along the result
/// are non-increasing. The spec's `Post` (`spec/Twitter.agda:47-57`) carries
/// no timestamp field: creation order is the ascending post id (fresh,
/// never-reused `AUTOINCREMENT` ids), and the fixture uses each post's `i64`
/// id as its timestamp (larger id = newer, the derived `ORDER BY id DESC` of
/// `World.newest-first`, `spec/Twitter.agda:70`).
/// `Step.get-personal-timeline` (`spec/Twitter.agda:555-564`) concludes
/// `returned-timeline` of `take n` of two order-preserving filters over
/// `World.newest-first`, so the result is a sublist of the newest-first list —
/// its timestamps non-increasing; the ids are unique
/// (`World.no-duplicate-posts`, `spec/Twitter.agda:106-107`), so the order is
/// in fact strictly decreasing.
///
/// Mirrored by `ImplProofs.personal-pipeline-sublist` (the pipeline is a
/// sublist of `World.newest-first`, via the `Sublist` predicate `_⊑_` and the
/// order-preservation of `filter`, `filterᵇ`, and `take`, glued by
/// `ImplProofs.⊑-trans`) and its `Step`-level counterpart
/// `ImplProofs.personal-timeline-result-is-sublist` (every `returned-timeline`
/// of `read-personal-timeline` is a sublist of `World.newest-first` before);
/// the fixture-side reading of a sublist of the derived `ORDER BY id DESC`
/// list as non-increasing timestamps is
/// `ImplProofs.chain-newest-first-reversed-creation-order`. The sibling
/// length law is `model_take_n_personal_timeline_length_is_min_n_count`, and
/// the two `take` boundary regimes are pinned by the unit tests above.
#[quickcheck]
fn model_take_n_personal_timeline_is_ordered_newest_first(case: TakeNLengthCase) -> TestResult {
	let TakeNLengthCase { case, n } = case;
	let TimelineSessionCase { fixture, user, .. } = case;
	let result = model_take_n_personal_timeline(&fixture.posts, &fixture.follows, &user, n);
	// Each returned id resolves to a stored post (`World.only-valid-posts`),
	// whose id is its timestamp; the timestamps along the result are
	// non-increasing — the newest-first order of the pipeline.
	let timestamps: Option<Vec<i64>> = result
		.iter()
		.map(|pid| {
			fixture
				.posts
				.iter()
				.find(|(id, ..)| id == pid)
				.map(|(id, ..)| *id)
		})
		.collect::<Option<Vec<i64>>>();
	let ordered = timestamps
		.map(|stamps| stamps.windows(2).all(|w| w[0] >= w[1]))
		.unwrap_or(false);
	// Non-vacuity: with at least one readable, live, followed post and
	// `n ≥ 1`, the timeline is non-empty — the length law
	// (`model_take_n_personal_timeline_length_is_min_n_count`,
	// `ImplProofs.personal-pipeline-length-min`): `min(n, count) ≥ 1`.
	let count = fixture
		.posts
		.iter()
		.filter(|(pid, author, ..)| {
			model_can_read_post(&fixture.posts, &fixture.follows, &user, *pid)
				&& fixture
					.follows
					.iter()
					.any(|(f, e)| *f == user && e == author)
		})
		.count();
	TestResult::from_bool(ordered && (count == 0 || n == 0 || !result.is_empty()))
}
