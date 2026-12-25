//! QuickCheck property tests for the spec invariants that the Diesel schema
//! is designed to enforce. Each property below has a matching proof in
//! `backend/ImplProofs.agda`, and checks the same thing.

use std::collections::BTreeSet;

use quickcheck::{Arbitrary, Gen, TestResult};
use quickcheck_macros::quickcheck;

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

/// Fresh-id allocation, mirroring the schema's `AUTOINCREMENT` columns: each
/// allocation returns an id outside the used set and extends it — the spec's
/// `CreateNew` (`spec/Helpers.agda`), needed by `login` (which requires
/// `session-at sid ≡ unused`) and by `PostIsNew`
/// (`World.post-at before pid ≡ nothing`).
fn allocate(used: &BTreeSet<i64>) -> (BTreeSet<i64>, i64) {
	let sid = used.iter().next_back().map_or(0, |m| m + 1);
	let mut used = used.clone();
	used.insert(sid);
	(used, sid)
}

#[derive(Clone, Debug)]
struct AllocCase {
	used: BTreeSet<i64>,
}

impl Arbitrary for AllocCase {
	fn arbitrary(g: &mut Gen) -> Self {
		let n = usize::arbitrary(g) % 10;
		let mut used = BTreeSet::new();
		while used.len() < n {
			used.insert(i64::arbitrary(g) % 1000);
		}
		Self { used }
	}
}

/// Mirrors `ImplProofs.allocations-distinct`: two successive fresh-id
/// allocations never repeat an id, and each allocated id is fresh with
/// respect to the used set at the time of allocation.
#[quickcheck]
fn successive_allocations_are_distinct(case: AllocCase) -> TestResult {
	let AllocCase { used } = case;
	let (used1, sid1) = allocate(&used);
	let (_used2, sid2) = allocate(&used1);
	TestResult::from_bool(
		// first allocation is fresh w.r.t. the input used set
		!used.contains(&sid1)
			// allocations-distinct
			&& sid1 != sid2
			// second allocation is fresh w.r.t. the extended used set
			&& !used1.contains(&sid2),
	)
}
