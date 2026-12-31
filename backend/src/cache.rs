//! A RAM cache bounded by entry count and entry age.
//!
//! The HTTP layer keeps the world in memory, but the derived read results
//! (post views and timelines) are recomputed from it on every request.  This
//! module caches those results so repeated reads are served from RAM instead
//! of being recomputed.  Every cache is bounded two ways:
//!
//! * **Count**: at most `max_entries` entries are held; inserting past the
//!   bound evicts the oldest-inserted entry (the one with the smallest
//!   insertion counter).  Eviction only happens on a miss — a cache hit never
//!   displaces anything — so a bounded working set is never churned.
//! * **Time**: an entry is only fresh for `ttl_ms` milliseconds after it was
//!   inserted; expired entries are treated as misses and dropped.
//!
//! The cache is write-through from the caller's side: it is only ever filled
//! after a value has been computed, and it is cleared whenever the world is
//! mutated, so a cached entry can never outlive the state it was computed
//! from.  The `hits`/`misses` counters exist so the network integration tests
//! can observe the cache over HTTP.
//!
//! The mechanics (lookup, expiry, count bound, oldest-first eviction) are
//! proved in `backend/ImplProofs.agda` section 14 and checked with QuickCheck
//! in `backend/tests/properties.rs`, including a differential property that
//! runs random op sequences against a reference transcription of the §14 model.
use std::collections::BTreeMap;

/// Milliseconds since the Unix epoch; the cache's time unit.
pub type Timestamp = u64;

/// A cached entry: the insertion counter (lowest = oldest), the insertion
/// time, and the value.
type Entry<V> = (u64, Timestamp, V);

/// A cache of `V` values keyed by `K`, bounded by entry count and entry age.
pub struct Cache<K, V> {
	max_entries: usize,
	ttl_ms: u64,
	/// Monotonic insertion counter; the smallest value is the oldest entry.
	seq: u64,
	entries: BTreeMap<K, Entry<V>>,
	hits: u64,
	misses: u64,
}

impl<K: Ord + Clone, V: Clone> Cache<K, V> {
	/// A cache holding at most `max_entries` entries, each fresh for `ttl_ms`
	/// milliseconds.  `max_entries == 0` disables the cache.
	pub fn new(max_entries: usize, ttl_ms: u64) -> Self {
		Cache {
			max_entries,
			ttl_ms,
			seq: 0,
			entries: BTreeMap::new(),
			hits: 0,
			misses: 0,
		}
	}

	/// Look up `key` at time `now`: the value of a fresh (non-expired) entry.
	/// `None` on a miss; an expired entry is dropped so the next `insert`
	/// starts clean.
	pub fn get(&mut self, key: &K, now: Timestamp) -> Option<V> {
		// Copy the entry out so the map borrow ends before mutating it.
		let found = self
			.entries
			.get(key)
			.map(|(_, at, value)| (*at, value.clone()));
		match found {
			Some((at, value)) if self.fresh(at, now) => {
				self.hits += 1;
				Some(value)
			}
			Some(_) => {
				self.entries.remove(key);
				self.misses += 1;
				None
			}
			None => {
				self.misses += 1;
				None
			}
		}
	}

	/// Insert `key` with `value` at time `now`, evicting the oldest-inserted
	/// entries while the cache is over its count bound.  A disabled cache
	/// (`max_entries == 0`) stores nothing.
	pub fn insert(&mut self, key: K, now: Timestamp, value: V) {
		if self.max_entries == 0 {
			return;
		}
		self.seq += 1;
		self.entries.insert(key, (self.seq, now, value));
		// At most one eviction per insert: the map held at most `max_entries`
		// entries before the insert.
		while self.entries.len() > self.max_entries {
			let Some(oldest) = self.oldest_key() else {
				break;
			};
			self.entries.remove(&oldest);
		}
	}

	/// Drop every entry (the counters and bounds are kept).
	pub fn clear(&mut self) {
		self.entries.clear();
	}

	/// The number of entries currently held.
	pub fn len(&self) -> usize {
		self.entries.len()
	}

	/// Whether the cache is empty.
	pub fn is_empty(&self) -> bool {
		self.entries.is_empty()
	}

	/// The count bound.
	pub fn max_entries(&self) -> usize {
		self.max_entries
	}

	/// The age bound in milliseconds.
	pub fn ttl_ms(&self) -> u64 {
		self.ttl_ms
	}

	/// Cache hits since startup.
	pub fn hits(&self) -> u64 {
		self.hits
	}

	/// Cache misses since startup.
	pub fn misses(&self) -> u64 {
		self.misses
	}

	/// Whether an entry inserted at `at` is still fresh at `now`.
	fn fresh(&self, at: Timestamp, now: Timestamp) -> bool {
		now.saturating_sub(at) <= self.ttl_ms
	}

	/// The key of the entry with the smallest insertion counter (oldest).  The
	/// map is bounded by `max_entries`, so this scan is bounded.
	fn oldest_key(&self) -> Option<K> {
		self.entries
			.iter()
			.min_by_key(|(_, (seq, _, _))| *seq)
			.map(|(key, _)| key.clone())
	}
}
