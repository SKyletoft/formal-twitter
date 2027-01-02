//! Bounded, TTL-expiring caches.
//!
//! The world state never lives entirely in RAM: every cache below is
//! capacity-bounded with LRU eviction, and entries expire after a TTL.
//! Serving slightly stale data within the TTL is acceptable per AGENTS.md,
//! but every mutation invalidates or refreshes the entries it touched, so
//! nothing this process wrote is ever served stale from its own caches.
//!
//! Posts are cached *without* their likes/replies lists (those are fetched
//! from the database on demand), so likes and replies need no invalidation;
//! only deletion mutates a cached post field (its status).

use std::collections::{BTreeMap, HashMap};
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use crate::ids::{PostId, SessionId};
use crate::model::{Account, PostCore, SessionStatus};

/// One cache entry: value, insertion deadline, and last-use sequence.
struct Entry<V> {
	value: V,
	deadline: Instant,
	last_used: u64,
}

/// A capacity-bounded map whose entries expire after `ttl`.
/// Eviction is LRU by last use; expiry is checked lazily on read.
pub struct TtlMap<K, V> {
	entries: HashMap<K, Entry<V>>,
	lru: BTreeMap<u64, K>,
	clock: u64,
	capacity: usize,
	ttl: Duration,
}

impl<K, V> TtlMap<K, V>
where
	K: std::hash::Hash + Eq + Clone,
{
	pub fn new(capacity: usize, ttl: Duration) -> Self {
		TtlMap {
			entries: HashMap::with_capacity(capacity.min(1024)),
			lru: BTreeMap::new(),
			clock: 0,
			capacity: capacity.max(1),
			ttl,
		}
	}

	fn tick(&mut self) -> u64 {
		self.clock = self.clock.wrapping_add(1);
		self.clock
	}

	/// Return a cached live value, refreshing its LRU position. The entry's
	/// previous position is dropped, so the eviction search never sees a
	/// stale sequence belonging to a just-read key.
	pub fn get(&mut self, key: &K) -> Option<&V> {
		let expired = matches!(self.entries.get(key), Some(e) if e.deadline <= Instant::now());
		if expired {
			self.remove_at(key);
			return None;
		}
		let seq = self.tick();
		if let Some(entry) = self.entries.get_mut(key) {
			let previous = entry.last_used;
			entry.last_used = seq;
			self.lru.remove(&previous);
			self.lru.insert(seq, key.clone());
			return Some(&entry.value);
		}
		None
	}

	pub fn get_owned(&mut self, key: &K) -> Option<V>
	where
		V: Clone,
	{
		self.get(key).cloned()
	}

	pub fn put(&mut self, key: K, value: V) {
		let seq = self.tick();
		if let Some(old) = self.entries.insert(
			key.clone(),
			Entry {
				value,
				deadline: Instant::now() + self.ttl,
				last_used: seq,
			},
		) {
			self.lru.remove(&old.last_used);
		}
		self.lru.insert(seq, key);
		while self.len() > self.capacity {
			if let Some((_, victim)) = self.lru.iter().next().map(|(s, k)| (*s, k.clone())) {
				self.remove_at(&victim);
			} else {
				break;
			}
		}
	}

	pub fn remove(&mut self, key: &K) {
		self.remove_at(key);
	}

	/// Drop every entry. Only tests need this: it simulates state changing
	/// behind the server's back (e.g. sessions expiring in another process).
	#[cfg(test)]
	pub fn clear(&mut self) {
		self.entries.clear();
		self.lru.clear();
	}

	fn remove_at(&mut self, key: &K) {
		if let Some(entry) = self.entries.remove(key) {
			self.lru.remove(&entry.last_used);
		}
	}

	pub fn len(&self) -> usize {
		self.entries.len()
	}
}

fn now_millis() -> i64 {
	SystemTime::now()
		.duration_since(UNIX_EPOCH)
		.map(|d| d.as_millis() as i64)
		.unwrap_or(0)
}

/// A cached session row: status, username and absolute expiry (ms).
#[derive(Clone)]
pub struct CachedSession {
	pub status: SessionStatus,
	pub expires_at: i64,
}

impl CachedSession {
	/// Expired sessions behave exactly like revoked ones (the spec's
	/// `session-timeout` turns active sessions into revoked ones as time
	/// passes; we treat "past TTL" as already timed out).
	pub fn is_live(&self) -> bool {
		matches!(self.status, SessionStatus::Active(_)) && self.expires_at > now_millis()
	}
}

/// All caches the server keeps, keyed by entity.
pub struct WorldCache {
	pub accounts: TtlMap<String, Account>,
	pub sessions: TtlMap<SessionId, CachedSession>,
	pub posts: TtlMap<PostId, PostCore>,
}

impl WorldCache {
	pub fn new() -> Self {
		WorldCache {
			accounts: TtlMap::new(4096, Duration::from_secs(60)),
			sessions: TtlMap::new(4096, Duration::from_secs(30)),
			posts: TtlMap::new(8192, Duration::from_secs(60)),
		}
	}
}

impl Default for WorldCache {
	fn default() -> Self {
		Self::new()
	}
}

#[cfg(test)]
mod tests {
	use super::*;
	use quickcheck_macros::quickcheck;

	/// Property: a just-written entry is immediately readable (the write sits
	/// at the most-recently-used front and cannot be the eviction victim) and
	/// the map never exceeds its capacity.
	#[quickcheck]
	fn qc_ttl_and_capacity(ops: Vec<(u32, u32)>) -> bool {
		let mut map: TtlMap<u32, u32> = TtlMap::new(4, Duration::from_secs(3600));
		for (k, v) in ops {
			map.put(k, v);
			if map.len() > 4 || map.get(&k) != Some(&v) {
				return false;
			}
		}
		true
	}

	/// Property: get returns exactly the values that were put (modulo LRU
	/// eviction of the least recently used keys beyond capacity).
	#[quickcheck]
	fn qc_get_returns_puts(ops: Vec<(u32, u32)>) -> bool {
		let mut map: TtlMap<u32, u32> = TtlMap::new(8, Duration::from_secs(3600));
		let mut last: HashMap<u32, u32> = HashMap::new();
		for (k, v) in ops {
			map.put(k, v);
			last.insert(k, v);
		}
		// Every key still inside the map must return its last value.
		for (k, v) in &last {
			if let Some(got) = map.get(k)
				&& got != v
			{
				return false;
			}
		}
		true
	}

	/// Property: the map behaves exactly like a most-recently-used-first
	/// list truncated at its capacity. A reference model tracks every key's
	/// last use and evicts the least recently used key beyond capacity; the
	/// real map must agree after every single operation — which pins down
	/// the eviction *order*, not just the size: a key that was read recently
	/// must survive the eviction that a stale key takes.
	#[quickcheck]
	fn qc_lru_order(ops: Vec<(u8, u32, u32)>) -> bool {
		const CAP: usize = 4;
		let mut map: TtlMap<u32, u32> = TtlMap::new(CAP, Duration::from_secs(3600));
		// key -> (value, last-used sequence); evict the smallest sequence.
		let mut model: HashMap<u32, (u32, u64)> = HashMap::new();
		let mut clock: u64 = 0;
		for (kind, k, v) in ops {
			let k = k % 8;
			clock += 1;
			match kind % 3 {
				0 => {
					map.put(k, v);
					model.remove(&k);
					model.insert(k, (v, clock));
					while model.len() > CAP {
						let victim = model
							.iter()
							.min_by_key(|(_, (_, seq))| *seq)
							.map(|(key, _)| *key)
							.unwrap();
						model.remove(&victim);
					}
				}
				1 => {
					// A hit refreshes the key's recency; a miss changes nothing.
					let hit = map.get(&k).is_some();
					if hit != model.contains_key(&k) {
						return false;
					}
					if hit {
						let (val, _) = model[&k];
						model.remove(&k);
						model.insert(k, (val, clock));
					}
				}
				_ => {
					map.remove(&k);
					model.remove(&k);
				}
			}
		}
		if map.len() != model.len() {
			return false;
		}
		// Probe every key: reads never evict, so the membership check is
		// unaffected by the probing itself.
		for k in 0..8 {
			match model.get(&k) {
				Some((val, _)) => {
					if map.get(&k) != Some(val) {
						return false;
					}
				}
				None => {
					if map.get(&k).is_some() {
						return false;
					}
				}
			}
		}
		true
	}

	/// Property: removing a key makes it unreadable immediately and keeps len
	/// consistent with the number of live entries.
	#[quickcheck]
	fn qc_remove(ops: Vec<(u32, u32)>) -> bool {
		let mut map: TtlMap<u32, u32> = TtlMap::new(16, Duration::from_secs(3600));
		for (k, v) in &ops {
			map.put(*k, *v);
		}
		let before = map.len();
		let mut removed = 0;
		for (k, _) in &ops {
			if map.get(k).is_some() {
				map.remove(k);
				removed += 1;
			}
			if map.get(k).is_some() {
				return false;
			}
		}
		let all_gone = ops.iter().all(|(k, _)| map.get(k).is_none());
		map.len() + removed == before && all_gone
	}

	/// Property: entries expire after the TTL elapses. A zero TTL means the
	/// entry is already expired on read; with a real TTL the entry is served
	/// before its deadline and gone after it. The seed varies the deadline so
	/// the runs are not identical.
	#[quickcheck]
	fn qc_expiry(seed: u8) -> bool {
		let mut zero: TtlMap<u32, u32> = TtlMap::new(4, Duration::from_secs(0));
		zero.put(1, 42);
		if zero.get(&1).is_some() {
			return false;
		}
		let ttl = Duration::from_millis(20 + u64::from(seed % 16));
		let mut map: TtlMap<u32, u32> = TtlMap::new(4, ttl);
		map.put(1, 42);
		if map.get(&1) != Some(&42) {
			return false;
		}
		std::thread::sleep(ttl + Duration::from_millis(10));
		map.get(&1).is_none()
	}
}
