//! Token and post identifiers, represented as `u128` per AGENTS.md.
//!
//! The spec's `CreateNew` must be a cryptographically secure pseudo-random
//! generator, not a counter: every id is drawn from the OS CSPRNG via
//! `getrandom`, and callers retry on collision against the database so the
//! spec invariants `only-used-pids` / `only-used-sids` hold.

use std::fmt;
use std::str::FromStr;

/// Draw a cryptographically secure random `u128`.
fn random_u128() -> u128 {
	let mut bytes = [0u8; 16];
	getrandom::fill(&mut bytes).expect("getrandom: OS CSPRNG unavailable");
	u128::from_le_bytes(bytes)
}

macro_rules! identifier {
	($name:ident) => {
		/// A fresh identifier drawn from the CSPRNG.
		#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
		pub struct $name(pub u128);

		impl $name {
			/// A fresh identifier drawn from the CSPRNG.
			pub fn new() -> Self {
				$name(random_u128())
			}
		}

		impl fmt::Display for $name {
			fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
				write!(f, "{}", self.0)
			}
		}

		impl FromStr for $name {
			type Err = std::num::ParseIntError;
			fn from_str(s: &str) -> Result<Self, Self::Err> {
				s.parse::<u128>().map($name)
			}
		}
	};
}

identifier!(SessionId);
identifier!(PostId);

#[cfg(test)]
mod tests {
	use super::*;
	use quickcheck_macros::quickcheck;
	use std::collections::HashSet;

	/// Property: ids drawn from the CSPRNG are unique over many draws.
	/// Mirrors the Agda-side uniqueness expectation for `CreateNew`.
	#[quickcheck]
	fn qc_ids_unique(session: u16, posts: u16) -> bool {
		let mut sids: HashSet<SessionId> = HashSet::new();
		let mut pids: HashSet<PostId> = HashSet::new();
		for _ in 0..session.max(1) {
			sids.insert(SessionId::new());
		}
		for _ in 0..posts.max(1) {
			pids.insert(PostId::new());
		}
		sids.len() == session.max(1) as usize && pids.len() == posts.max(1) as usize
	}

	/// Property: ids are not a trivial increment of the last issued id.
	/// A counter generator would make every consecutive pair satisfy
	/// `second == first + 1`; a CSPRNG makes that happen for at most a
	/// negligible fraction of the 63 pairs drawn here.
	#[quickcheck]
	fn qc_ids_not_sequential(seed: u8) -> bool {
		// Vary the run length with the seed: a counter generator would show
		// consecutive increments at any length, and different lengths exercise
		// different allocation/draw paths.
		let n = 64 + usize::from(seed);
		let mut ids = Vec::with_capacity(n);
		for _ in 0..n {
			ids.push(SessionId::new());
		}
		let consecutive_increments = ids
			.windows(2)
			.filter(|w| w[1].0 == w[0].0.wrapping_add(1))
			.count();
		consecutive_increments == 0
	}

	/// Property: parsing and display round-trip every u128. The database
	/// stores ids as decimal TEXT and looks them up by string equality, so
	/// this round-trip is what makes the encoding injective (see the
	/// id-encoding lemmas in ImplProofs.agda).
	#[quickcheck]
	fn qc_ids_roundtrip(v: u128) -> bool {
		let id = PostId(v);
		id.to_string().parse::<PostId>() == Ok(id) && id.0 == v
	}
}
