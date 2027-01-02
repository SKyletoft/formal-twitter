//! Domain types mirroring `spec/Twitter.agda`.

use crate::ids::{PostId, SessionId};

/// `data Visibility`: everyone | followers-only
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Visibility {
	Everyone,
	FollowersOnly,
}

impl Visibility {
	pub fn to_db(self) -> i32 {
		match self {
			Visibility::Everyone => 0,
			Visibility::FollowersOnly => 1,
		}
	}

	pub fn from_db(v: i32) -> Option<Self> {
		match v {
			0 => Some(Visibility::Everyone),
			1 => Some(Visibility::FollowersOnly),
			_ => None,
		}
	}
}

/// `data PostStatus`: live | deleted
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PostStatus {
	Live,
	Deleted,
}

impl PostStatus {
	pub fn to_db(self) -> i32 {
		match self {
			PostStatus::Live => 0,
			PostStatus::Deleted => 1,
		}
	}

	pub fn from_db(v: i32) -> Option<Self> {
		match v {
			0 => Some(PostStatus::Live),
			1 => Some(PostStatus::Deleted),
			_ => None,
		}
	}
}

/// `record Account`: the password is already hashed (spec note), and the
/// implementation additionally hashes it with sha256 before storage.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Account {
	pub password: String,
	pub default_visibility: Visibility,
}

/// `data SessionStatus`: unused | active username | revoked.
/// `Unused` is represented by the absence of a row in the sessions table.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum SessionStatus {
	Unused,
	Active(String),
	Revoked,
}

/// Core post fields as cached; likes and replies are fetched on demand so
/// that liking, unliking and replying never require cache invalidation.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct PostCore {
	pub id: PostId,
	pub author: String,
	pub text: String,
	pub visibility: Visibility,
	pub status: PostStatus,
	pub parent: Option<PostId>,
}

/// `data Command`
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Command {
	Publish(SessionId, String, Option<PostId>),
	Delete(SessionId, PostId),
	ReadPost(Option<SessionId>, PostId),
	ReadPersonalTimeline(SessionId, u64),
	ReadGlobalTimeline(Option<SessionId>, u64),
	Authenticate(String, String),
	RevokeToken(SessionId),
	Register(String, String),
	Follow(SessionId, String),
	Unfollow(SessionId, String),
	Like(SessionId, PostId),
	Unlike(SessionId, PostId),
	TimePasses,
}

/// `data Result`
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Outcome {
	Success,
	Denied,
	Expired,
	LoginFailed,
	SignupFailed,
	ReturnedTimeline(Vec<PostId>),
	IssuedSession(SessionId),
	CreatedPost(PostId),
	ReturnedPost {
		author: String,
		text: String,
		likes: usize,
		replies: Vec<PostId>,
		parent: Option<PostId>,
	},
}

/// The session id carried by a command, mirroring `extract-sid`.
pub fn extract_sid(cmd: &Command) -> Option<SessionId> {
	match cmd {
		Command::Publish(sid, _, _) => Some(*sid),
		Command::Delete(sid, _) => Some(*sid),
		Command::ReadPost(msid, _) => *msid,
		Command::ReadPersonalTimeline(sid, _) => Some(*sid),
		Command::ReadGlobalTimeline(msid, _) => *msid,
		Command::Authenticate(_, _) => None,
		Command::RevokeToken(sid) => Some(*sid),
		Command::Register(_, _) => None,
		Command::Follow(sid, _) => Some(*sid),
		Command::Unfollow(sid, _) => Some(*sid),
		Command::Like(sid, _) => Some(*sid),
		Command::Unlike(sid, _) => Some(*sid),
		Command::TimePasses => None,
	}
}

/// Test-only generator for every command shape, shared by this module's
/// properties and `spec_tests`.
#[cfg(test)]
impl quickcheck::Arbitrary for Command {
	fn arbitrary(g: &mut quickcheck::Gen) -> Self {
		let sid = SessionId(u128::arbitrary(g));
		let pid = PostId(u128::arbitrary(g));
		let txt = String::arbitrary(g);
		let user = String::arbitrary(g);
		let n = u64::arbitrary(g);
		match u8::arbitrary(g) % 16 {
			0 => Command::Publish(sid, txt, None),
			1 => Command::Publish(sid, txt, Some(pid)),
			2 => Command::Delete(sid, pid),
			3 => Command::ReadPost(None, pid),
			4 => Command::ReadPost(Some(sid), pid),
			5 => Command::ReadPersonalTimeline(sid, n),
			6 => Command::ReadGlobalTimeline(None, n),
			7 => Command::ReadGlobalTimeline(Some(sid), n),
			8 => Command::Authenticate(user, txt),
			9 => Command::RevokeToken(sid),
			10 => Command::Register(user, txt),
			11 => Command::Follow(sid, user),
			12 => Command::Unfollow(sid, user),
			13 => Command::Like(sid, pid),
			14 => Command::Unlike(sid, pid),
			_ => Command::TimePasses,
		}
	}
}

#[cfg(test)]
mod tests {
	use super::*;
	use quickcheck::Arbitrary;
	use quickcheck::Gen;
	use quickcheck_macros::quickcheck;

	impl Arbitrary for Visibility {
		fn arbitrary(g: &mut Gen) -> Self {
			if bool::arbitrary(g) {
				Visibility::Everyone
			} else {
				Visibility::FollowersOnly
			}
		}
	}

	impl Arbitrary for PostStatus {
		fn arbitrary(g: &mut Gen) -> Self {
			if bool::arbitrary(g) {
				PostStatus::Live
			} else {
				PostStatus::Deleted
			}
		}
	}

	/// Property: every Visibility/PostStatus round-trips through the database
	/// encoding, so the spec's decidable equality is preserved by storage.
	#[quickcheck]
	fn qc_enum_roundtrip(v: Visibility, s: PostStatus) -> bool {
		Visibility::from_db(v.to_db()) == Some(v) && PostStatus::from_db(s.to_db()) == Some(s)
	}

	/// Property: extract-sid agrees with the spec's definition on every
	/// command shape (the spec defines it by casing on the command). The
	/// behavioural counterpart — that expiry fires exactly for commands
	/// carrying an invalid session — is `spec_tests::qc_expired_iff_extract_sid`.
	#[quickcheck]
	fn qc_extract_sid(cmd: Command) -> bool {
		let expected = match &cmd {
			Command::Publish(sid, _, _) => Some(*sid),
			Command::Delete(sid, _) => Some(*sid),
			Command::ReadPost(msid, _) => *msid,
			Command::ReadPersonalTimeline(sid, _) => Some(*sid),
			Command::ReadGlobalTimeline(msid, _) => *msid,
			Command::Authenticate(_, _) => None,
			Command::RevokeToken(sid) => Some(*sid),
			Command::Register(_, _) => None,
			Command::Follow(sid, _) => Some(*sid),
			Command::Unfollow(sid, _) => Some(*sid),
			Command::Like(sid, _) => Some(*sid),
			Command::Unlike(sid, _) => Some(*sid),
			Command::TimePasses => None,
		};
		extract_sid(&cmd) == expected
	}
}
