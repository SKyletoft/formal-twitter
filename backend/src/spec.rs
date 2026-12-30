//! The vocabulary of `spec/Twitter.agda`.

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct SessionId(pub u128);

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct PostId(pub u64);

#[derive(Clone, Debug, PartialEq, Eq)]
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

/// `Result` in the specification.
#[derive(Clone, Debug, PartialEq, Eq)]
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
		likes: u64,
		replies: Vec<PostId>,
	},
}
