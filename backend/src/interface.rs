//! Spec-shaped request → command mapping (`Interface.agda:340-355`).
//!
//! `from_input` mirrors `Interface.from-input : Action → Command`: it maps a
//! structurally valid decoded [`Request`] to the `Twitter.agda` command that
//! transition rules consume. Structural decoding remains owned by
//! `crate::request_validation`; semantic validation and dispatch stay separate.

use crate::request_validation::{MalformedRequest, Request, validate_request_shape};
use crate::session::SessionId;
use crate::tweet_summary::TweetId;

/// Every command constructor from `spec/Twitter.agda:109-123`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Command {
	Publish {
		sid: SessionId,
		text: String,
		parent: Option<TweetId>,
	},
	Delete {
		sid: SessionId,
		pid: TweetId,
	},
	ReadPost {
		sid: Option<SessionId>,
		pid: TweetId,
	},
	ReadPersonalTimeline {
		sid: SessionId,
		n: usize,
	},
	ReadGlobalTimeline {
		sid: Option<SessionId>,
		n: usize,
	},
	Authenticate {
		username: String,
		password: String,
	},
	RevokeToken {
		sid: SessionId,
	},
	Register {
		username: String,
		password: String,
	},
	Follow {
		sid: SessionId,
		followee: String,
	},
	Unfollow {
		sid: SessionId,
		followee: String,
	},
	Like {
		sid: SessionId,
		pid: TweetId,
	},
	Unlike {
		sid: SessionId,
		pid: TweetId,
	},
	TimePasses,
}

/// Maps a structurally valid decoded request to its spec command.
///
/// Mirrors every equation of `Interface.from-input` (`Interface.agda:340-355`).
/// Contradictory typed shapes are rejected with the same structural error as
/// [`crate::request_validation::validate_request_shape`].
pub fn from_input(request: &Request) -> Result<Command, MalformedRequest> {
	validate_request_shape(request)?;
	Ok(match request {
		Request::Post(request) => Command::Publish {
			sid: request.token,
			text: request.text.clone(),
			parent: None,
		},
		Request::Reply(request) => Command::Publish {
			sid: request.token,
			text: request.text.clone(),
			parent: Some(request.parent),
		},
		Request::Delete(request) => Command::Delete {
			sid: request.token,
			pid: request.tweet_id,
		},
		Request::Like(request) => Command::Like {
			sid: request.token,
			pid: request.tweet_id,
		},
		Request::Unlike(request) => Command::Unlike {
			sid: request.token,
			pid: request.tweet_id,
		},
		Request::Follow(request) => Command::Follow {
			sid: request.token,
			followee: request.followee.clone(),
		},
		Request::Unfollow(request) => Command::Unfollow {
			sid: request.token,
			followee: request.followee.clone(),
		},
		Request::GetTweet(request) => Command::ReadPost {
			sid: request.token,
			pid: request.tweet_id,
		},
		Request::GlobalTimeline(request) => Command::ReadGlobalTimeline {
			sid: request.token,
			n: request.limit,
		},
		Request::PrivateTimeline(request) => Command::ReadPersonalTimeline {
			sid: request
				.token
				.ok_or(MalformedRequest::ContradictorySession)?,
			n: request.limit,
		},
		Request::Login(request) => Command::Authenticate {
			username: request.username.clone(),
			password: request.password.clone(),
		},
		Request::Signup(request) => Command::Register {
			username: request.username.clone(),
			password: request.password.clone(),
		},
		Request::Logout(request) => Command::RevokeToken { sid: request.token },
	})
}

/// Every `Result` constructor from `spec/Twitter.agda:125-139`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SpecResult {
	Success,
	Denied,
	Expired,
	LoginFailed,
	SignupFailed,
	ReturnedTimeline(Vec<TweetId>),
	IssuedSession(SessionId),
	CreatedPost(TweetId),
	ReturnedPost {
		author: String,
		text: String,
		likes: u64,
		replies: Vec<TweetId>,
	},
}

/// Every `Response` constructor from `spec/Interface.agda:203-217`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SpecResponse {
	Ok,
	PermissionError,
	OutdatedLoginToken,
	TweetId(TweetId),
	Timeline(Vec<TweetId>),
	SessionToken(SessionId),
	LoginError,
	SignupError,
	Tweet {
		username: String,
		text: String,
		likes: u64,
		replies: Vec<TweetId>,
	},
}

/// Maps a spec result to its spec response.
///
/// Mirrors every equation of `Interface.to-output` (`Interface.agda:329-338`).
pub fn to_output(result: &SpecResult) -> SpecResponse {
	match result {
		SpecResult::Success => SpecResponse::Ok,
		SpecResult::Denied => SpecResponse::PermissionError,
		SpecResult::Expired => SpecResponse::OutdatedLoginToken,
		SpecResult::LoginFailed => SpecResponse::LoginError,
		SpecResult::SignupFailed => SpecResponse::SignupError,
		SpecResult::ReturnedTimeline(ids) => SpecResponse::Timeline(ids.clone()),
		SpecResult::IssuedSession(sid) => SpecResponse::SessionToken(*sid),
		SpecResult::CreatedPost(pid) => SpecResponse::TweetId(*pid),
		SpecResult::ReturnedPost {
			author,
			text,
			likes,
			replies,
		} => SpecResponse::Tweet {
			username: author.clone(),
			text: text.clone(),
			likes: *likes,
			replies: replies.clone(),
		},
	}
}

#[cfg(test)]
mod tests {
	use quickcheck::{Arbitrary, Gen, empty_shrinker};
	use quickcheck_macros::quickcheck;

	use super::{Command, SpecResponse, SpecResult, from_input, to_output};
	use crate::interaction_validation::{FollowUser, LikeTweet, UnfollowUser, UnlikeTweet};
	use crate::post_validation::{DeleteTweet, PostReply, PostTweet};
	use crate::read_validation::{ReadTweet, TimelineRequest};
	use crate::request_validation::{
		API_METHOD, DELETE_TWEET_ROUTE, FOLLOW_USER_ROUTE, GET_TWEET_ROUTE, GLOBAL_TIMELINE_ROUTE,
		LIKE_TWEET_ROUTE, LOGIN_ROUTE, LOGOUT_ROUTE, LoginRequest, LogoutRequest,
		MAX_TIMELINE_LIMIT, POST_REPLY_ROUTE, POST_TWEET_ROUTE, PRIVATE_TIMELINE_ROUTE, Request,
		SIGNUP_ROUTE, SignupRequest, UNFOLLOW_USER_ROUTE, UNLIKE_TWEET_ROUTE, decode_request,
	};
	use crate::session::SessionId;
	use crate::tweet_summary::TweetId;

	fn single_line_string(g: &mut Gen) -> String {
		String::arbitrary(g)
			.chars()
			.filter(|character| *character != '\n')
			.collect()
	}

	fn arbitrary_valid_limit(g: &mut Gen) -> usize {
		usize::arbitrary(g) % (MAX_TIMELINE_LIMIT + 1)
	}

	fn expected_command(request: &Request) -> Command {
		match request {
			Request::Post(request) => Command::Publish {
				sid: request.token,
				text: request.text.clone(),
				parent: None,
			},
			Request::Reply(request) => Command::Publish {
				sid: request.token,
				text: request.text.clone(),
				parent: Some(request.parent),
			},
			Request::Delete(request) => Command::Delete {
				sid: request.token,
				pid: request.tweet_id,
			},
			Request::Like(request) => Command::Like {
				sid: request.token,
				pid: request.tweet_id,
			},
			Request::Unlike(request) => Command::Unlike {
				sid: request.token,
				pid: request.tweet_id,
			},
			Request::Follow(request) => Command::Follow {
				sid: request.token,
				followee: request.followee.clone(),
			},
			Request::Unfollow(request) => Command::Unfollow {
				sid: request.token,
				followee: request.followee.clone(),
			},
			Request::GetTweet(request) => Command::ReadPost {
				sid: request.token,
				pid: request.tweet_id,
			},
			Request::GlobalTimeline(request) => Command::ReadGlobalTimeline {
				sid: request.token,
				n: request.limit,
			},
			Request::PrivateTimeline(request) => Command::ReadPersonalTimeline {
				sid: request
					.token
					.expect("generated private timeline request has a token"),
				n: request.limit,
			},
			Request::Login(request) => Command::Authenticate {
				username: request.username.clone(),
				password: request.password.clone(),
			},
			Request::Signup(request) => Command::Register {
				username: request.username.clone(),
				password: request.password.clone(),
			},
			Request::Logout(request) => Command::RevokeToken { sid: request.token },
		}
	}

	#[derive(Debug, Clone)]
	struct GeneratedRequest(Request);

	impl Arbitrary for GeneratedRequest {
		fn arbitrary(g: &mut Gen) -> Self {
			Self(
				match *g
					.choose(&[0u8, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12])
					.expect("request table is non-empty")
				{
					0 => Request::Post(PostTweet {
						token: SessionId::new(u64::arbitrary(g)),
						text: single_line_string(g),
					}),
					1 => Request::Reply(PostReply {
						token: SessionId::new(u64::arbitrary(g)),
						text: single_line_string(g),
						parent: TweetId::new(u64::arbitrary(g)),
					}),
					2 => Request::Delete(DeleteTweet {
						token: SessionId::new(u64::arbitrary(g)),
						tweet_id: TweetId::new(u64::arbitrary(g)),
					}),
					3 => Request::Like(LikeTweet {
						token: SessionId::new(u64::arbitrary(g)),
						tweet_id: TweetId::new(u64::arbitrary(g)),
					}),
					4 => Request::Unlike(UnlikeTweet {
						token: SessionId::new(u64::arbitrary(g)),
						tweet_id: TweetId::new(u64::arbitrary(g)),
					}),
					5 => Request::Follow(FollowUser {
						token: SessionId::new(u64::arbitrary(g)),
						followee: single_line_string(g),
					}),
					6 => Request::Unfollow(UnfollowUser {
						token: SessionId::new(u64::arbitrary(g)),
						followee: single_line_string(g),
					}),
					7 => Request::GetTweet(ReadTweet {
						token: if bool::arbitrary(g) {
							Some(SessionId::new(u64::arbitrary(g)))
						} else {
							None
						},
						tweet_id: TweetId::new(u64::arbitrary(g)),
					}),
					8 => Request::GlobalTimeline(if bool::arbitrary(g) {
						TimelineRequest::authenticated_global(
							SessionId::new(u64::arbitrary(g)),
							arbitrary_valid_limit(g),
						)
					} else {
						TimelineRequest::public(arbitrary_valid_limit(g))
					}),
					9 => Request::PrivateTimeline(TimelineRequest::personal(
						SessionId::new(u64::arbitrary(g)),
						arbitrary_valid_limit(g),
					)),
					10 => Request::Login(LoginRequest {
						username: single_line_string(g),
						password: single_line_string(g),
					}),
					11 => Request::Signup(SignupRequest {
						username: single_line_string(g),
						password: single_line_string(g),
					}),
					_ => Request::Logout(LogoutRequest {
						token: SessionId::new(u64::arbitrary(g)),
					}),
				},
			)
		}

		fn shrink(&self) -> Box<dyn Iterator<Item = Self>> {
			empty_shrinker()
		}
	}

	// Mirrors ImplProofs.from-input-matches-spec and the spec wire-body field
	// order from Interface.to-request.
	#[test]
	fn decoded_spec_requests_map_to_spec_commands() {
		let cases: Vec<(&str, &str, Command)> = vec![
			(
				POST_TWEET_ROUTE,
				"7\nhi\n",
				Command::Publish {
					sid: SessionId::new(7),
					text: "hi".to_owned(),
					parent: None,
				},
			),
			(
				POST_REPLY_ROUTE,
				"7\nre\n3\n",
				Command::Publish {
					sid: SessionId::new(7),
					text: "re".to_owned(),
					parent: Some(TweetId::new(3)),
				},
			),
			(
				DELETE_TWEET_ROUTE,
				"7\n3\n",
				Command::Delete {
					sid: SessionId::new(7),
					pid: TweetId::new(3),
				},
			),
			(
				LIKE_TWEET_ROUTE,
				"7\n3\n",
				Command::Like {
					sid: SessionId::new(7),
					pid: TweetId::new(3),
				},
			),
			(
				UNLIKE_TWEET_ROUTE,
				"7\n3\n",
				Command::Unlike {
					sid: SessionId::new(7),
					pid: TweetId::new(3),
				},
			),
			(
				FOLLOW_USER_ROUTE,
				"7\nbob\n",
				Command::Follow {
					sid: SessionId::new(7),
					followee: "bob".to_owned(),
				},
			),
			(
				UNFOLLOW_USER_ROUTE,
				"7\nbob\n",
				Command::Unfollow {
					sid: SessionId::new(7),
					followee: "bob".to_owned(),
				},
			),
			(
				GET_TWEET_ROUTE,
				"3\n",
				Command::ReadPost {
					sid: None,
					pid: TweetId::new(3),
				},
			),
			(
				GET_TWEET_ROUTE,
				"7\n3\n",
				Command::ReadPost {
					sid: Some(SessionId::new(7)),
					pid: TweetId::new(3),
				},
			),
			(
				GLOBAL_TIMELINE_ROUTE,
				"10\n",
				Command::ReadGlobalTimeline { sid: None, n: 10 },
			),
			(
				GLOBAL_TIMELINE_ROUTE,
				"7\n10\n",
				Command::ReadGlobalTimeline {
					sid: Some(SessionId::new(7)),
					n: 10,
				},
			),
			(
				PRIVATE_TIMELINE_ROUTE,
				"7\n10\n",
				Command::ReadPersonalTimeline {
					sid: SessionId::new(7),
					n: 10,
				},
			),
			(
				LOGIN_ROUTE,
				"alice\npw\n",
				Command::Authenticate {
					username: "alice".to_owned(),
					password: "pw".to_owned(),
				},
			),
			(
				SIGNUP_ROUTE,
				"alice\npw\n",
				Command::Register {
					username: "alice".to_owned(),
					password: "pw".to_owned(),
				},
			),
			(
				LOGOUT_ROUTE,
				"7\n",
				Command::RevokeToken {
					sid: SessionId::new(7),
				},
			),
		];
		assert_eq!(cases.len(), 15);
		for (path, body, expected) in cases {
			let request =
				decode_request(API_METHOD, path, body.as_bytes()).expect("valid spec request");
			assert_eq!(from_input(&request), Ok(expected), "{path}");
		}
	}

	// Mirrors ImplProofs.from-input-matches-spec.
	#[quickcheck]
	fn prop_from_input_matches_spec(generated: GeneratedRequest) -> bool {
		let request = generated.0;
		from_input(&request) == Ok(expected_command(&request))
	}

	fn expected_response(result: &SpecResult) -> SpecResponse {
		match result {
			SpecResult::Success => SpecResponse::Ok,
			SpecResult::Denied => SpecResponse::PermissionError,
			SpecResult::Expired => SpecResponse::OutdatedLoginToken,
			SpecResult::LoginFailed => SpecResponse::LoginError,
			SpecResult::SignupFailed => SpecResponse::SignupError,
			SpecResult::ReturnedTimeline(ids) => SpecResponse::Timeline(ids.clone()),
			SpecResult::IssuedSession(sid) => SpecResponse::SessionToken(*sid),
			SpecResult::CreatedPost(pid) => SpecResponse::TweetId(*pid),
			SpecResult::ReturnedPost {
				author,
				text,
				likes,
				replies,
			} => SpecResponse::Tweet {
				username: author.clone(),
				text: text.clone(),
				likes: *likes,
				replies: replies.clone(),
			},
		}
	}

	#[derive(Debug, Clone)]
	struct GeneratedResult(SpecResult);

	impl Arbitrary for GeneratedResult {
		fn arbitrary(g: &mut Gen) -> Self {
			Self(
				match *g
					.choose(&[0u8, 1, 2, 3, 4, 5, 6, 7, 8])
					.expect("result table is non-empty")
				{
					0 => SpecResult::Success,
					1 => SpecResult::Denied,
					2 => SpecResult::Expired,
					3 => SpecResult::LoginFailed,
					4 => SpecResult::SignupFailed,
					5 => SpecResult::ReturnedTimeline(vec![
						TweetId::new(u64::arbitrary(g)),
						TweetId::new(u64::arbitrary(g)),
					]),
					6 => SpecResult::IssuedSession(SessionId::new(u64::arbitrary(g))),
					7 => SpecResult::CreatedPost(TweetId::new(u64::arbitrary(g))),
					_ => SpecResult::ReturnedPost {
						author: single_line_string(g),
						text: single_line_string(g),
						likes: u64::arbitrary(g),
						replies: vec![TweetId::new(u64::arbitrary(g))],
					},
				},
			)
		}

		fn shrink(&self) -> Box<dyn Iterator<Item = Self>> {
			empty_shrinker()
		}
	}

	// Mirrors ImplProofs.to-output-matches-spec: every spec Result constructor
	// maps to the exact matching spec Response constructor.
	#[test]
	fn to_output_matches_spec() {
		let cases = vec![
			(SpecResult::Success, SpecResponse::Ok),
			(SpecResult::Denied, SpecResponse::PermissionError),
			(SpecResult::Expired, SpecResponse::OutdatedLoginToken),
			(SpecResult::LoginFailed, SpecResponse::LoginError),
			(SpecResult::SignupFailed, SpecResponse::SignupError),
			(
				SpecResult::ReturnedTimeline(vec![TweetId::new(1), TweetId::new(2)]),
				SpecResponse::Timeline(vec![TweetId::new(1), TweetId::new(2)]),
			),
			(
				SpecResult::IssuedSession(SessionId::new(7)),
				SpecResponse::SessionToken(SessionId::new(7)),
			),
			(
				SpecResult::CreatedPost(TweetId::new(3)),
				SpecResponse::TweetId(TweetId::new(3)),
			),
			(
				SpecResult::ReturnedPost {
					author: "alice".to_owned(),
					text: "hi".to_owned(),
					likes: 4,
					replies: vec![TweetId::new(3)],
				},
				SpecResponse::Tweet {
					username: "alice".to_owned(),
					text: "hi".to_owned(),
					likes: 4,
					replies: vec![TweetId::new(3)],
				},
			),
		];
		for (result, expected) in cases {
			assert_eq!(to_output(&result), expected);
		}
	}

	// Mirrors ImplProofs.to-output-matches-spec.
	#[quickcheck]
	fn prop_to_output_matches_spec(generated: GeneratedResult) -> bool {
		let result = generated.0;
		to_output(&result) == expected_response(&result)
	}
}
