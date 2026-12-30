//! Wire format from `spec/Interface.agda`: request parsing and response
//! rendering (`to-request`, `from-input`, `to-output`, `to-response`).

use crate::model::{Command, CommandResult};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RenderedResponse {
	pub status_code: u16,
	pub content_type: Option<&'static str>,
	pub cache_no_store: bool,
	pub body: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ApiResponse {
	Ok,
	PermissionError,
	OutdatedLoginToken,
	TweetId(u64),
	Timeline(Vec<u64>),
	SessionToken(u64),
	LoginError,
	SignupError,
	Tweet {
		username: String,
		text: String,
		likes: u64,
		replies: Vec<u64>,
	},
	BadRequest,
	InternalError,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ParseError;

/// Mirrors `to-output` in `Interface.agda`.
pub fn to_output(result: &CommandResult) -> ApiResponse {
	match result {
		CommandResult::Success => ApiResponse::Ok,
		CommandResult::Denied => ApiResponse::PermissionError,
		CommandResult::Expired => ApiResponse::OutdatedLoginToken,
		CommandResult::LoginFailed => ApiResponse::LoginError,
		CommandResult::SignupFailed => ApiResponse::SignupError,
		CommandResult::ReturnedTimeline(ids) => ApiResponse::Timeline(ids.clone()),
		CommandResult::IssuedSession(sid) => ApiResponse::SessionToken(*sid),
		CommandResult::CreatedPost(pid) => ApiResponse::TweetId(*pid),
		CommandResult::ReturnedPost {
			author,
			text,
			likes,
			replies,
		} => ApiResponse::Tweet {
			username: author.clone(),
			text: text.clone(),
			likes: *likes,
			replies: replies.clone(),
		},
	}
}

/// Escape a string for a JSON string literal.
pub fn escape_json(input: &str) -> String {
	let mut out = String::with_capacity(input.len());
	for ch in input.chars() {
		match ch {
			'"' => out.push_str("\\\""),
			'\\' => out.push_str("\\\\"),
			'\u{08}' => out.push_str("\\b"),
			'\u{0C}' => out.push_str("\\f"),
			'\n' => out.push_str("\\n"),
			'\r' => out.push_str("\\r"),
			'\t' => out.push_str("\\t"),
			c if (c as u32) < 0x20 => {
				out.push_str(&format!("\\u{:04x}", c as u32));
			}
			c => out.push(c),
		}
	}
	out
}

/// Mirrors `show-tweets` in `Interface.agda`.
pub fn show_tweets(ids: &[u64]) -> String {
	ids.iter()
		.map(u64::to_string)
		.collect::<Vec<_>>()
		.join(", ")
}

/// Mirrors `to-response` in `Interface.agda`.
pub fn render_response(response: &ApiResponse) -> RenderedResponse {
	match response {
		ApiResponse::Ok => RenderedResponse {
			status_code: 200,
			content_type: None,
			cache_no_store: false,
			body: String::new(),
		},
		ApiResponse::PermissionError => json_error(403, "access_denied"),
		ApiResponse::OutdatedLoginToken => json_error(401, "session_expired"),
		ApiResponse::LoginError => json_error(401, "login_failed"),
		ApiResponse::SignupError => json_error(400, "signup_failed"),
		ApiResponse::BadRequest => json_error(400, "bad_request"),
		ApiResponse::InternalError => json_error(500, "internal"),
		ApiResponse::TweetId(id) => RenderedResponse {
			status_code: 200,
			content_type: Some("application/json"),
			cache_no_store: false,
			body: format!("{{\"tweet_id\": \"{id}\"}}"),
		},
		ApiResponse::Timeline(ids) => RenderedResponse {
			status_code: 200,
			content_type: Some("application/json"),
			cache_no_store: true,
			body: format!("{{\"timeline\": [{}]}}", show_tweets(ids)),
		},
		ApiResponse::SessionToken(sid) => RenderedResponse {
			status_code: 200,
			content_type: Some("application/json"),
			cache_no_store: true,
			body: format!("{{\"session_token\": \"{sid}\"}}"),
		},
		ApiResponse::Tweet {
			username,
			text,
			likes,
			replies,
		} => RenderedResponse {
			status_code: 200,
			content_type: Some("application/json"),
			cache_no_store: true,
			body: format!(
				"{{\"username\": \"{}\", \"text\": \"{}\", \"likes\": {}, \"replies\": [{}]}}",
				escape_json(username),
				escape_json(text),
				likes,
				show_tweets(replies)
			),
		},
	}
}

fn json_error(status_code: u16, error: &str) -> RenderedResponse {
	RenderedResponse {
		status_code,
		content_type: Some("application/json"),
		cache_no_store: false,
		body: format!("{{\"error\": \"{error}\"}}"),
	}
}

/// The spec's `unlines-crlf`: lines joined with CRLF, with one trailing CRLF.
pub fn body_inner(body: &str) -> &str {
	// Requests from `to-request` always end in CRLF.  Untrimmed bodies are
	// tolerated so that hand-built requests work too.
	body.strip_suffix("\r\n").unwrap_or(body)
}

pub fn parse_nat(text: &str) -> Result<u64, ParseError> {
	if text.is_empty() || !text.bytes().all(|b| b.is_ascii_digit()) {
		return Err(ParseError);
	}
	text.parse::<u64>().map_err(|_| ParseError)
}

fn require_no_crlf(text: &str) -> Result<(), ParseError> {
	if text.contains('\r') || text.contains('\n') {
		Err(ParseError)
	} else {
		Ok(())
	}
}

fn split_once_crlf(text: &str) -> Result<(&str, &str), ParseError> {
	text.split_once("\r\n").ok_or(ParseError)
}

/// Mirrors `from-input` in `Interface.agda`: turn an endpoint and its body
/// into a typed [`Command`].
pub fn parse_request(endpoint: &str, body: &str) -> Result<Command, ParseError> {
	let inner = body_inner(body);
	match endpoint {
		"login" => {
			let (username, password) = split_once_crlf(inner)?;
			Ok(Command::Authenticate {
				username: username.to_owned(),
				password: password.to_owned(),
			})
		}
		"signup" => {
			let (username, password) = split_once_crlf(inner)?;
			Ok(Command::Register {
				username: username.to_owned(),
				password: password.to_owned(),
			})
		}
		"logout" => {
			require_no_crlf(inner)?;
			Ok(Command::RevokeToken {
				sid: parse_nat(inner)?,
			})
		}
		"post-tweet" => {
			let (sid, text) = split_once_crlf(inner)?;
			Ok(Command::Publish {
				sid: parse_nat(sid)?,
				text: text.to_owned(),
				parent: None,
			})
		}
		"post-reply" => {
			let (rest, pid) = inner.rsplit_once("\r\n").ok_or(ParseError)?;
			let (sid, text) = rest.split_once("\r\n").ok_or(ParseError)?;
			Ok(Command::Publish {
				sid: parse_nat(sid)?,
				text: text.to_owned(),
				parent: Some(parse_nat(pid)?),
			})
		}
		"delete-tweet" => {
			let (sid, pid) = split_once_crlf(inner)?;
			Ok(Command::Delete {
				sid: parse_nat(sid)?,
				pid: parse_nat(pid)?,
			})
		}
		"like-tweet" => {
			let (sid, pid) = split_once_crlf(inner)?;
			Ok(Command::Like {
				sid: parse_nat(sid)?,
				pid: parse_nat(pid)?,
			})
		}
		"unlike-tweet" => {
			let (sid, pid) = split_once_crlf(inner)?;
			Ok(Command::Unlike {
				sid: parse_nat(sid)?,
				pid: parse_nat(pid)?,
			})
		}
		"follow-user" => {
			let (sid, username) = split_once_crlf(inner)?;
			Ok(Command::Follow {
				sid: parse_nat(sid)?,
				followee: username.to_owned(),
			})
		}
		"unfollow-user" => {
			let (sid, username) = split_once_crlf(inner)?;
			Ok(Command::Unfollow {
				sid: parse_nat(sid)?,
				followee: username.to_owned(),
			})
		}
		"private-timeline" => {
			let (sid, len) = split_once_crlf(inner)?;
			Ok(Command::ReadPersonalTimeline {
				sid: parse_nat(sid)?,
				len: parse_nat(len)?,
			})
		}
		"global-timeline" => {
			let fields: Vec<&str> = inner.split("\r\n").collect();
			match fields.as_slice() {
				[len] => Ok(Command::ReadGlobalTimeline {
					sid: None,
					len: parse_nat(len)?,
				}),
				[sid, len] => Ok(Command::ReadGlobalTimeline {
					sid: Some(parse_nat(sid)?),
					len: parse_nat(len)?,
				}),
				_ => Err(ParseError),
			}
		}
		"get-tweet" => {
			let fields: Vec<&str> = inner.split("\r\n").collect();
			match fields.as_slice() {
				[pid] => Ok(Command::ReadPost {
					sid: None,
					pid: parse_nat(pid)?,
				}),
				[sid, pid] => Ok(Command::ReadPost {
					sid: Some(parse_nat(sid)?),
					pid: parse_nat(pid)?,
				}),
				_ => Err(ParseError),
			}
		}
		_ => Err(ParseError),
	}
}
