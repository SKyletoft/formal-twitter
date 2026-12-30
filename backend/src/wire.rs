//! The HTTP bodies of `spec/Interface.agda`.

use rocket::http::Status;

use crate::spec::{Command, Outcome, PostId, SessionId};

#[derive(Debug, PartialEq, Eq)]
pub enum ParseError {
	UnknownEndpoint,
	Malformed,
}

/// Parses the body of a `POST /api/<endpoint>`: the inverse of `to-request`,
/// followed by `from-input`.
pub fn parse(endpoint: &str, body: &str) -> Result<Command, ParseError> {
	let command = match endpoint {
		"post-tweet" => two_fields(body)
			.and_then(|(sid, text)| Some(Command::Publish(session(sid)?, text.into(), None))),
		"post-reply" => three_fields(body).and_then(|(sid, text, pid)| {
			Some(Command::Publish(
				session(sid)?,
				text.into(),
				Some(post(pid)?),
			))
		}),
		"delete-tweet" => session_and_post(body).map(|(sid, pid)| Command::Delete(sid, pid)),
		"like-tweet" => session_and_post(body).map(|(sid, pid)| Command::Like(sid, pid)),
		"unlike-tweet" => session_and_post(body).map(|(sid, pid)| Command::Unlike(sid, pid)),
		"follow-user" => two_fields(body)
			.and_then(|(sid, user)| Some(Command::Follow(session(sid)?, user.into()))),
		"unfollow-user" => two_fields(body)
			.and_then(|(sid, user)| Some(Command::Unfollow(session(sid)?, user.into()))),
		"get-tweet" => match two_fields(body) {
			Some(_) => session_and_post(body).map(|(sid, pid)| Command::ReadPost(Some(sid), pid)),
			None => one_field(body)
				.and_then(post)
				.map(|pid| Command::ReadPost(None, pid)),
		},
		"global-timeline" => match two_fields(body) {
			Some((sid, len)) => session(sid)
				.zip(length(len))
				.map(|(sid, len)| Command::ReadGlobalTimeline(Some(sid), len)),
			None => one_field(body)
				.and_then(length)
				.map(|len| Command::ReadGlobalTimeline(None, len)),
		},
		"private-timeline" => two_fields(body).and_then(|(sid, len)| {
			Some(Command::ReadPersonalTimeline(session(sid)?, length(len)?))
		}),
		"login" => two_fields(body)
			.map(|(user, password)| Command::Authenticate(user.into(), password.into())),
		"signup" => {
			two_fields(body).map(|(user, password)| Command::Register(user.into(), password.into()))
		}
		"logout" => one_field(body).and_then(session).map(Command::RevokeToken),
		_ => return Err(ParseError::UnknownEndpoint),
	};
	command.ok_or(ParseError::Malformed)
}

fn one_field(body: &str) -> Option<&str> {
	body.strip_suffix("\r\n")
}

/// The second field may itself contain line breaks.
fn two_fields(body: &str) -> Option<(&str, &str)> {
	one_field(body)?.split_once("\r\n")
}

/// The middle field may itself contain line breaks.
fn three_fields(body: &str) -> Option<(&str, &str, &str)> {
	let (first, rest) = two_fields(body)?;
	let (second, third) = rest.rsplit_once("\r\n")?;
	Some((first, second, third))
}

fn session_and_post(body: &str) -> Option<(SessionId, PostId)> {
	let (sid, pid) = two_fields(body)?;
	Some((session(sid)?, post(pid)?))
}

fn session(field: &str) -> Option<SessionId> {
	parse_nat(field).map(SessionId)
}

fn post(field: &str) -> Option<PostId> {
	length(field).map(PostId)
}

fn length(field: &str) -> Option<u64> {
	parse_nat(field).map(|n| u64::try_from(n).unwrap_or(u64::MAX))
}

/// The specification's naturals are unbounded.  Ones too large for us saturate:
/// they are still valid requests, just for things that do not exist.
fn parse_nat(field: &str) -> Option<u128> {
	if field.is_empty() || !field.bytes().all(|b| b.is_ascii_digit()) {
		return None;
	}
	Some(field.bytes().fold(0, |n: u128, digit| {
		n.saturating_mul(10)
			.saturating_add(u128::from(digit - b'0'))
	}))
}

/// `to-response`, short of the framing that Rocket does.
pub struct Reply {
	pub status: Status,
	pub body: String,
	pub cacheable: bool,
}

pub fn render(outcome: &Outcome) -> Reply {
	let error = |status, name| Reply {
		status,
		body: format!(r#"{{"error": "{name}"}}"#),
		cacheable: true,
	};
	let ok = |body, cacheable| Reply {
		status: Status::Ok,
		body,
		cacheable,
	};
	match outcome {
		Outcome::Success => ok(String::new(), true),
		Outcome::Denied => error(Status::Forbidden, "access_denied"),
		Outcome::Expired => error(Status::Unauthorized, "session_expired"),
		Outcome::LoginFailed => error(Status::Unauthorized, "login_failed"),
		Outcome::SignupFailed => error(Status::BadRequest, "signup_failed"),
		Outcome::CreatedPost(PostId(id)) => ok(format!(r#"{{"tweet_id": "{id}"}}"#), true),
		Outcome::ReturnedTimeline(ids) => {
			ok(format!(r#"{{"timeline": [{}]}}"#, show_posts(ids)), false)
		}
		Outcome::IssuedSession(SessionId(token)) => {
			ok(format!(r#"{{"session_token": "{token}"}}"#), false)
		}
		Outcome::ReturnedPost {
			author,
			text,
			likes,
			replies,
		} => ok(
			format!(
				r#"{{"username": {}, "text": {}, "likes": {likes}, "replies": [{}]}}"#,
				quote(author),
				quote(text),
				show_posts(replies)
			),
			false,
		),
	}
}

fn show_posts(ids: &[PostId]) -> String {
	ids.iter()
		.map(|PostId(id)| id.to_string())
		.collect::<Vec<_>>()
		.join(", ")
}

/// Escapes a string and puts it in quotes.
fn quote(text: &str) -> String {
	serde_json::Value::from(text).to_string()
}

#[cfg(test)]
mod tests {
	use quickcheck_macros::quickcheck;

	use super::*;

	#[quickcheck]
	fn one_field_correct(a: String) -> bool {
		one_field(&format!("{a}\r\n")) == Some(&a)
	}

	#[quickcheck]
	fn two_fields_correct(a: String, b: String) -> bool {
		let a = a.replace('\r', "");
		two_fields(&format!("{a}\r\n{b}\r\n")) == Some((&a, &b))
	}

	#[quickcheck]
	fn three_fields_correct(a: String, b: Vec<String>, c: String) -> bool {
		let a = a.replace('\r', "");
		let b = b.join("\r\n");
		let c = c.replace('\n', "");
		three_fields(&format!("{a}\r\n{b}\r\n{c}\r\n")) == Some((&a, &b, &c))
	}

	#[quickcheck]
	fn parse_nat_correct(n: u128) -> bool {
		parse_nat(&n.to_string()) == Some(n)
	}
}
