//! The public API after parsing: the types, the wire format and the body
//! parsing of `spec/Interface.agda`.
//!
//! The spec fixes the *out* direction, `to-request` (`Interface.agda:52`):
//! `POST /api/<name> HTTP/1.1`, the four fixed headers, a blank line, then
//! the body lines joined by `unlines-crlf` — a CRLF after every line — with
//! the leading fields in canonical decimal (`show`) of the tokens, ids and
//! lengths. This module implements the parsing direction of that format:
//! [`parse_action`] turns a request back into an [`Action`], and
//! [`From<Action>`] maps it to the [`Command`] `from-input`
//! (`Interface.agda:346`) produces.
//!
//! The postulates pin down the semantics the parser relies on:
//! `unlines-crlf` appends a CRLF after every line (Haskell `unlines`, so a
//! wire body ends in a CRLF and splits into the body lines plus one trailing
//! empty line, which the parser drops), `show` is the canonical decimal
//! rendering, and `octet-strlen` is the UTF-8 byte length — hence
//! `Content-Length` is checked against bytes, not characters.
//!
//! Round-trip contract: splitting a body on CRLF and rejoining the pieces
//! with CRLF is the identity, so `parse_action(to_request(a)) == Ok(a)` for
//! every action, including free text that itself contains CRLF (the text is
//! the remainder, recovered by rejoining). `tests/request_parsing.rs` checks
//! this over generated actions and names the matching lemma of
//! `backend/ImplProofs.agda` section 9 for every property.
//!
//! The spec's `LoginToken` and `TweetId` carry a `Nat`; the backend narrows
//! them to `i32`, matching the ids of [`Command`] in `crate::step`. A
//! decimal at or above `2^31` is therefore rejected as [`ParseError::BadNumber`].

use crate::step::Command;

/// A session token (spec `LoginToken`: a `Nat`, narrowed to `i32`).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LoginToken(pub i32);

/// A post id (spec `TweetId`: a `Nat`, narrowed to `i32`).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TweetId(pub i32);

/// The public API after parsing (spec `Action`, `Interface.agda:34`): one
/// constructor per route, with the spec's field shapes.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Action {
	/// `post-tweet (token tk) txt`.
	PostTweet(LoginToken, String),
	/// `post-reply (token tk) txt (tweet-id twt)`.
	PostReply(LoginToken, String, TweetId),
	/// `delete-tweet (token tk) (tweet-id twt)`.
	DeleteTweet(LoginToken, TweetId),
	/// `like (token tk) (tweet-id twt)`.
	Like(LoginToken, TweetId),
	/// `unlike (token tk) (tweet-id twt)`.
	Unlike(LoginToken, TweetId),
	/// `follow (token tk) username`.
	Follow(LoginToken, String),
	/// `unfollow (token tk) username`.
	Unfollow(LoginToken, String),
	/// `get-tweet (just (token tk)) (tweet-id twt)` / `get-tweet nothing twt`.
	GetTweet(Option<LoginToken>, TweetId),
	/// `global-timeline (just (token tk)) len` / `global-timeline nothing len`.
	GlobalTimeline(Option<LoginToken>, usize),
	/// `private-timeline (token tk) len`.
	PrivateTimeline(LoginToken, usize),
	/// `login username passwd`.
	Login(String, String),
	/// `logout (token tk)`.
	Logout(LoginToken),
	/// `signup username passwd`.
	Signup(String, String),
}

/// Why a request could not be parsed. The spec emits no malformed request
/// (`to-request` is total), so these guard requests no spec client produces.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ParseError {
	/// The request line is not `POST /api/<name> HTTP/1.1` for a known
	/// `<name>`.
	BadRoute,
	/// No `Content-Length` header.
	MissingContentLength,
	/// The body is longer than `Content-Length`.
	BadContentLength,
	/// No blank line, or the body is shorter than `Content-Length`.
	TruncatedBody,
	/// The body does not have the line count the endpoint expects.
	WrongFieldCount,
	/// A numeric field is not a canonical decimal within `i32`.
	BadNumber,
}

/// The spec's `from-input` (`Interface.agda:346`): the command an action
/// dispatches to, one equation per `Action` constructor (proofs: `fi-*` in
/// `ImplProofs.agda` section 9.4).
impl From<Action> for Command {
	fn from(a: Action) -> Self {
		match a {
			Action::PostTweet(LoginToken(tk), txt) => Command::Publish {
				sid: tk,
				text: txt,
				parent: None,
			},
			Action::PostReply(LoginToken(tk), txt, TweetId(twt)) => Command::Publish {
				sid: tk,
				text: txt,
				parent: Some(twt),
			},
			Action::DeleteTweet(LoginToken(tk), TweetId(twt)) => {
				Command::Delete { sid: tk, pid: twt }
			}
			Action::Like(LoginToken(tk), TweetId(twt)) => Command::Like { sid: tk, pid: twt },
			Action::Unlike(LoginToken(tk), TweetId(twt)) => Command::Unlike { sid: tk, pid: twt },
			Action::Follow(LoginToken(tk), followee) => Command::Follow { sid: tk, followee },
			Action::Unfollow(LoginToken(tk), followee) => Command::Unfollow { sid: tk, followee },
			Action::GetTweet(tk, TweetId(twt)) => Command::ReadPost {
				sid: tk.map(|LoginToken(id)| id),
				pid: twt,
			},
			Action::GlobalTimeline(tk, len) => Command::ReadGlobalTimeline {
				sid: tk.map(|LoginToken(id)| id),
				n: len,
			},
			Action::PrivateTimeline(LoginToken(tk), len) => {
				Command::ReadPersonalTimeline { sid: tk, n: len }
			}
			Action::Login(username, password) => Command::Authenticate { username, password },
			Action::Logout(LoginToken(tk)) => Command::RevokeToken { sid: tk },
			Action::Signup(username, password) => Command::Register { username, password },
		}
	}
}

/// The `Host` header value (the spec postulates a `host`).
pub const HOST: &str = "api.example.com";

/// The numeric decode: non-empty, ASCII digits only (no sign, no
/// whitespace), and within `i32` — the backend's narrowing of the spec's
/// `Nat`. Canonical decimal is exactly what `show` produces, so this is the
/// inverse of the spec's rendering (proofs: `decodeNat-render`,
/// `decode-rejects-non-digit`, `decode≤-overflow`).
pub fn parse_nat(s: &str) -> Result<i32, ParseError> {
	if s.is_empty() || !s.bytes().all(|b| b.is_ascii_digit()) {
		return Err(ParseError::BadNumber);
	}
	s.parse::<i32>().map_err(|_| ParseError::BadNumber)
}

/// The route table: the `<name>` of `POST /api/<name> HTTP/1.1`, one per
/// `Action` constructor.
fn parse_route(line: &str) -> Result<&str, ParseError> {
	let mut parts = line.split(' ');
	if parts.next() != Some("POST") {
		return Err(ParseError::BadRoute);
	}
	let path = parts.next().ok_or(ParseError::BadRoute)?;
	let version = parts.next().ok_or(ParseError::BadRoute)?;
	if parts.next().is_some() || version != "HTTP/1.1" {
		return Err(ParseError::BadRoute);
	}
	let name = path.strip_prefix("/api/").ok_or(ParseError::BadRoute)?;
	match name {
		"post-tweet" | "post-reply" | "delete-tweet" | "like-tweet" | "unlike-tweet"
		| "follow-user" | "unfollow-user" | "get-tweet" | "global-timeline"
		| "private-timeline" | "logout" | "login" | "signup" => Ok(name),
		_ => Err(ParseError::BadRoute),
	}
}

/// The `Content-Length` header value: the octet length of the body
/// (`octet-strlen`), as a decimal. Header names are matched
/// case-insensitively, as HTTP requires.
fn content_length<'a>(headers: impl Iterator<Item = &'a str>) -> Result<usize, ParseError> {
	let mut found: Option<usize> = None;
	for header in headers {
		if let Some((_, value)) = header
			.split_once(':')
			.filter(|(name, _)| name.eq_ignore_ascii_case("content-length"))
		{
			// Digits only, so the value is non-negative; a length beyond
			// `usize` cannot name a body of this process.
			let n = parse_nat(value.trim()).map_err(|_| ParseError::BadContentLength)?;
			found = Some(usize::try_from(n).map_err(|_| ParseError::BadContentLength)?);
		}
	}
	found.ok_or(ParseError::MissingContentLength)
}

/// Parse a request into an [`Action`].
///
/// 1. Split headers and body at the first blank line (`\r\n\r\n`); no blank
///    line means the request is truncated.
/// 2. Require `POST /api/<name> HTTP/1.1` for a known `<name>`.
/// 3. Read `Content-Length`.
/// 4. Require the body to be exactly that many **bytes** long
///    (`octet-strlen` counts UTF-8 octets, not characters).
/// 5. Split the body on `\r\n` and drop the trailing empty line the format's
///    final CRLF produces (proof: `wireLines-suffix`).
/// 6. Decode the fields per endpoint: the fixed numeric lines first — or
///    last, for `post-reply`, whose text may itself contain CRLF — with the
///    free text the remainder rejoined with CRLF.
pub fn parse_action(request: &str) -> Result<Action, ParseError> {
	let (headers, rest) = request
		.find("\r\n\r\n")
		.map(|i| request.split_at(i))
		.ok_or(ParseError::TruncatedBody)?;
	let body = &rest[4..];

	let mut header_lines = headers.split("\r\n");
	let route = parse_route(header_lines.next().ok_or(ParseError::BadRoute)?)?;
	let content_length = content_length(header_lines)?;

	// The advertised length is an octet count: shorter is truncated, longer
	// is malformed (anything past the body would belong to the next request).
	match body.len().cmp(&content_length) {
		std::cmp::Ordering::Less => return Err(ParseError::TruncatedBody),
		std::cmp::Ordering::Greater => return Err(ParseError::BadContentLength),
		std::cmp::Ordering::Equal => {}
	}

	let mut lines: Vec<&str> = body.split("\r\n").collect();
	if lines.last() == Some(&"") {
		lines.pop();
	}

	match route {
		// Token line, then the text as the remainder (it may contain CRLF).
		"post-tweet" => {
			let mut it = lines.into_iter();
			let tk = parse_nat(it.next().ok_or(ParseError::WrongFieldCount)?)?;
			Ok(Action::PostTweet(
				LoginToken(tk),
				it.collect::<Vec<_>>().join("\r\n"),
			))
		}
		// Token, text, tweet id: the id is the last line, the text is what
		// lies between (the only unambiguous reading for CRLF-bearing text).
		"post-reply" => {
			if lines.len() < 2 {
				return Err(ParseError::WrongFieldCount);
			}
			let tk = parse_nat(lines[0])?;
			let twt = parse_nat(lines[lines.len() - 1])?;
			Ok(Action::PostReply(
				LoginToken(tk),
				lines[1..lines.len() - 1].join("\r\n"),
				TweetId(twt),
			))
		}
		// Token plus one numeric field: the id for the three post commands,
		// the length for the private timeline.
		"delete-tweet" | "like-tweet" | "unlike-tweet" | "private-timeline" => {
			if lines.len() != 2 {
				return Err(ParseError::WrongFieldCount);
			}
			let tk = parse_nat(lines[0])?;
			let n = parse_nat(lines[1])?;
			Ok(match route {
				"delete-tweet" => Action::DeleteTweet(LoginToken(tk), TweetId(n)),
				"like-tweet" => Action::Like(LoginToken(tk), TweetId(n)),
				"unlike-tweet" => Action::Unlike(LoginToken(tk), TweetId(n)),
				_ => Action::PrivateTimeline(LoginToken(tk), n as usize),
			})
		}
		// One line is anonymous, two lines carry the token (the spec's two
		// `get-tweet`/`global-timeline` equations are distinguished by the
		// line count alone).
		"get-tweet" | "global-timeline" => match lines.len() {
			1 => {
				let n = parse_nat(lines[0])?;
				Ok(if route == "get-tweet" {
					Action::GetTweet(None, TweetId(n))
				} else {
					Action::GlobalTimeline(None, n as usize)
				})
			}
			2 => {
				let tk = parse_nat(lines[0])?;
				let n = parse_nat(lines[1])?;
				Ok(if route == "get-tweet" {
					Action::GetTweet(Some(LoginToken(tk)), TweetId(n))
				} else {
					Action::GlobalTimeline(Some(LoginToken(tk)), n as usize)
				})
			}
			_ => Err(ParseError::WrongFieldCount),
		},
		// Token, then the username as the remainder.
		"follow-user" | "unfollow-user" => {
			let mut it = lines.into_iter();
			let tk = parse_nat(it.next().ok_or(ParseError::WrongFieldCount)?)?;
			let user = it.collect::<Vec<_>>().join("\r\n");
			Ok(if route == "follow-user" {
				Action::Follow(LoginToken(tk), user)
			} else {
				Action::Unfollow(LoginToken(tk), user)
			})
		}
		// Token only: exactly one line (proof: `parseNum1`).
		"logout" => {
			if lines.len() != 1 {
				return Err(ParseError::WrongFieldCount);
			}
			let tk = parse_nat(lines[0])?;
			Ok(Action::Logout(LoginToken(tk)))
		}
		// Username line, then the password as the remainder.
		"login" | "signup" => {
			let mut it = lines.into_iter();
			let user = it.next().ok_or(ParseError::WrongFieldCount)?.to_string();
			let pass = it.collect::<Vec<_>>().join("\r\n");
			Ok(if route == "login" {
				Action::Login(user, pass)
			} else {
				Action::Signup(user, pass)
			})
		}
		_ => Err(ParseError::BadRoute),
	}
}
