//! Properties and unit tests for [`formal_twitter::request`]: the types,
//! the wire format and the body parsing of `spec/Interface.agda`.
//!
//! The spec fixes the *out* direction, `to-request` (`Interface.agda:52`):
//! `POST /api/<name> HTTP/1.1`, the four fixed headers, a blank line, then
//! the body lines joined by `unlines-crlf` (a CRLF after every line), with
//! the leading fields in canonical decimal (`show`) of the tokens, ids and
//! lengths. The mirror of that wire format lives here — the backend never
//! emits requests, it only parses them — so the round trip
//! `parse-action (to-request a) ≡ a` can be checked, including free text
//! that itself contains CRLF, which the remainder logic recovers.
//!
//! Every QuickCheck property and unit test below names the proof in
//! `backend/ImplProofs.agda` section 9 that checks the same thing. The
//! spec postulates `unlines-crlf`, `show` and `octet-strlen`; the mirrors
//! here pin their semantics: `unlines-crlf` appends a CRLF after every
//! line (Haskell `unlines`), `show` is the canonical decimal rendering, and
//! `octet-strlen` is the UTF-8 byte length. The proofs are postulate-free
//! models of exactly those operations.
//!
//! The header-level rejections (`BadRoute`, `MissingContentLength`, ...)
//! guard requests the spec never emits — `Interface.agda` defines no
//! parsing — so their unit tests are transport-contract checks against the
//! models of `backend/ImplProofs.agda` section 9.5 (`route?`, `cl-all`,
//! `body?`), and the field-level rejections against the endpoint
//! parsers of section 9.3; the round-trip property is the spec-pinned one
//! and exercises the full pipeline end to end.

use quickcheck::Arbitrary;
use quickcheck::Gen;
use quickcheck::quickcheck;

use formal_twitter::request::HOST;
use formal_twitter::request::{Action, LoginToken, ParseError, TweetId};
use formal_twitter::request::{parse_action, parse_nat};
use formal_twitter::step::Command;

/// The spec's postulated `unlines-crlf`, mirrored: a CRLF after every line.
fn unlines_crlf(lines: &[String]) -> String {
	let mut s = String::new();
	for line in lines {
		s.push_str(line);
		s.push_str("\r\n");
	}
	s
}

/// The body lines per endpoint, exactly the lists `to-request` of
/// `Interface.agda:52` joins: the numeric fields first (canonical decimal),
/// free text as one line (which may itself contain CRLF), and for `post-reply`
/// the tweet id as the last line.
fn body_lines(a: &Action) -> (&'static str, Vec<String>) {
	let n = |x: i32| x.to_string();
	match a {
		Action::PostTweet(tk, txt) => ("post-tweet", vec![n(tk.0), txt.clone()]),
		Action::PostReply(tk, txt, twt) => ("post-reply", vec![n(tk.0), txt.clone(), n(twt.0)]),
		Action::DeleteTweet(tk, twt) => ("delete-tweet", vec![n(tk.0), n(twt.0)]),
		Action::Like(tk, twt) => ("like-tweet", vec![n(tk.0), n(twt.0)]),
		Action::Unlike(tk, twt) => ("unlike-tweet", vec![n(tk.0), n(twt.0)]),
		Action::Follow(tk, u) => ("follow-user", vec![n(tk.0), u.clone()]),
		Action::Unfollow(tk, u) => ("unfollow-user", vec![n(tk.0), u.clone()]),
		Action::GetTweet(Some(tk), twt) => ("get-tweet", vec![n(tk.0), n(twt.0)]),
		Action::GetTweet(None, twt) => ("get-tweet", vec![n(twt.0)]),
		Action::GlobalTimeline(Some(tk), len) => ("global-timeline", vec![n(tk.0), n(*len as i32)]),
		Action::GlobalTimeline(None, len) => ("global-timeline", vec![n(*len as i32)]),
		Action::PrivateTimeline(tk, len) => ("private-timeline", vec![n(tk.0), n(*len as i32)]),
		Action::Login(u, p) => ("login", vec![u.clone(), p.clone()]),
		Action::Logout(tk) => ("logout", vec![n(tk.0)]),
		Action::Signup(u, p) => ("signup", vec![u.clone(), p.clone()]),
	}
}

/// The spec's `to-request`: the request line, the four fixed headers with
/// `Content-Length` = the octet length of the body, a blank line, then the
/// body lines.
fn to_request(a: &Action) -> String {
	let (route, lines) = body_lines(a);
	let body = unlines_crlf(&lines);
	let mut all = vec![
		format!("POST /api/{route} HTTP/1.1"),
		format!("Host: {HOST}"),
		"Accept: application/json".to_string(),
		"Content-Type: text/plain; charset=utf-8".to_string(),
		format!("Content-Length: {}", body.len()),
		String::new(),
	];
	all.extend(lines);
	unlines_crlf(&all)
}

// ---------------------------------------------------------------------------
// Generators
// ---------------------------------------------------------------------------

/// An in-range `i32` (the spec's `Nat` narrowed, as the backend does).
#[derive(Clone, Debug)]
struct InRange(i32);

impl Arbitrary for InRange {
	fn arbitrary(g: &mut Gen) -> Self {
		InRange(i32::arbitrary(g).rem_euclid(i32::MAX))
	}
}

/// A value at or above `2^31`: every such decimal is out of `i32` range.
#[derive(Clone, Debug)]
struct AboveRange(i64);

impl Arbitrary for AboveRange {
	fn arbitrary(g: &mut Gen) -> Self {
		AboveRange((2147483648 + i64::arbitrary(g).unsigned_abs() % 1_000_000) as i64)
	}
}

/// A character pool that stresses the CRLF remainder logic: letters,
/// digits, spaces, and — when `crlf` is set — CR and LF. Usernames are
/// generated without CR/LF (a username is a single wire line); tweet text
/// and passwords are generated with them (the remainder logic must
/// recover them).
fn gen_text(g: &mut Gen, crlf: bool) -> String {
	let mut pool: Vec<char> = "abcXYZ019 \t!#%".chars().collect();
	if crlf {
		pool.push('\r');
		pool.push('\n');
	}
	let len = usize::arbitrary(g) % 8;
	(0..len)
		.map(|_| pool[usize::arbitrary(g) % pool.len()])
		.collect()
}

/// A non-username line list for the `unlines-crlf` split property: no line
/// contains CR or LF.
#[derive(Clone, Debug)]
struct LineList(Vec<String>);

impl Arbitrary for LineList {
	fn arbitrary(g: &mut Gen) -> Self {
		let n = usize::arbitrary(g) % 5;
		LineList((0..n).map(|_| gen_text(g, false)).collect())
	}
}

/// An arbitrary string, CR/LF included, for the join/split identity.
#[derive(Clone, Debug)]
struct AnyText(String);

impl Arbitrary for AnyText {
	fn arbitrary(g: &mut Gen) -> Self {
		AnyText(gen_text(g, true))
	}
}

/// A non-canonical numeric string: it always starts with a sign,
/// whitespace, a radix prefix, a letter or a non-ASCII digit. Every such
/// string must be rejected (the empty case is a unit test).
#[derive(Clone, Debug)]
struct JunkNumber(String);

impl Arbitrary for JunkNumber {
	fn arbitrary(g: &mut Gen) -> Self {
		let prefix = ["+", "-", " ", "\t", "0x", "٣", "e5"][usize::arbitrary(g) % 7];
		let digits = ["0", "7", "123", "99999999999999999999"][usize::arbitrary(g) % 4];
		let suffix = ["", " ", ".", "e5", "%"][usize::arbitrary(g) % 5];
		JunkNumber(format!("{prefix}{digits}{suffix}"))
	}
}

/// A `Content-Length` value the numeric decode rejects even after the trim
/// `content_length` applies: a sign, a radix prefix, a letter, a non-ASCII
/// digit, or a value above the bound.
#[derive(Clone, Debug)]
struct BadClValue(String);

impl Arbitrary for BadClValue {
	fn arbitrary(g: &mut Gen) -> Self {
		let prefix = ["+", "-", "0x", "٣", "e5"][usize::arbitrary(g) % 5];
		let digits = ["0", "7", "123", "99999999999999999999"][usize::arbitrary(g) % 4];
		let suffix = ["", ".", "e5", "%"][usize::arbitrary(g) % 4];
		BadClValue(format!("{prefix}{digits}{suffix}"))
	}
}

/// A duplicated `Content-Length` header's first value: either a canonical
/// decimal within the bound (which the decode accepts) or one it rejects.
#[derive(Clone, Debug)]
struct ClValue(Option<i32>, BadClValue);

impl Arbitrary for ClValue {
	fn arbitrary(g: &mut Gen) -> Self {
		ClValue(
			if usize::arbitrary(g) % 2 == 0 {
				Some(InRange::arbitrary(g).0)
			} else {
				None
			},
			BadClValue::arbitrary(g),
		)
	}
}

/// The generated actions, boxed in a local type: the orphan rule forbids
/// implementing `Arbitrary` for the crate's `Action` in a test crate.
#[derive(Clone, Debug)]
struct GenAction(Action);

impl Arbitrary for GenAction {
	fn arbitrary(g: &mut Gen) -> Self {
		let tok = LoginToken(InRange::arbitrary(g).0);
		let twt = TweetId(InRange::arbitrary(g).0);
		let txt = gen_text(g, true);
		let user = gen_text(g, false);
		let len = usize::arbitrary(g) % 16;
		GenAction(match usize::arbitrary(g) % 13 {
			0 => Action::PostTweet(tok, txt),
			1 => Action::PostReply(tok, txt, twt),
			2 => Action::DeleteTweet(tok, twt),
			3 => Action::Like(tok, twt),
			4 => Action::Unlike(tok, twt),
			5 => Action::Follow(tok, user),
			6 => Action::Unfollow(tok, user),
			7 => Action::GetTweet(Some(tok), twt),
			8 => Action::GetTweet(None, twt),
			9 => Action::GlobalTimeline(Some(tok), len),
			10 => Action::GlobalTimeline(None, len),
			11 => Action::PrivateTimeline(tok, len),
			_ => match usize::arbitrary(g) % 3 {
				0 => Action::Login(user, txt),
				1 => Action::Signup(user, txt),
				_ => Action::Logout(tok),
			},
		})
	}
}

// ---------------------------------------------------------------------------
// Properties (each has a matching proof in ImplProofs.agda section 9)
// ---------------------------------------------------------------------------

quickcheck! {
	/// The round trip: parsing the spec's `to-request` wire format recovers
	/// every generated `Action`, including free text that itself contains
	/// CRLF (the remainder logic) and both anonymous and logged-in shapes of
	/// `get-tweet`/`global-timeline` (disambiguated by line count).
	/// Proofs: `rt-post-tweet`, `rt-post-reply`, `rt-num2`, `rt-num1`,
	/// `rt-tok-text`, `rt-tok-text-num`, `rt-opttok-anon`, `rt-user-pass` in
	/// ImplProofs.agda.
	fn prop_action_roundtrip(a: GenAction) -> bool {
		let a = a.0;
		parse_action(&to_request(&a)) == Ok(a)
	}

	/// Every action's command is the one `from-input`
	/// (`Interface.agda:346`) assigns to it. Proofs: `fi-post-tweet`,
	/// `fi-post-reply`, `fi-delete-tweet`, `fi-like`, `fi-unlike`,
	/// `fi-follow`, `fi-unfollow`, `fi-get-tweet`, `fi-global-timeline`,
	/// `fi-private-timeline`, `fi-login`, `fi-logout`, `fi-signup` in
	/// ImplProofs.agda section 9.4.
	fn prop_from_input(a: GenAction) -> bool {
		let a = a.0;
		let c: Command = a.clone().into();
		match a {
			Action::PostTweet(tk, txt) =>
				c == Command::Publish { sid: tk.0, text: txt, parent: None },
			Action::PostReply(tk, txt, twt) =>
				c == Command::Publish { sid: tk.0, text: txt, parent: Some(twt.0) },
			Action::DeleteTweet(tk, twt) =>
				c == Command::Delete { sid: tk.0, pid: twt.0 },
			Action::Like(tk, twt) =>
				c == Command::Like { sid: tk.0, pid: twt.0 },
			Action::Unlike(tk, twt) =>
				c == Command::Unlike { sid: tk.0, pid: twt.0 },
			Action::Follow(tk, u) =>
				c == Command::Follow { sid: tk.0, followee: u },
			Action::Unfollow(tk, u) =>
				c == Command::Unfollow { sid: tk.0, followee: u },
			Action::GetTweet(tk, twt) =>
				c == Command::ReadPost { sid: tk.map(|t| t.0), pid: twt.0 },
			Action::GlobalTimeline(tk, len) =>
				c == Command::ReadGlobalTimeline { sid: tk.map(|t| t.0), n: len },
			Action::PrivateTimeline(tk, len) =>
				c == Command::ReadPersonalTimeline { sid: tk.0, n: len },
			Action::Login(u, p) =>
				c == Command::Authenticate { username: u, password: p },
			Action::Logout(tk) =>
				c == Command::RevokeToken { sid: tk.0 },
			Action::Signup(u, p) =>
				c == Command::Register { username: u, password: p },
		}
	}

	/// The numeric decode inverts the canonical decimal rendering of every
	/// in-range nat. Proof: `decodeNat-render` in ImplProofs.agda.
	fn prop_parse_nat_roundtrip(n: InRange) -> bool {
		parse_nat(&n.0.to_string()) == Ok(n.0)
	}

	/// The canonical rendering is injective: distinct nats get distinct
	/// decimal strings, so the decoder recovers `t` from `show t` and no
	/// two tokens collide. Proof: `render-injective` in ImplProofs.agda.
	fn prop_render_injective(a: InRange, b: InRange) -> bool {
		(a.0 == b.0) || (a.0.to_string() != b.0.to_string())
	}

	/// Every non-canonical numeric string is rejected: empty, signed,
	/// whitespace-padded, radix-prefixed, lettered or non-ASCII. Proof:
	/// `decode-rejects-non-digit` (and `decode-empty-nothing`) in
	/// ImplProofs.agda.
	fn prop_parse_nat_rejects_noncanonical(j: JunkNumber) -> bool {
		parse_nat(&j.0).is_err()
	}

	/// Every decimal whose value is at or above 2^31 (the backend's `i32`
	/// bound) is rejected as `BadNumber`. Proof: `decode≤-overflow` in
	/// ImplProofs.agda.
	fn prop_parse_nat_rejects_overflow(n: AboveRange) -> bool {
		parse_nat(&n.0.to_string()) == Err(ParseError::BadNumber)
	}

	/// `unlines-crlf` then splitting on CRLF recovers the line list plus the
	/// trailing empty line the final CRLF produces — the identity the parser
	/// drops. Proof: `splitCRL-ucrlf` (and `splitCRL-nil` for the empty line
	/// list) in ImplProofs.agda.
	fn prop_split_unlines_crlf(ll: LineList) -> bool {
		let s = unlines_crlf(&ll.0);
		let pieces: Vec<&str> = s.split("\r\n").collect();
		let mut expected: Vec<&str> = ll.0.iter().map(String::as_str).collect();
		expected.push("");
		pieces == expected
	}

	/// Joining the CRLF-split pieces recovers the original string — the
	/// identity the text-remainder logic relies on. Proof:
	/// `joinCRL-splitCRL` in ImplProofs.agda.
	fn prop_join_split_identity(t: AnyText) -> bool {
		t.0.split("\r\n").collect::<Vec<_>>().join("\r\n") == t.0
	}

	/// The `Content-Length` walk decodes every matching header line and keeps
	/// the last decoded value: a duplicate whose first value is not a decimal
	/// is rejected outright, while one that is in range is overridden by the
	/// real length that follows it. Proofs: `cl-all-bad-earlier` (the `None`
	/// branch) and `cl-all-ok-dup` (the `Some` branch) in ImplProofs.agda
	/// section 9.5, with the value decode of section 9.1.
	fn prop_content_length_last_wins(c: ClValue, a: GenAction) -> bool {
		let a = a.0;
		let (route, lines) = body_lines(&a);
		let body = unlines_crlf(&lines);
		let v = match c.0 {
			Some(n) => n.to_string(),
			None => c.1 .0.clone(),
		};
		let req = format!(
			"POST /api/{route} HTTP/1.1\r\nContent-Length: {v}\r\n\
			 Content-Length: {}\r\n\r\n{body}",
			body.len()
		);
		match c.0 {
			Some(_) => parse_action(&req) == Ok(a),
			None => parse_action(&req) == Err(ParseError::BadContentLength),
		}
	}

	/// `Content-Length` is the octet length of the body the parser accepts:
	/// every generated request parses, and its body is exactly that many
	/// bytes. Proof: `joinCRL-sep-len` in ImplProofs.agda pins the octet
	/// length of the wire body the parser accepts (over the §9 character
	/// carrier, one octet per character; the mirrors pin `octet-strlen`),
	/// `wireLines-rejoin` ties the length the parser measures to the body's
	/// own, and `parse_action` is total on `to_request` by
	/// `prop_action_roundtrip` (the `rt-*` lemmas).
	fn prop_content_length_is_octet_length(a: GenAction) -> bool {
		let req = to_request(&a.0);
		let (_, body) = req.split_once("\r\n\r\n").unwrap();
		let cl: usize = req
			.split("\r\n")
			.find(|h| h.to_ascii_lowercase().starts_with("content-length:"))
			.unwrap()
			.split_once(':')
			.unwrap()
			.1
			.trim()
			.parse()
			.unwrap();
		cl == body.len() && parse_action(&req).is_ok()
	}
}

// ---------------------------------------------------------------------------
// Unit tests (each names its matching proof in ImplProofs.agda section 9)
// ---------------------------------------------------------------------------

fn headers(route: &str, body: &str) -> String {
	format!(
		"POST /api/{route} HTTP/1.1\r\nHost: {HOST}\r\n\
		 Accept: application/json\r\n\
		 Content-Type: text/plain; charset=utf-8\r\n\
		 Content-Length: {}\r\n\r\n{body}",
		body.len()
	)
}

#[test]
fn post_tweet_request_matches_the_spec() {
	// to-request of `post-tweet (token 7) "hi"`: body "7\r\nhi\r\n", 7 bytes.
	assert_eq!(
		to_request(&Action::PostTweet(LoginToken(7), "hi".to_string())),
		"POST /api/post-tweet HTTP/1.1\r\nHost: api.example.com\r\n\
		 Accept: application/json\r\n\
		 Content-Type: text/plain; charset=utf-8\r\n\
		 Content-Length: 7\r\n\r\n7\r\nhi\r\n"
	);
	assert_eq!(
		parse_action(&to_request(&Action::PostTweet(
			LoginToken(7),
			"hi".to_string()
		))),
		Ok(Action::PostTweet(LoginToken(7), "hi".to_string()))
	);
}

#[test]
fn post_reply_request_matches_the_spec() {
	// Body lines: token, text, tweet id — the id is the last line.
	let a = Action::PostReply(LoginToken(3), "re".to_string(), TweetId(9));
	let req = to_request(&a);
	assert_eq!(
		req,
		"POST /api/post-reply HTTP/1.1\r\nHost: api.example.com\r\n\
		Accept: application/json\r\n\
		Content-Type: text/plain; charset=utf-8\r\n\
		Content-Length: 10\r\n\r\n3\r\nre\r\n9\r\n"
	);
	assert_eq!(parse_action(&req), Ok(a));
}

#[test]
fn numeric_endpoints_match_the_spec() {
	// delete-tweet/like-tweet/unlike-tweet: token + id, two lines.
	for (route, a) in [
		(
			"delete-tweet",
			Action::DeleteTweet(LoginToken(1), TweetId(2)),
		),
		("like-tweet", Action::Like(LoginToken(1), TweetId(2))),
		("unlike-tweet", Action::Unlike(LoginToken(1), TweetId(2))),
	] {
		let req = to_request(&a);
		assert!(req.starts_with(&format!("POST /api/{route} HTTP/1.1\r\n")));
		assert!(req.ends_with("\r\n\r\n1\r\n2\r\n"));
		assert_eq!(parse_action(&req), Ok(a.clone()));
	}
	// private-timeline: token + length.
	let a = Action::PrivateTimeline(LoginToken(1), 5);
	let req = to_request(&a);
	assert!(req.ends_with("\r\n\r\n1\r\n5\r\n"));
	assert_eq!(parse_action(&req), Ok(a));
	// get-tweet with and without a token: one line anonymous, two logged in.
	let anon = to_request(&Action::GetTweet(None, TweetId(4)));
	assert!(anon.ends_with("\r\n\r\n4\r\n"));
	assert_eq!(parse_action(&anon), Ok(Action::GetTweet(None, TweetId(4))));
	let auth = to_request(&Action::GetTweet(Some(LoginToken(1)), TweetId(4)));
	assert!(auth.ends_with("\r\n\r\n1\r\n4\r\n"));
	assert_eq!(
		parse_action(&auth),
		Ok(Action::GetTweet(Some(LoginToken(1)), TweetId(4)))
	);
	// global-timeline with and without a token.
	let anon = to_request(&Action::GlobalTimeline(None, 2));
	assert!(anon.ends_with("\r\n\r\n2\r\n"));
	assert_eq!(parse_action(&anon), Ok(Action::GlobalTimeline(None, 2)));
	let auth = to_request(&Action::GlobalTimeline(Some(LoginToken(1)), 2));
	assert!(auth.ends_with("\r\n\r\n1\r\n2\r\n"));
	assert_eq!(
		parse_action(&auth),
		Ok(Action::GlobalTimeline(Some(LoginToken(1)), 2))
	);
	// logout: token only.
	let a = Action::Logout(LoginToken(6));
	let req = to_request(&a);
	assert!(req.ends_with("\r\n\r\n6\r\n"));
	assert_eq!(parse_action(&req), Ok(a));
	// login/signup: username then password.
	let a = Action::Login("alice".to_string(), "pw".to_string());
	let req = to_request(&a);
	assert!(req.ends_with("\r\n\r\nalice\r\npw\r\n"));
	assert_eq!(parse_action(&req), Ok(a));
	let a = Action::Signup("alice".to_string(), "pw".to_string());
	let req = to_request(&a);
	assert!(req.ends_with("\r\n\r\nalice\r\npw\r\n"));
	assert_eq!(parse_action(&req), Ok(a));
	// follow/unfollow: token + username.
	let a = Action::Follow(LoginToken(1), "bob".to_string());
	let req = to_request(&a);
	assert!(req.ends_with("\r\n\r\n1\r\nbob\r\n"));
	assert_eq!(parse_action(&req), Ok(a));
	let a = Action::Unfollow(LoginToken(1), "bob".to_string());
	let req = to_request(&a);
	assert!(req.ends_with("\r\n\r\n1\r\nbob\r\n"));
	assert_eq!(parse_action(&req), Ok(a));
}

#[test]
fn from_input_matches_the_spec() {
	// One concrete value per `from-input` equation (`Interface.agda:346`):
	// the 13 `Action` constructors, with `get-tweet`/`global-timeline` in
	// both their `just` and `nothing` token shapes (the spec's two
	// equations each). Proofs: `fi-post-tweet`, `fi-post-reply`,
	// `fi-delete-tweet`, `fi-like`, `fi-unlike`, `fi-follow`, `fi-unfollow`,
	// `fi-get-tweet`, `fi-global-timeline`, `fi-private-timeline`, `fi-login`,
	// `fi-logout`, `fi-signup` in ImplProofs.agda section 9.4.
	let cases: Vec<(Action, Command)> = vec![
		(
			Action::PostTweet(LoginToken(7), "hi".to_string()),
			Command::Publish {
				sid: 7,
				text: "hi".to_string(),
				parent: None,
			},
		),
		(
			Action::PostReply(LoginToken(7), "re".to_string(), TweetId(3)),
			Command::Publish {
				sid: 7,
				text: "re".to_string(),
				parent: Some(3),
			},
		),
		(
			Action::DeleteTweet(LoginToken(7), TweetId(3)),
			Command::Delete { sid: 7, pid: 3 },
		),
		(
			Action::Like(LoginToken(7), TweetId(3)),
			Command::Like { sid: 7, pid: 3 },
		),
		(
			Action::Unlike(LoginToken(7), TweetId(3)),
			Command::Unlike { sid: 7, pid: 3 },
		),
		(
			Action::Follow(LoginToken(7), "bob".to_string()),
			Command::Follow {
				sid: 7,
				followee: "bob".to_string(),
			},
		),
		(
			Action::Unfollow(LoginToken(7), "bob".to_string()),
			Command::Unfollow {
				sid: 7,
				followee: "bob".to_string(),
			},
		),
		(
			Action::GetTweet(Some(LoginToken(7)), TweetId(3)),
			Command::ReadPost {
				sid: Some(7),
				pid: 3,
			},
		),
		(
			Action::GetTweet(None, TweetId(3)),
			Command::ReadPost { sid: None, pid: 3 },
		),
		(
			Action::GlobalTimeline(Some(LoginToken(7)), 2),
			Command::ReadGlobalTimeline { sid: Some(7), n: 2 },
		),
		(
			Action::GlobalTimeline(None, 2),
			Command::ReadGlobalTimeline { sid: None, n: 2 },
		),
		(
			Action::PrivateTimeline(LoginToken(7), 2),
			Command::ReadPersonalTimeline { sid: 7, n: 2 },
		),
		(
			Action::Login("alice".to_string(), "pw".to_string()),
			Command::Authenticate {
				username: "alice".to_string(),
				password: "pw".to_string(),
			},
		),
		(
			Action::Logout(LoginToken(7)),
			Command::RevokeToken { sid: 7 },
		),
		(
			Action::Signup("alice".to_string(), "pw".to_string()),
			Command::Register {
				username: "alice".to_string(),
				password: "pw".to_string(),
			},
		),
	];
	assert_eq!(cases.len(), 15);
	for (a, expected) in cases {
		assert_eq!(Command::from(a), expected);
	}
}

#[test]
fn content_length_is_the_octet_length() {
	// The Content-Length header is the UTF-8 byte length of the body, not
	// its character count (the spec's `octet-strlen`).  The carrier model's
	// octet-length identity is `joinCRL-sep-len` in ImplProofs.agda (one
	// octet per carrier character); the multi-byte case pinned here is the
	// mirror's refinement of that postulate.
	let a = Action::PostTweet(LoginToken(1), " ä\r\n".to_string());
	let req = to_request(&a);
	let body = req.split_once("\r\n\r\n").unwrap().1;
	let cl: usize = req
		.split("\r\n")
		.find(|h| h.to_ascii_lowercase().starts_with("content-length:"))
		.unwrap()
		.split_once(':')
		.unwrap()
		.1
		.trim()
		.parse()
		.unwrap();
	assert_eq!(cl, body.len());
	assert_ne!(cl, body.chars().count());
	assert_eq!(parse_action(&req), Ok(a));
}

#[test]
fn missing_blank_line_is_truncated() {
	// Transport contract (the spec emits no such request): no `\r\n\r\n`.
	assert_eq!(
		parse_action("POST /api/logout HTTP/1.1\r\nContent-Length: 3\r\n"),
		Err(ParseError::TruncatedBody)
	);
}

#[test]
fn unknown_route_is_bad_route() {
	assert_eq!(
		parse_action(&headers("delete-account", "7\r\n")),
		Err(ParseError::BadRoute)
	);
	assert_eq!(
		parse_action("GET /api/logout HTTP/1.1\r\n\r\n"),
		Err(ParseError::BadRoute)
	);
}

#[test]
fn missing_content_length_is_rejected() {
	let req = "POST /api/logout HTTP/1.1\r\nHost: x\r\n\r\n7\r\n";
	assert_eq!(parse_action(req), Err(ParseError::MissingContentLength));
}

#[test]
fn wrong_content_length_is_rejected() {
	// Transport contract (section 9.5): the body is measured against the
	// advertised length, shorter is truncated and longer is malformed.
	// Proofs: `body?-less`, `body?-long`, `body?-equal` in ImplProofs.agda.
	// Body shorter than the advertised length: truncated.
	let req = "POST /api/logout HTTP/1.1\r\nContent-Length: 9\r\n\r\n7\r\n";
	assert_eq!(parse_action(req), Err(ParseError::TruncatedBody));
	// Body longer than the advertised length: bad length.
	let req = "POST /api/logout HTTP/1.1\r\nContent-Length: 1\r\n\r\n77\r\n";
	assert_eq!(parse_action(req), Err(ParseError::BadContentLength));
}

#[test]
fn empty_body_for_required_fields_is_wrong_field_count() {
	// Proof: `parseNum1-empty-nothing` in ImplProofs.agda (a logout with no
	// body lines has no token to decode).
	let req = "POST /api/logout HTTP/1.1\r\nContent-Length: 0\r\n\r\n";
	assert_eq!(parse_action(req), Err(ParseError::WrongFieldCount));
	// Proof: `parseTokTextNum-empty-nothing` (post-reply needs two lines).
	let req = "POST /api/post-reply HTTP/1.1\r\nContent-Length: 3\r\n\r\n7\r\n";
	assert_eq!(parse_action(req), Err(ParseError::WrongFieldCount));
	// Proof: `parseNum2-empty-nothing` (delete-tweet needs exactly two).
	let req = "POST /api/delete-tweet HTTP/1.1\r\nContent-Length: 0\r\n\r\n";
	assert_eq!(parse_action(req), Err(ParseError::WrongFieldCount));
}

#[test]
fn wrong_field_count_for_fixed_shapes() {
	// logout with two lines: exactly one is expected, the extra is not
	// silently dropped.
	// Proof: `parseNum1-wrong-count` in ImplProofs.agda.
	let req = "POST /api/logout HTTP/1.1\r\nContent-Length: 6\r\n\r\n7\r\n8\r\n";
	assert_eq!(parse_action(req), Err(ParseError::WrongFieldCount));
	// delete-tweet with three lines: exactly two are expected.
	// Proof: `parseNum2-wrong-count` in ImplProofs.agda.
	let req = "POST /api/delete-tweet HTTP/1.1\r\nContent-Length: 9\r\n\r\n1\r\n2\r\n3\r\n";
	assert_eq!(parse_action(req), Err(ParseError::WrongFieldCount));
	// get-tweet with three lines: neither anonymous nor logged-in.
	// Proof: `parseOptTok-wrong-count` in ImplProofs.agda.
	let req = "POST /api/get-tweet HTTP/1.1\r\nContent-Length: 9\r\n\r\n1\r\n2\r\n3\r\n";
	assert_eq!(parse_action(req), Err(ParseError::WrongFieldCount));
}

#[test]
fn non_numeric_token_is_bad_number() {
	// Proofs: `decode-rejects-non-digit` in ImplProofs.agda (a sign, a
	// space and a letter are all non-digits).
	for bad in ["+7", "-7", " 7", "7 ", "7x", "x7", "", "7.0"] {
		let req = format!(
			"POST /api/logout HTTP/1.1\r\nContent-Length: {}\r\n\r\n{bad}\r\n",
			bad.len() + 2
		);
		assert_eq!(parse_action(&req), Err(ParseError::BadNumber), "{bad}");
	}
}

#[test]
fn overflowing_token_is_bad_number() {
	// Proof: `decode≤-overflow` in ImplProofs.agda (20 nines render a value
	// at or above 2^31, so the bounded decode rejects it).
	let req = "POST /api/logout HTTP/1.1\r\nContent-Length: 22\r\n\r\n99999999999999999999\r\n";
	assert_eq!(parse_action(req), Err(ParseError::BadNumber));
	// Ten digits above i32::MAX are rejected too.
	let req = "POST /api/logout HTTP/1.1\r\nContent-Length: 12\r\n\r\n3000000000\r\n";
	assert_eq!(parse_action(req), Err(ParseError::BadNumber));
}

#[test]
fn text_with_crlf_round_trips() {
	// The remainder logic: tweet text containing CRLF is recovered whole,
	// and post-reply takes the tweet id from the last line.
	// Proofs: `rt-post-tweet`, `rt-post-reply` in ImplProofs.agda.
	let txt = "line1\r\nline2\r\n";
	let a = Action::PostTweet(LoginToken(5), txt.to_string());
	assert_eq!(parse_action(&to_request(&a)), Ok(a.clone()));
	let b = Action::PostReply(LoginToken(5), txt.to_string(), TweetId(8));
	assert_eq!(parse_action(&to_request(&b)), Ok(b));
	// An empty text is a single empty line.
	let c = Action::PostTweet(LoginToken(5), String::new());
	assert_eq!(parse_action(&to_request(&c)), Ok(c));
}

#[test]
fn content_length_header_is_case_insensitive() {
	// Transport contract (section 9.5): HTTP header names are case-insensitive,
	// so the walk matches the line whatever its case (`cl-all`'s name test is
	// the ASCII-only refinement of that match).
	let req = "POST /api/logout HTTP/1.1\r\ncontent-length: 3\r\n\r\n7\r\n";
	assert_eq!(parse_action(req), Ok(Action::Logout(LoginToken(7))));
}

#[test]
fn malformed_request_line_is_bad_route() {
	// Transport contract (section 9.5): `parse_route` accepts exactly
	// `POST /api/<name> HTTP/1.1` for one of the 13 route names.
	// Proofs: `route?-method-rejected`, `route?-version-rejected`,
	// `route?-extra-rejected`, `route?-short-rejected`, `route?-path-rejected`,
	// `route?-unknown-rejected`, `route?-known` and `routes-13` in
	// ImplProofs.agda.
	// A method other than `POST`.
	assert_eq!(
		parse_action("GET /api/logout HTTP/1.1\r\n\r\n"),
		Err(ParseError::BadRoute)
	);
	// A version other than `HTTP/1.1`.
	assert_eq!(
		parse_action("POST /api/logout HTTP/1.2\r\n\r\n"),
		Err(ParseError::BadRoute)
	);
	// Tokens after the version.
	assert_eq!(
		parse_action("POST /api/logout HTTP/1.1 x\r\n\r\n"),
		Err(ParseError::BadRoute)
	);
	// Fewer than three tokens: no version at all.
	assert_eq!(
		parse_action("POST /api/logout\r\n\r\n"),
		Err(ParseError::BadRoute)
	);
	// An empty request line: a header-only request has no route.
	assert_eq!(parse_action("\r\n\r\n"), Err(ParseError::BadRoute));
	// A path that is not under `/api/`.
	assert_eq!(
		parse_action("POST /logout HTTP/1.1\r\n\r\n"),
		Err(ParseError::BadRoute)
	);
	// A name that is not one of the 13 (`route?-unknown-rejected`).
	assert_eq!(
		parse_action(&headers("delete-account", "7\r\n")),
		Err(ParseError::BadRoute)
	);
	// `route?-known`: every name of the table is accepted — a request whose
	// name is one of the 13 is never `BadRoute` (it may still fail on its
	// fields), which is the 13 equations of `Interface.agda:52`.
	for name in [
		"post-tweet",
		"post-reply",
		"delete-tweet",
		"like-tweet",
		"unlike-tweet",
		"follow-user",
		"unfollow-user",
		"get-tweet",
		"global-timeline",
		"private-timeline",
		"logout",
		"login",
		"signup",
	] {
		assert_ne!(
			parse_action(&headers(name, "7\r\n")),
			Err(ParseError::BadRoute),
			"{name}"
		);
	}
}

#[test]
fn malformed_content_length_is_rejected() {
	// Transport contract (section 9.5): the `Content-Length` value goes through
	// the same numeric decode as the body fields, and a header block with no
	// matching line is rejected.  Proofs: `cl-all-bad` (with
	// `parseNat-rejects-non-digit` for `abc`/`7x`/`-3`/`3.0`,
	// `parseNat-empty-nothing` for the empty value and
	// `parseNat-rejects-overflow` for 20 nines) and `cl-all-nones` in
	// ImplProofs.agda.
	for bad in ["abc", "", "99999999999999999999", "7x", "-3", "3.0"] {
		let req = format!("POST /api/logout HTTP/1.1\r\nContent-Length: {bad}\r\n\r\n7\r\n");
		assert_eq!(
			parse_action(&req),
			Err(ParseError::BadContentLength),
			"{bad}"
		);
	}
	// No `Content-Length` line at all: the three headers the spec emits without
	// it (`cl-all-nones`).
	let req = "POST /api/logout HTTP/1.1\r\nHost: x\r\n\r\n7\r\n";
	assert_eq!(parse_action(req), Err(ParseError::MissingContentLength));
	// A duplicate header: the last value wins (`cl-all-ok-dup`).
	let req = "POST /api/logout HTTP/1.1\r\nContent-Length: 99\r\nContent-Length: 3\r\n\r\n7\r\n";
	assert_eq!(parse_action(req), Ok(Action::Logout(LoginToken(7))));
	// ... but every matching line is decoded, so a malformed first value is
	// rejected even when the last one is right (`cl-all-bad-earlier`).
	let req = "POST /api/logout HTTP/1.1\r\nContent-Length: abc\r\nContent-Length: 3\r\n\r\n7\r\n";
	assert_eq!(parse_action(req), Err(ParseError::BadContentLength));
	// The value with no space after the colon, and padded with whitespace, is
	// the same header (`split_once` plus `trim`).
	let req = "POST /api/logout HTTP/1.1\r\nContent-Length:3\r\n\r\n7\r\n";
	assert_eq!(parse_action(req), Ok(Action::Logout(LoginToken(7))));
	let req = "POST /api/logout HTTP/1.1\r\nContent-Length:  3 \r\n\r\n7\r\n";
	assert_eq!(parse_action(req), Ok(Action::Logout(LoginToken(7))));
}

#[test]
fn empty_field_count_rejections() {
	// Section 9.3: an endpoint whose first field is a body line rejects an empty
	// body.  Proofs: `parseTokText-empty-nothing` (post-tweet, follow-user,
	// unfollow-user), `parseUserPass-empty-nothing` (login, signup),
	// `parseOptTok-empty-nothing` (get-tweet, global-timeline),
	// `parseNum1-empty-nothing` (logout, tested above).
	for route in [
		"post-tweet",
		"follow-user",
		"unfollow-user",
		"login",
		"signup",
	] {
		let req = format!("POST /api/{route} HTTP/1.1\r\nContent-Length: 0\r\n\r\n");
		assert_eq!(
			parse_action(&req),
			Err(ParseError::WrongFieldCount),
			"{route}"
		);
	}
	for route in ["get-tweet", "global-timeline"] {
		let req = format!("POST /api/{route} HTTP/1.1\r\nContent-Length: 0\r\n\r\n");
		assert_eq!(
			parse_action(&req),
			Err(ParseError::WrongFieldCount),
			"{route}"
		);
	}
}

#[test]
fn field_count_variants() {
	// Section 9.3: the fixed shapes take exactly their line count.  Proofs:
	// `parseNum2-wrong-count` (delete-tweet, like-tweet, unlike-tweet,
	// private-timeline), `parseOptTok-wrong-count` (get-tweet, global-timeline)
	// in ImplProofs.agda.
	// private-timeline with one line: the token alone is not enough.
	assert_eq!(
		parse_action(&headers("private-timeline", "7\r\n")),
		Err(ParseError::WrongFieldCount)
	);
	// ... and with three.
	assert_eq!(
		parse_action(&headers("private-timeline", "7\r\n2\r\n3\r\n")),
		Err(ParseError::WrongFieldCount)
	);
	// like-tweet/unlike-tweet with one line.
	for route in ["like-tweet", "unlike-tweet"] {
		assert_eq!(
			parse_action(&headers(route, "7\r\n")),
			Err(ParseError::WrongFieldCount),
			"{route}"
		);
	}
	// global-timeline with three lines: neither anonymous nor logged in.
	assert_eq!(
		parse_action(&headers("global-timeline", "1\r\n2\r\n3\r\n")),
		Err(ParseError::WrongFieldCount)
	);
	// get-tweet with one line is anonymous, with two logged in — the line count
	// alone decides (`rt-opttok-anon`, `rt-tok-text-num`).
	assert_eq!(
		parse_action(&headers("get-tweet", "4\r\n")),
		Ok(Action::GetTweet(None, TweetId(4)))
	);
	assert_eq!(
		parse_action(&headers("get-tweet", "1\r\n4\r\n")),
		Ok(Action::GetTweet(Some(LoginToken(1)), TweetId(4)))
	);
}

#[test]
fn bad_number_in_second_field() {
	// Section 9.3: a numeric field that is not a number rejects the whole body,
	// wherever it sits.  Proofs: `rt-num2-second-bad` (delete-tweet, like-tweet,
	// unlike-tweet, private-timeline), `rt-opttok-second-bad` (get-tweet,
	// global-timeline), `rt-post-reply-last-bad` (post-reply's tweet id is the
	// last line), `rt-tok-text-first-bad` (post-tweet, follow-user), each
	// instantiated with the carrier's non-digit segments
	// (`parseNat-ax-nothing`, `parseNat-dig-ax-nothing`).
	for route in [
		"delete-tweet",
		"like-tweet",
		"unlike-tweet",
		"private-timeline",
	] {
		assert_eq!(
			parse_action(&headers(route, "7\r\nx\r\n")),
			Err(ParseError::BadNumber),
			"{route}"
		);
	}
	for route in ["get-tweet", "global-timeline"] {
		assert_eq!(
			parse_action(&headers(route, "7\r\nx\r\n")),
			Err(ParseError::BadNumber),
			"{route}"
		);
	}
	// post-reply: the tweet id is the last line, so a bad id rejects it.
	assert_eq!(
		parse_action(&headers("post-reply", "7\r\nre\r\nx\r\n")),
		Err(ParseError::BadNumber)
	);
	// post-tweet and follow-user: the token line.
	assert_eq!(
		parse_action(&headers("post-tweet", "x\r\nhi\r\n")),
		Err(ParseError::BadNumber)
	);
	assert_eq!(
		parse_action(&headers("follow-user", "x\r\nbob\r\n")),
		Err(ParseError::BadNumber)
	);
	// A digit followed by a non-digit (`parseNat-dig-ax-nothing`).
	assert_eq!(
		parse_action(&headers("delete-tweet", "7\r\n7x\r\n")),
		Err(ParseError::BadNumber)
	);
	// An empty tweet-id line: the id is the last line, so an empty one rejects
	// (`rt-post-reply-last-bad` at `bad = []`, with `parseNat-empty-nothing`).
	assert_eq!(
		parse_action(&headers("post-reply", "7\r\nre\r\n\r\n\r\n")),
		Err(ParseError::BadNumber)
	);
	// An overflow in a non-first field (`parseNat-rejects-overflow`).
	assert_eq!(
		parse_action(&headers("delete-tweet", "7\r\n3000000000\r\n")),
		Err(ParseError::BadNumber)
	);
	assert_eq!(
		parse_action(&headers("post-reply", "7\r\nre\r\n3000000000\r\n")),
		Err(ParseError::BadNumber)
	);
}

#[test]
fn parse_nat_boundaries() {
	// Section 9.1: the bound instances of the numeric decode.  Proofs:
	// `parseNat-zero`, `parseNat-max`, `parseNat-bound` (via
	// `parseNat-rejects-overflow`), `parseNat-empty-nothing`,
	// `parseNat-rejects-non-digit` in ImplProofs.agda.
	assert_eq!(parse_nat("0"), Ok(0));
	assert_eq!(parse_nat("2147483647"), Ok(2147483647));
	assert_eq!(parse_nat("2147483648"), Err(ParseError::BadNumber));
	assert_eq!(parse_nat(""), Err(ParseError::BadNumber));
	// A hundred nines: far above the bound.
	let big = "9".repeat(100);
	assert_eq!(parse_nat(&big), Err(ParseError::BadNumber));
	// Non-ASCII digits: the decode is ASCII-only.
	assert_eq!(parse_nat("١٢٣"), Err(ParseError::BadNumber));
	// The decode is lenient about leading zeros — `"007"` decodes to 7.
	// Canonicity is what the spec's rendering guarantees (`render-injective`
	// is stated over the canonical renderings `to-request` emits), not a
	// property the decoder enforces, so no wire the spec produces is affected.
	assert_eq!(parse_nat("007"), Ok(7));
}

#[test]
fn crlf_text_edge_cases() {
	// The CRLF edge cases of the free-text fields.  Proofs:
	// `rt-post-tweet-empty-text`, `rt-post-tweet-crlf-text`,
	// `rt-post-reply-empty-text`, `rt-post-reply-crlf-text` and
	// `rt-login-empty-pass` (each a named instance of `rt-post-tweet`,
	// `rt-post-reply` and `rt-user-pass`), and `wireLines-nosep` for a body
	// without the format's final CRLF.
	// Text that is exactly one CRLF: two empty lines.
	let a = Action::PostTweet(LoginToken(5), "\r\n".to_string());
	assert_eq!(parse_action(&to_request(&a)), Ok(a.clone()));
	// A leading CRLF, a trailing one, a lone CR (not a separator) and a lone LF.
	for txt in ["\r\nx", "x\r\n", "a\rb", "\r", "\n"] {
		let a = Action::PostTweet(LoginToken(5), txt.to_string());
		assert_eq!(parse_action(&to_request(&a)), Ok(a.clone()), "{txt:?}");
	}
	// An empty password.
	let a = Action::Login("alice".to_string(), String::new());
	assert_eq!(parse_action(&to_request(&a)), Ok(a.clone()));
	let a = Action::Signup("alice".to_string(), String::new());
	assert_eq!(parse_action(&to_request(&a)), Ok(a));
	// An empty post-reply text, and one that ends in CRLF (which puts an empty
	// segment between the text and the tweet-id line).
	let a = Action::PostReply(LoginToken(5), String::new(), TweetId(8));
	assert_eq!(parse_action(&to_request(&a)), Ok(a.clone()));
	let a = Action::PostReply(LoginToken(5), "a\r\n".to_string(), TweetId(8));
	assert_eq!(parse_action(&to_request(&a)), Ok(a));
	// A body without the format's final CRLF: the parser pops the trailing empty
	// line only when it is there, so the last line is kept (`wireLines-nosep`).
	let req = "POST /api/post-tweet HTTP/1.1\r\nContent-Length: 5\r\n\r\n7\r\nhi";
	assert_eq!(
		parse_action(req),
		Ok(Action::PostTweet(LoginToken(7), "hi".to_string()))
	);
	let req = "POST /api/post-reply HTTP/1.1\r\nContent-Length: 8\r\n\r\n3\r\nre\r\n9";
	assert_eq!(
		parse_action(req),
		Ok(Action::PostReply(
			LoginToken(3),
			"re".to_string(),
			TweetId(9)
		))
	);
}
