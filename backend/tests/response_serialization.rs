//! Response-serialization tests: the JSON shape of the dispatch response
//! ([`Command`]) and of the error responses ([`ApiError`],
//! [`parse_error_response`]).
//!
//! The spec fixes `Command` (`spec/Twitter.agda:111`) and `from-input`
//! (`spec/Interface.agda:346`), but no JSON encoding: the wire body of a
//! response is a transport contract of the backend.  `server.rs` answers a
//! successful dispatch with serde's default externally tagged encoding
//! (`step.rs`): the variant name is the single key, the variant's fields the
//! value in declaration order, and `Option` as the number or `null`.  The
//! tests below pin that shape as exact compact strings — the network tests in
//! `tests/server.rs` compare the response against `to_value(Command::from(a))`,
//! which runs both sides through the same serde derive, so they cannot catch
//! a shape regression this file can.
//!
//! [`parse_error_response`] maps every [`ParseError`] to a status and a
//! two-field JSON body; three of its six variants (`MissingContentLength`,
//! `BadContentLength`, `TruncatedBody`) are unreachable over the wire (Rocket's
//! own HTTP parsing rejects those requests first), so the whole table is
//! checked here at the function level — the reachable classes are also checked
//! over the wire in `tests/server.rs`.
//!
//! Every test and property names the proof in `backend/ImplProofs.agda`
//! section 10.1 that checks the same thing.  The spec pins no encoding, so
//! the proofs are model lemmas in the style of section 9.5: postulate-free
//! `refl` equations over the section 8.1 `TCommand` model.

use quickcheck::Arbitrary;
use quickcheck::Gen;
use quickcheck::quickcheck;

use formal_twitter::request::ParseError;
use formal_twitter::server::{ApiError, parse_error_response};
use formal_twitter::step::Command;
use rocket::http::Status;
use rocket::serde::json::{Value, serde_json};

// ---------------------------------------------------------------------------
// The exact JSON shape of `Command`
// ---------------------------------------------------------------------------

#[test]
fn command_json_shape_is_externally_tagged() {
	// The exact compact JSON of every `Command` constructor: the variant name
	// is the single key, the fields follow in declaration order, and the
	// optional fields render as the number or `null` (the 12 variants, with
	// `Publish`, `ReadPost` and `ReadGlobalTimeline` in both shapes).
	// Proofs: `js-publish`, `js-delete`, `js-read-post`,
	// `js-personal-timeline`, `js-global-timeline`, `js-auth`, `js-revoke`,
	// `js-register`, `js-follow`, `js-unfollow`, `js-like`, `js-unlike` in
	// ImplProofs.agda section 10.1 (the `null`/number rendering: `jmaybe-*`).
	let cases: Vec<(Command, &str)> = vec![
		(
			Command::Publish {
				sid: 7,
				text: "hi".to_string(),
				parent: None,
			},
			r#"{"Publish":{"sid":7,"text":"hi","parent":null}}"#,
		),
		(
			Command::Publish {
				sid: 7,
				text: "re".to_string(),
				parent: Some(3),
			},
			r#"{"Publish":{"sid":7,"text":"re","parent":3}}"#,
		),
		(
			Command::Delete { sid: 7, pid: 3 },
			r#"{"Delete":{"sid":7,"pid":3}}"#,
		),
		(
			Command::ReadPost {
				sid: Some(7),
				pid: 3,
			},
			r#"{"ReadPost":{"sid":7,"pid":3}}"#,
		),
		(
			Command::ReadPost { sid: None, pid: 3 },
			r#"{"ReadPost":{"sid":null,"pid":3}}"#,
		),
		(
			Command::ReadPersonalTimeline { sid: 7, n: 5 },
			r#"{"ReadPersonalTimeline":{"sid":7,"n":5}}"#,
		),
		(
			Command::ReadGlobalTimeline { sid: Some(7), n: 2 },
			r#"{"ReadGlobalTimeline":{"sid":7,"n":2}}"#,
		),
		(
			Command::ReadGlobalTimeline { sid: None, n: 2 },
			r#"{"ReadGlobalTimeline":{"sid":null,"n":2}}"#,
		),
		(
			Command::Authenticate {
				username: "alice".to_string(),
				password: "pw".to_string(),
			},
			r#"{"Authenticate":{"username":"alice","password":"pw"}}"#,
		),
		(
			Command::RevokeToken { sid: 7 },
			r#"{"RevokeToken":{"sid":7}}"#,
		),
		(
			Command::Register {
				username: "alice".to_string(),
				password: "pw".to_string(),
			},
			r#"{"Register":{"username":"alice","password":"pw"}}"#,
		),
		(
			Command::Follow {
				sid: 7,
				followee: "bob".to_string(),
			},
			r#"{"Follow":{"sid":7,"followee":"bob"}}"#,
		),
		(
			Command::Unfollow {
				sid: 7,
				followee: "bob".to_string(),
			},
			r#"{"Unfollow":{"sid":7,"followee":"bob"}}"#,
		),
		(
			Command::Like { sid: 7, pid: 3 },
			r#"{"Like":{"sid":7,"pid":3}}"#,
		),
		(
			Command::Unlike { sid: 7, pid: 3 },
			r#"{"Unlike":{"sid":7,"pid":3}}"#,
		),
	];
	assert_eq!(cases.len(), 15);
	for (c, expected) in cases {
		assert_eq!(serde_json::to_string(&c).unwrap(), expected, "{c:?}");
	}
}

#[test]
fn command_json_escapes_text() {
	// The free-text fields as serde_json renders them: quote, backslash, LF
	// and tab escaped; everything else — including non-ASCII — passes through
	// as raw UTF-8.  The shape (the `text` key, the single string value) is
	// pinned by `js-publish`; the escaping itself is serde_json's contract,
	// as the section 9.5 transport contracts are.
	let c = Command::Publish {
		sid: 1,
		text: "a\"b\\c\nd\te".to_string(),
		parent: None,
	};
	assert_eq!(
		serde_json::to_string(&c).unwrap(),
		r#"{"Publish":{"sid":1,"text":"a\"b\\c\nd\te","parent":null}}"#
	);
	let c = Command::Publish {
		sid: 1,
		text: String::new(),
		parent: None,
	};
	assert_eq!(
		serde_json::to_string(&c).unwrap(),
		r#"{"Publish":{"sid":1,"text":"","parent":null}}"#
	);
	let c = Command::Publish {
		sid: 1,
		text: "ä".to_string(),
		parent: None,
	};
	assert_eq!(
		serde_json::to_string(&c).unwrap(),
		r#"{"Publish":{"sid":1,"text":"ä","parent":null}}"#
	);
}

#[test]
fn command_json_numbers_are_bare() {
	// The numeric fields render as bare JSON numbers (never strings), at the
	// bounds of the backend's `i32` narrowing.  Proofs: the `jnum` clauses of
	// `ser-command` (ImplProofs.agda section 10.1); the bound itself is
	// section 9.1's `BOUND` (a representational narrowing, as the `fi-*`
	// lemmas of section 9.4 note).
	let c = Command::Publish {
		sid: 0,
		text: String::new(),
		parent: Some(0),
	};
	assert_eq!(
		serde_json::to_string(&c).unwrap(),
		r#"{"Publish":{"sid":0,"text":"","parent":0}}"#
	);
	let c = Command::Delete {
		sid: i32::MAX,
		pid: i32::MIN,
	};
	assert_eq!(
		serde_json::to_string(&c).unwrap(),
		r#"{"Delete":{"sid":2147483647,"pid":-2147483648}}"#
	);
	let c = Command::ReadGlobalTimeline { sid: None, n: 0 };
	assert_eq!(
		serde_json::to_string(&c).unwrap(),
		r#"{"ReadGlobalTimeline":{"sid":null,"n":0}}"#
	);
}

// ---------------------------------------------------------------------------
// The error responses
// ---------------------------------------------------------------------------

#[test]
fn api_error_json_shape() {
	// The error body: exactly two fields, `error` then `message`, in
	// declaration order.  Proof: `er-body-bad-route` in ImplProofs.agda
	// section 10.1.
	let e = ApiError {
		error: "BadRoute",
		message: "the route or method is not one of the thirteen API endpoints",
	};
	assert_eq!(
		serde_json::to_string(&e).unwrap(),
		r#"{"error":"BadRoute","message":"the route or method is not one of the thirteen API endpoints"}"#
	);
}

#[test]
fn parse_error_response_maps_every_variant() {
	// All six `ParseError` variants — including the three unreachable over
	// the wire (`MissingContentLength`, `BadContentLength`, `TruncatedBody`:
	// Rocket's own HTTP parsing rejects those requests before the handler
	// runs) — as the status, the two body fields, and the exact two-key JSON
	// object.  Proofs: `er-bad-route`, `er-missing-content-length`,
	// `er-bad-content-length`, `er-truncated-body`, `er-wrong-field-count`,
	// `er-bad-number` and the `er-body-*` lemmas of ImplProofs.agda section
	// 10.1.
	let cases: Vec<(ParseError, Status, &str, &str)> = vec![
		(
			ParseError::BadRoute,
			Status::NotFound,
			"BadRoute",
			"the route or method is not one of the thirteen API endpoints",
		),
		(
			ParseError::MissingContentLength,
			Status::BadRequest,
			"MissingContentLength",
			"the request has no Content-Length header",
		),
		(
			ParseError::BadContentLength,
			Status::BadRequest,
			"BadContentLength",
			"the body does not match the advertised Content-Length",
		),
		(
			ParseError::TruncatedBody,
			Status::BadRequest,
			"TruncatedBody",
			"the request ends before the advertised body",
		),
		(
			ParseError::WrongFieldCount,
			Status::BadRequest,
			"WrongFieldCount",
			"the body does not have the field count the endpoint expects",
		),
		(
			ParseError::BadNumber,
			Status::BadRequest,
			"BadNumber",
			"a numeric field is not a canonical decimal within the i32 bound",
		),
	];
	assert_eq!(cases.len(), 6);
	for (e, status, error, message) in cases {
		let (s, body) = parse_error_response(e);
		assert_eq!(s, status, "{e:?}");
		assert_eq!(body.0.error, error, "{e:?}");
		assert_eq!(body.0.message, message, "{e:?}");
		// The wire body: the `Json` wrapper is transparent, the responder
		// serializes the inner `ApiError`.
		assert_eq!(
			serde_json::to_value(&body.0).unwrap(),
			serde_json::json!({ "error": error, "message": message }),
			"{e:?}"
		);
	}
}

// ---------------------------------------------------------------------------
// Property (has a matching proof in ImplProofs.agda section 10.1)
// ---------------------------------------------------------------------------

/// The twelve variant names of `Command`, in declaration order — the mirror
/// of `cmd-names` in ImplProofs.agda section 10.1 (its `names-12` lemma
/// pins the count, as the array's length pins it here).
const NAMES: [&str; 12] = [
	"Publish",
	"Delete",
	"ReadPost",
	"ReadPersonalTimeline",
	"ReadGlobalTimeline",
	"Authenticate",
	"RevokeToken",
	"Register",
	"Follow",
	"Unfollow",
	"Like",
	"Unlike",
];

/// An in-range `i32` (the spec's `Nat` narrowed, as the backend does).
#[derive(Clone, Debug)]
struct InRange(i32);

impl Arbitrary for InRange {
	fn arbitrary(g: &mut Gen) -> Self {
		InRange(i32::arbitrary(g).rem_euclid(i32::MAX))
	}
}

/// A character pool for the text fields: letters, digits, spaces, and — when
/// `crlf` is set — CR and LF.  Usernames are generated without CR/LF (a
/// username is a single wire line); tweet text and passwords are generated
/// with them.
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

/// The generated commands, boxed in a local type: the orphan rule forbids
/// implementing `Arbitrary` for the crate's `Command` in a test crate (the
/// `GenAction` workaround of `tests/server.rs`).  All twelve variants, the
/// three optional fields in both shapes, in-range ids, CRLF-bearing text.
#[derive(Clone, Debug)]
struct GenCommand(Command);

impl Arbitrary for GenCommand {
	fn arbitrary(g: &mut Gen) -> Self {
		let sid = InRange::arbitrary(g).0;
		let pid = InRange::arbitrary(g).0;
		let txt = gen_text(g, true);
		let user = gen_text(g, false);
		let n = usize::arbitrary(g) % 16;
		GenCommand(match usize::arbitrary(g) % 12 {
			0 => Command::Publish {
				sid,
				text: txt,
				parent: None,
			},
			1 => Command::Publish {
				sid,
				text: txt,
				parent: Some(pid),
			},
			2 => Command::Delete { sid, pid },
			3 => Command::ReadPost {
				sid: Some(sid),
				pid,
			},
			4 => Command::ReadPost { sid: None, pid },
			5 => Command::ReadPersonalTimeline { sid, n },
			6 => Command::ReadGlobalTimeline { sid: Some(sid), n },
			7 => Command::ReadGlobalTimeline { sid: None, n },
			8 => Command::Authenticate {
				username: user.clone(),
				password: txt,
			},
			9 => Command::RevokeToken { sid },
			10 => Command::Register {
				username: user.clone(),
				password: txt,
			},
			11 => Command::Follow {
				sid,
				followee: user.clone(),
			},
			_ => match usize::arbitrary(g) % 3 {
				0 => Command::Unfollow {
					sid,
					followee: user.clone(),
				},
				1 => Command::Like { sid, pid },
				_ => Command::Unlike { sid, pid },
			},
		})
	}
}

quickcheck! {
	/// The response names the command: every serialized `Command` is a
	/// single-key JSON object whose key is one of the twelve variant names
	/// (serde's externally tagged encoding, documented in `step.rs`; the
	/// exact name↔constructor mapping and field order are pinned by the
	/// table tests above).  Proof: `ser-key∈names` in ImplProofs.agda
	/// section 10.1.
	fn prop_command_json_names_the_constructor(c: GenCommand) -> bool {
		match serde_json::to_value(c.0) {
			Ok(Value::Object(map)) => {
				map.len() == 1 && map.keys().any(|k| NAMES.contains(&k.as_str()))
			}
			_ => false,
		}
	}
}
