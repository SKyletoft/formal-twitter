//! Integration tests for the personal timeline over the network: publish a
//! tweet over `POST /api/post-tweet` and read it back through that session's
//! `POST /api/private-timeline`. The backend binary runs as a subprocess
//! against a temporary SQLite database (see `tests/harness`), and requests go
//! over real TCP; each test gets its own database and port.
//!
//! [`published_tweet_appears_in_personal_timeline`] is the task's flow: seed an
//! account and an active session in a temporary database, publish a tweet over
//! HTTP, then request that session's personal timeline and assert the new
//! tweet's id is present.
//!
//! Spec content: no new proofs. The personal timeline is
//! `Step.get-personal-timeline` (`spec/Twitter.agda:555`), whose pipeline is
//! `returned-timeline ∘ take n ∘ filterᵇ (follows-post-author user) ∘
//! filter (can-read-post sid) ∘ World.newest-first`; `follows-post-author`
//! (`spec/Twitter.agda:364`) lists a post only when the session user follows
//! its author, which is why the test seeds a self-follow row so the poster's
//! own tweet is readable. The outcomes exercised are already proved by
//! `ImplProofs.post-tweet-created-maps-to-tweet-id` (`POST /api/post-tweet`
//! with a valid session ⇒ `{"tweet_id": …}`),
//! `ImplProofs.private-timeline-valid-session-result-is-pipeline` (the
//! pipeline over the seeded world),
//! `ImplProofs.private-timeline-returned-maps-to-timeline` (the
//! `{"timeline": …}` rendering of `show-tweets`'s bare ids), and
//! `ImplProofs.private-timeline-preserves-world` (reading changes nothing, so
//! the timeline can be served again). The matching QuickCheck properties are
//! in `tests/properties.rs` (`post_tweet_created_maps_to_tweet_id`,
//! `personal_timeline_matches_spec_pipeline`,
//! `private_timeline_returned_maps_to_timeline_json`,
//! `private_timeline_preserves_world`).

mod harness;

use std::path::Path;

use diesel::prelude::*;
use formal_twitter::db::establish;
use formal_twitter::schema::follows;
use harness::{Server, seed_session};

/// The spec's request content type (`Interface.agda:57`:
/// `Content-Type: text/plain; charset=utf-8`), shared by every `to-request`
/// body — `post-tweet` (`Interface.agda:53-58`) and `private-timeline`
/// (`Interface.agda:162-167`) alike.
const CONTENT_TYPE: &str = "text/plain; charset=utf-8";

/// Seeds the `World.follows` self-row (`follows username username ≡ true`)
/// directly in the database, before the test's first HTTP write (SQLite is
/// single-writer — see [`harness::seed_session`]).
///
/// The personal timeline lists a post only when the session user follows its
/// author (`follows-post-author`, `spec/Twitter.agda:364`), and a user's own
/// tweet is readable only if that user follows themselves. `register` does not
/// create such a row: `Step.create-account` (`spec/Twitter.agda:468`) constrains
/// `World.follows` only for pairs of users other than the new username. The
/// self-follow is legal — `Step.follow-user` (`spec/Twitter.agda:653`) only
/// requires that the follower have a valid session — so seeding it directly is
/// spec-compliant and needs no production change.
fn seed_self_follow(db_path: &Path, username: &str) {
	let mut conn = establish(db_path).expect("establish the database for seeding");
	diesel::insert_into(follows::table)
		.values((
			follows::follower.eq(username),
			follows::followee.eq(username),
		))
		.execute(&mut conn)
		.expect("seed the self-follow");
}

/// An account and an active session are seeded in the temporary database, a
/// tweet is published over HTTP, and the session's personal timeline lists the
/// new tweet's id (newest-first).
#[test]
fn published_tweet_appears_in_personal_timeline() {
	let server = Server::start();
	seed_session(server.db_path(), "alice", 1, true);
	seed_self_follow(server.db_path(), "alice");

	// Publish the tweet: `post-tweet (token 1) "hello"`, the spec's
	// `to-request` body framing — the token line, then the text. A valid
	// session creates the post and reports its id
	// (`ImplProofs.post-tweet-created-maps-to-tweet-id`); the post is
	// persisted before serving, and a fresh database gives the first post id 1.
	let resp = server.post("/api/post-tweet", CONTENT_TYPE, "1\nhello\n");
	assert_eq!(resp.status_code(), 200, "a valid session creates the post");
	assert_eq!(resp.header("content-type"), Some("application/json"));
	assert_eq!(
		resp.body_str(),
		"{\"tweet_id\": \"1\"}",
		"the created post's id is reported (fresh db ⇒ pid 1)"
	);

	// Read the personal timeline for the same session: the request body is the
	// token line plus the count (`Interface.agda:162-170`), and the response is
	// the `returned-timeline` ids. The new tweet heads the list, because
	// `Step.successful-post` prepends it to `World.newest-first` and the
	// timeline reads that list newest-first
	// (`ImplProofs.private-timeline-valid-session-result-is-pipeline`).
	let resp = server.post("/api/private-timeline", CONTENT_TYPE, "1\n10\n");
	assert_eq!(
		resp.status_code(),
		200,
		"a valid session returns the personal timeline"
	);
	assert_eq!(resp.header("content-type"), Some("application/json"));
	assert_eq!(
		resp.body_str(),
		"{\"timeline\": [1]}",
		"the published tweet's id is in the personal timeline"
	);

	// Reading changed nothing (`ImplProofs.private-timeline-preserves-world`):
	// the same timeline is served again, and the post still exists.
	let resp = server.post("/api/private-timeline", CONTENT_TYPE, "1\n10\n");
	assert_eq!(resp.status_code(), 200, "the timeline is served again");
	assert_eq!(
		resp.body_str(),
		"{\"timeline\": [1]}",
		"reading the timeline leaves the world unchanged"
	);
}
