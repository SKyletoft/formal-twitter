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
//! [`three_posts_appear_newest_first_in_personal_timeline`] is the multi-tweet
//! variant: three published tweets come back from the personal timeline in
//! `World.newest-first` order.
//! [`count_truncates_to_newest_tweets_in_personal_timeline`] pins the `take n`
//! stage: with three posts published, a count of 2 returns the two newest ids
//! and drops the oldest, so the truncation is observed rather than passing
//! vacuously (the other two tests ask for more tweets than exist, which `take n`
//! serves unchanged).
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

use harness::{Server, seed_self_follow, seed_session};

/// The spec's request content type (`Interface.agda:57`:
/// `Content-Type: text/plain; charset=utf-8`), shared by every `to-request`
/// body — `post-tweet` (`Interface.agda:53-58`) and `private-timeline`
/// (`Interface.agda:162-167`) alike.
const CONTENT_TYPE: &str = "text/plain; charset=utf-8";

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

/// Three tweets are published over HTTP in sequence, and the session's personal
/// timeline lists all three ids newest-first — `tweet-c`, `tweet-b`, `tweet-a`.
///
/// Same flow as [`published_tweet_appears_in_personal_timeline`], but with
/// three posts, so the ordering of `World.newest-first` (`spec/Twitter.agda:70`)
/// is actually observed: `Step.successful-post` (`spec/Twitter.agda:389`)
/// prepends each new pid to `World.newest-first`, and
/// `Step.get-personal-timeline` (`spec/Twitter.agda:555`) reads that list
/// newest-first without reordering. The account and its self-follow are seeded
/// first, so every post's author is followed by the session user
/// (`follows-post-author`, `spec/Twitter.agda:364`).
#[test]
fn three_posts_appear_newest_first_in_personal_timeline() {
	let server = Server::start();
	seed_session(server.db_path(), "alice", 1, true);
	seed_self_follow(server.db_path(), "alice");

	// Publish three tweets, each a `to-request` body (`Interface.agda:53-58`):
	// the session token line, then the text. Every one reports the id of the
	// post it created (`ImplProofs.post-tweet-created-maps-to-tweet-id`), and a
	// fresh database hands out the pids 1, 2, 3 in order, so the exact bodies
	// are asserted rather than just "some id".
	let tweets = ["1\ntweet-a\n", "1\ntweet-b\n", "1\ntweet-c\n"];
	let expected_ids = ["1", "2", "3"];
	for (body, tweet_id) in tweets.iter().zip(&expected_ids) {
		let resp = server.post("/api/post-tweet", CONTENT_TYPE, body);
		assert_eq!(resp.status_code(), 200, "a valid session creates the post");
		assert_eq!(resp.header("content-type"), Some("application/json"));
		assert_eq!(
			resp.body_str(),
			format!("{{\"tweet_id\": \"{tweet_id}\"}}"),
			"the created post's id is reported (fresh db ⇒ successive pids)"
		);
	}

	// Read the personal timeline: the request body is the token line plus the
	// count (`Interface.agda:162-170`), and the response holds the
	// `returned-timeline` ids of the pipeline's output
	// (`ImplProofs.private-timeline-valid-session-result-is-pipeline`). All
	// three tweets are readable (the self-follow makes their author the session
	// user) and come back most-recent-first
	// (`ImplProofs.private-timeline-returned-maps-to-timeline` renders the
	// ids bare, in the order of `World.newest-first`).
	let resp = server.post("/api/private-timeline", CONTENT_TYPE, "1\n10\n");
	assert_eq!(
		resp.status_code(),
		200,
		"a valid session returns the personal timeline"
	);
	assert_eq!(resp.header("content-type"), Some("application/json"));
	assert_eq!(
		resp.body_str(),
		"{\"timeline\": [3, 2, 1]}",
		"the three tweets are listed most-recent-first"
	);

	// Reading changed nothing (`ImplProofs.private-timeline-preserves-world`):
	// the same timeline is served again.
	let resp = server.post("/api/private-timeline", CONTENT_TYPE, "1\n10\n");
	assert_eq!(resp.status_code(), 200, "the timeline is served again");
	assert_eq!(
		resp.body_str(),
		"{\"timeline\": [3, 2, 1]}",
		"reading the timeline leaves the world unchanged"
	);
}

/// Three tweets are published over HTTP, and a personal-timeline request with
/// count 2 returns the two *newest* ids — `{"timeline": [3, 2]}` — so the
/// `take n` stage of the pipeline truncates from the newest end and drops the
/// oldest post.
///
/// The two tests above request more tweets than exist (count 10), which `take n`
/// serves unchanged and so never observes the truncation. Here the pipeline's
/// order matters: `Step.get-personal-timeline` (`spec/Twitter.agda:555-564`)
/// filters `World.newest-first` (`spec/Twitter.agda:70`) and *then* applies
/// `take n`, so the ids kept are the first `n` of the newest-first list — pids
/// 3 and 2 — and pid 1 falls off the end. Already proved by
/// `ImplProofs.private-timeline-valid-session-result-is-pipeline` (`backend/ImplProofs.agda:1001`,
/// whose `personal-pipeline` includes `take n`), with the `{"timeline": …}`
/// rendering proved by `ImplProofs.private-timeline-returned-maps-to-timeline`
/// (`backend/ImplProofs.agda:1040`); the matching QuickCheck properties are
/// `personal_timeline_matches_spec_pipeline` and
/// `private_timeline_returned_maps_to_timeline_json` in `tests/properties.rs`.
/// No new proof is needed, only a network-level check of the truncation.
#[test]
fn count_truncates_to_newest_tweets_in_personal_timeline() {
	let server = Server::start();
	seed_session(server.db_path(), "alice", 1, true);
	seed_self_follow(server.db_path(), "alice");

	// Publish three tweets, exactly as in
	// [`three_posts_appear_newest_first_in_personal_timeline`]: the fresh
	// database hands out pids 1, 2, 3, so the newest-first list is
	// `[3, 2, 1]` before truncation.
	let tweets = ["1\ntweet-a\n", "1\ntweet-b\n", "1\ntweet-c\n"];
	let expected_ids = ["1", "2", "3"];
	for (body, tweet_id) in tweets.iter().zip(&expected_ids) {
		let resp = server.post("/api/post-tweet", CONTENT_TYPE, body);
		assert_eq!(resp.status_code(), 200, "a valid session creates the post");
		assert_eq!(resp.header("content-type"), Some("application/json"));
		assert_eq!(
			resp.body_str(),
			format!("{{\"tweet_id\": \"{tweet_id}\"}}"),
			"the created post's id is reported (fresh db ⇒ successive pids)"
		);
	}

	// Request a personal timeline with count 2: the request body is the token
	// line plus the count (`Interface.agda:162-170`). `take 2` keeps the first
	// two entries of `World.newest-first` — the newest tweets — so the oldest
	// post's id is absent from the response
	// (`ImplProofs.private-timeline-valid-session-result-is-pipeline`).
	let resp = server.post("/api/private-timeline", CONTENT_TYPE, "1\n2\n");
	assert_eq!(
		resp.status_code(),
		200,
		"a valid session returns the personal timeline"
	);
	assert_eq!(resp.header("content-type"), Some("application/json"));
	assert_eq!(
		resp.body_str(),
		"{\"timeline\": [3, 2]}",
		"take 2 keeps the newest two posts and drops the oldest (pid 1)"
	);

	// Reading changed nothing (`ImplProofs.private-timeline-preserves-world`):
	// the same truncated timeline is served again.
	let resp = server.post("/api/private-timeline", CONTENT_TYPE, "1\n2\n");
	assert_eq!(resp.status_code(), 200, "the timeline is served again");
	assert_eq!(
		resp.body_str(),
		"{\"timeline\": [3, 2]}",
		"reading the timeline leaves the world unchanged"
	);
}
