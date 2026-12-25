# todo.md — formal-twitter backend

## Timeline read-path selection — staged contract, tests, proofs, and stubs

Accepted contract mirrored from `spec/Twitter.agda:555-583`; spec files remain
unchanged:

- New `backend/src/timeline.rs` module defines the request-local
  `TimelineSnapshot` (newest-first IDs, session status + account-existence
  marker, post authorization records, and follow edges) and the
  `TimelineSource` loader boundary. The snapshot implements the existing
  `SessionLookup` and `TimelineReadWorld` traits so visibility helpers run
  unchanged without repository queries inside per-ID predicates.
- `TimelineSource` must read from one consistent snapshot and expose batched
  `load_session_status`, `load_account_exists`, `load_newest_first`,
  `load_post_records`, and `load_followed_authors` calls. The future Diesel
  implementation must satisfy the same boundary inside one transaction and
  must not be passed directly to per-ID helper predicates.
- Selection pipelines (filtering precedes `take`; validated username is used
  for personal follow filtering; `None` optional session maps to public):
  - public: `filter_public` -> `take_first`.
  - authenticated global: `can_have_valid_session` first, then
    `filter_readable` -> `take_first`.
  - personal: `can_have_valid_session` first, then `filter_readable` ->
    `filter_followed_authors(validated_username)` -> `take_first`.
- `TimelineError::Expired` is returned for unused, revoked, unknown, or
  active-without-account sessions. An empty readable timeline is
  `Ok(Vec::new())`. Validation happens before candidate/post/follow reads,
  including when `limit == 0` or the timeline is empty. Public reads skip
  session and follow loads. Self-follow is not implicit.
- Production behavior was staged as `unimplemented!()` and is now implemented
  in `backend/src/timeline.rs` (see implementation note below).

Delegated tasks (no subagent tool is exposed in this session, so these
assignments were performed directly):

- Add `TimelineSnapshot`, `PostRecord`, `TimelineSource`, selector/entry-point
  signatures, and loader boundary stubs in `backend/src/timeline.rs`; export
  the module from `backend/src/lib.rs`.
- Add focused unit tests with an in-memory snapshot and recording loader plus
  QuickCheck properties for public/authenticated/personal selection and
  bounded order-preserving subsequence behavior.
- Add the matching `TIMELINE SELECTION` section to `backend/ImplProofs.agda`
  with spec-shaped mirrors and no new postulates.
- Deferred to follow-on hydration/HTTP tasks: endpoint tests, hydrated
  summaries, unavailable-entry behavior, and network integration.

Staged verification in the Nix devShell:

- `cargo fmt -- --check`: pass.
- `cargo clippy --all-targets -- -D warnings`: pass.
- `agda ImplProofs.agda`: pass (all timeline-selection proofs type-check with
  no new postulates).
- `cargo test --no-run`: compiles; timeline tests fail at runtime with
  `not implemented` as intended for the implementation stage.

Implementation accepted decisions (this increment):

- `TimelineSnapshot` implements `SessionLookup`/`TimelineReadWorld` purely
  from snapshot data: unknown/mismatched session IDs map to `Unused`,
  `account_at` reports the active owner only when `account_exists` is true,
  and post/follow predicates read only the loaded records/edges.
- `load_public_snapshot` loads newest-first IDs and one batched post-record
  query only; it never calls session, account, or follow loaders.
- `load_authenticated_snapshot` loads the session status once, loads account
  existence only for an `Active` owner, validates with
  `can_have_valid_session` before any candidate read, then loads one batched
  post-record query and one batched follow query for the validated username
  when there are post authors. Candidate IDs and author names are deduplicated
  preserving first-seen order; snapshot `newest_first` preserves duplicates.
- `select_public`, `select_authenticated_global`, `select_personal`, and
  `select_global` delegate to the existing `filter_*`/`take_first` helpers,
  validate authenticated selections explicitly before filtering, and use the
  `ValidSession` username for personal follow filtering. `read_*` entry points
  compose the loader and selectors; `None` optional sessions take the public
  path and `Some(sid)` the authenticated path.
- No changes to visibility/session helper semantics, serialization,
  hydration, persistence, or HTTP layers. Follows remain non-implicit.
- Verified in the Nix devShell: `cargo fmt -- --check`,
  `cargo clippy --all-targets -- -D warnings`, `cargo test` (52 passed), and
  `agda ImplProofs.agda` all pass. Changes remain uncommitted per task
  instruction.

Proof-check resolution (review feedback):

- Removed the non-spec wire-codec theorem `entries-retain-ids-and-order`, its
  QuickCheck property `prop_entries_retain_ids_and_order`, and its codec-only
  helpers (`serialize-entries`, `show-entries`, `entry-id`, `entry-available`,
  plus the test-only `entry_id`/`Arbitrary<TweetEntry>`); wire serialization
  remains covered by the spec-shaped summary/unavailable proofs and unit tests.
- Removed the generic `take-first-returns-prefix-and-bounded` theorem and
  `prop_take_first_returns_prefix_within_bounds`; the spec-facing timeline
  proofs already prove `take` is applied after filtering and that selected IDs
  are bounded order-preserving subsequences.
- Removed the now-unused generic `take-length≤length` helper (nothing
  spec-facing referenced it after the above removal) and the unused `map`
  import; `take-length≤n` remains because the timeline-selection bound proofs
  use it.
- Re-verified in the Nix devShell: `agda ImplProofs.agda`,
  `cargo fmt -- --check`, and `cargo clippy --all-targets -- -D warnings` pass.

## Accepted wire contract — tweet summary serialization

Shared summary/entry payload for hydrated timelines and batch tweet lookup
(accepted decision; do not change without updating `ImplProofs.agda` and tests):

- `TweetSummary` object fields, in serialization order:
  - `id`: decimal JSON string (`TweetId(u64)`, avoiding JavaScript precision loss)
  - `username`: poster name
  - `text`: tweet body
  - `likes`: non-negative count as JSON number (`u64`)
  - `replies`: ordered JSON array of decimal tweet ID strings (`[]` when empty)
- `TweetEntry`:
  - available: the `TweetSummary` object above
  - unavailable: exactly `{"id":"...","unavailable":true}`; same shape for
    missing, deleted, and permission-denied posts so no reason leaks
- JSON is emitted by serde (compact form). Internal state such as visibility,
  status, parent ID, like usernames, and unavailability reasons is never
  serialized. `get-tweet` and timeline response encoding remain unchanged.
- Spec correspondence: field names reuse `Interface.agda`'s tweet response
  fields (`username`, `text`, `likes`, `replies`), and IDs use the existing
  decimal-string `tweet_id` convention. Spec files are unchanged; this shared
  type replaces the pending contract todo for hydrated timeline/batch lookup.

## Session validation helper — contract and implementation

Accepted contract mirrored from `spec/Twitter.agda:58-61, 145-154, 248-281`;
spec files are unchanged:

- `SessionId(u64)` with `new`/`value`; `SessionStatus = Unused | Active(String) |
  Revoked`; `ValidSession<A> { username, account }`.
- `SessionLookup` adapter: `session_status(sid)` returns `Unused` for unknown
  IDs (matching total `World.session-at`); `account_at(username)` returns the
  optional account.
- Decision table for `can_have_valid_session(world, sid)`:
  - `Unused`/missing key -> `None`
  - `Revoked` -> `None`
  - `Active(user)` with `account_at(user) == None` -> `None`
  - `Active(user)` with `account_at(user) == Some(account)` ->
    `Some(ValidSession { username: user, account })`
- `is_valid_session(world, sid, username, account)` is true iff the session
  status is `Active(username)` and `account_at(username) == Some(account)`
  (using `PartialEq` for the account).
- Anonymous requests are handled by callers via `Option<SessionId>` and are not
  conflated with invalid sessions; invalid sessions correspond to `expired`
  and the future HTTP 401 `outdated-login-token` mapping.

Delegated task (implementation stage; production behavior now complete):

- Implemented `SessionId::{new,value}`, `can_have_valid_session`, and
  `is_valid_session` in `backend/src/session.rs` directly over `SessionLookup`.
- `can_have_valid_session` matches `Unused`/`Revoked` to `None` and looks up
  the account only for `Active(username)`, returning `Some(ValidSession)` only
  when `account_at` finds the account.
- `is_valid_session` checks that the session is `Active(username)` and that
  `account_at(username)` equals the supplied account, without cloning the
  account (it compares by reference).
- Kept the helper pure: no Diesel, Rocket, serialization, schema, HTTP, or
  endpoint changes; callers retain `Option<SessionId>` for anonymous requests.
- Documented the `SessionLookup::session_status` contract directly on the trait
  method: unknown IDs must return `SessionStatus::Unused`, matching the total
  `World.session-at` function.
- Added `backend/src/session.rs` type/signature stubs and exported it from
  `src/lib.rs` (previous stage, now implemented).
- Added unit tests covering unknown/unused, revoked, active-without-account,
  active owner without account, active-with-account owner return, exact
  username/account matching, and missing session IDs.
- Added QuickCheck properties aligned one-to-one with `ImplProofs.agda`:
  - `prop_validation_iff_active_and_account` ↔
    `validation-succeeds-iff-active-and-accounted`
  - `prop_success_returns_active_username` ↔
    `successful-result-returns-active-username`
  - `prop_unused_revoked_missing_account_never_validate` ↔
    `unused-revoked-missing-account-never-validate`
  - `prop_can_have_agrees_with_is_valid` ↔
    `can-have-agrees-with-is-valid`
- Added the `SESSION VALIDATION` section to `ImplProofs.agda` with mirrors
  over `World`/`SessionStatus`/`ValidSession`, proving soundness/completeness
  of success from active+account, returned owner fields, rejection of
  unused/revoked/missing-account sessions, and agreement with `is-valid`;
  no postulates were added.
- Added machine-checked bridges to the actual spec decision procedures:
  - `can-have-valid-session-spec-agrees`: mirror `maybe-true` equals
    `dec-true` of spec `Twitter.can-have-valid-session`.
  - `is-valid-session-spec-agrees`: `is-valid-session-mirror` equals
    `dec-true` of spec `Twitter.is-valid-session` for the same account/user.
  - `can-have-exact-matches-agrees-with-mirror-result`: ties
    `can-have-exact-matches` directly to the actual
    `can-have-valid-session-mirror` result rather than only to
    `is-valid-session-mirror`, closing the previous review gap.
- Verified in the Nix dev shell:
  - `cargo fmt --check`: pass
  - `cargo clippy --all-targets -- -D warnings`: pass
  - `agda ImplProofs.agda`: pass
  - `cargo test`: all 20 tests pass (9 tweet-summary plus 7 session unit and
    4 QuickCheck properties).
- Re-verified after adding the doc comment and spec-bridge proofs in the Nix
  dev shell: `cargo fmt --check`, `cargo clippy --all-targets -- -D warnings`,
  `cargo test` (20 passed), and `agda ImplProofs.agda` all pass; `nix run .`
  still runs the packaged binary.
- Accepted decision: implemented the helper without changing the public API,
  tests, spec, or persistence/HTTP layers; added the trait-contract doc
  comment and spec-bridge proofs; the change remains uncommitted per the
  current task instruction.
- Accepted decision: the spec-bridge theorems are proof-only over
  `spec/Twitter.agda` decision procedures and therefore have no executable
  Rust counterpart; the four QuickCheck properties remain aligned one-to-one
  with their named Agda mirror theorems.
- Accepted decision: the Agda agreement proof uses explicit `Dec` elimination
  and a shared `both` helper over `SessionStatus` values so proofs do not rely
  on ill-typed with-abstractions over proof-carrying session results; all
  theorem statements still concern the spec `World` and match the QuickCheck
  properties.

## Done

- Defined `TweetId`, `TweetSummary`, and `TweetEntry` in
  `src/tweet_summary.rs` and exported the module through `src/lib.rs`.
- Added goldens for available summary, empty replies, unavailable entry,
  escaping (quotes, backslashes, controls, newlines, Unicode), and large IDs
  as decimal strings.
- Added QuickCheck properties aligned one-to-one with Agda theorems in
  `ImplProofs.agda`:
  - `prop_summary_roundtrip` ↔ `summary-fields-preserved`
  - `prop_reply_order_and_length_preserved` ↔
    `summary-replies-order-and-length-preserved`
  - `prop_unavailable_entry_only_id_and_marker` ↔
    `unavailable-entry-only-id-and-marker`
  - (`prop_entries_retain_ids_and_order`/`entries-retain-ids-and-order` were
    later removed because the codec claim did not reference the spec.)
- Agda proofs type-check with `agda ImplProofs.agda`; wire decoding is an
  explicit theorem parameter (no new postulates) because `Interface.agda`
  postulates `escape`, `show`, and `_++_` without defining a concrete inverse.
  The mirrored wire model quotes reply IDs as decimal strings
  (`"replies":["7","9"]`) to match the accepted contract, and the reply
  ordering/length theorem uses a reply-list decoder assumption independent of
  the full summary round-trip assumption.
- `DecodedSummary` uses `#[serde(deny_unknown_fields)]` so the round-trip
  property also rejects unexpected extra serialized fields.
- Implemented `Serialize` for `TweetId` (decimal string via `collect_str`,
  no per-ID string allocation), `TweetSummary` (derived serde struct fields),
  and `TweetEntry` (summary object vs ID-only unavailable object via
  `serialize_struct`, no intermediate JSON tree).
- Verified in the Nix dev shell: `cargo fmt --check`,
  `cargo clippy --all-targets -- -D warnings`, `cargo test`, and
  `agda ImplProofs.agda` all pass. Legacy `get-tweet` and timeline encoding
  are unchanged.

## Next

- Integrate `session::can_have_valid_session`/`is_valid_session` with the
  future real `World`/persistence `SessionLookup` implementation and timeline
  read authorization paths.
- Integrate the summary DTOs with the read layer and hydrated timeline /
  batch tweet lookup endpoints; keep unavailable reasons non-disclosing and
  build entries from authorized projections only.
- Add endpoint-level proofs and integration tests (remain with endpoint tasks).
- Define hydrated timeline / batch tweet lookup response contract in
  `spec/Interface.agda` when spec changes are allowed; otherwise keep the
  accepted contract above as the source for endpoint work.

## Visibility and filter helpers — staged contract, tests, proofs, and stubs

Contract recorded from `spec/Twitter.agda:33-39, 166-185, 283-367, 555-583`;
spec files remain unchanged:

- `Visibility = Everyone | FollowersOnly` and `PostStatus = Live | Deleted`.
- `PostView<'a> { author, visibility, status }`; `TimelineReadWorld: SessionLookup`
  adds borrowed `post_at(TweetId) -> Option<PostView<'_>>` and
  `follows(follower, followee) -> bool`. This is the read-adapter boundary; no
  Diesel per-post queries are added.
- Predicates: `can_read_post(world, sid, pid)` requires a valid session, a live
  existing post, and either `Everyone` or `FollowersOnly` with the viewer
  following the author (no implicit self-follow); `is_post_public(world, pid)`
  requires existing + live + `Everyone` independent of sessions/follows;
  `follows_post_author(world, user, pid)` is false for missing posts and
  otherwise `follows(user, author)`. Since these return `bool`, callers that
  must distinguish `expired` from an empty timeline validate the session first;
  this is documented on `can_read_post`.
- Ordered helpers preserve caller order and do not sort, deduplicate, hydrate,
  or separately filter deleted items: `filter_readable`, `filter_public`,
  `filter_followed_authors`, and `take_first(ids, limit)` (prefix truncation).
- Delegation plan: (1) model/predicates/tests, (2) filters/truncation
  properties, (3) `ImplProofs.agda` mirrors and spec bridges. No subagent tool
  is exposed in this session, so those assignments were performed directly.

Staged work (previous stage) and implementation (this stage):

- Contract, trait boundary, helper signatures, 9 unit tests, and 5 QuickCheck
  properties were staged first with `unimplemented!` bodies; production
  behavior is now implemented.
- Implemented `can_read_post`, `is_post_public`, and `follows_post_author`
  in `backend/src/visibility.rs`: session validation runs once, missing/deleted
  posts are rejected before any follow lookup, and follows are queried only
  for live followers-only posts. No implicit self-follow exception is added.
  `filter_readable`, `filter_public`, and `filter_followed_authors` filter
  caller-supplied slices through the predicates while preserving order and
  duplicates; `take_first` returns the exact prefix.
- Added `backend/src/visibility.rs` types, trait contract, helper signatures,
  9 unit tests (missing/deleted/public/private-followed/private-unfollowed/
  self-follow/invalid-unused-revoked-unknown sessions/filter order+duplicates/
  empty filters/take boundaries), and 5 QuickCheck properties.
- Exported `visibility` from `backend/src/lib.rs`.
- Property/proof alignment in `backend/ImplProofs.agda` (no postulates):
  - `prop_can_read_post_iff_valid_live_and_public_or_followed` ↔
    `can-read-post-iff-valid-live-and-readable`
  - `prop_is_post_public_iff_exists_live_public` ↔
    `is-post-public-iff-exists-live-public`
  - `prop_follows_post_author_missing_and_equals_follows` ↔
    `follows-post-author-missing-and-equals-follows`
  - `prop_filters_retain_matching_ids_in_order` ↔
    `filters-retain-matching` (bridges readable/public/followed filters to
    spec `filter (can-read-post ...)`, `filter (is-post-public ...)`, and
    `filterᵇ (follows-post-author ...)`)
  - (`prop_take_first_returns_prefix_within_bounds`/
    `take-first-returns-prefix-and-bounded` were later removed because the
    generic list truncation claim did not reference the spec; timeline
    selection proofs cover the spec-facing `take` behavior.)
- Added spec decision bridges `can-read-post-mirror-spec-agrees`,
  `is-post-public-mirror-spec-agrees`, and
  `follows-post-author-mirror-spec-agrees` using `dec-true`; generalized
  `dec-true`/`filterᵇ-dec-true` over universe levels because `CanReadPost` is
  in `Set₁`.
- Verification after implementation (Nix dev shell): `cargo fmt --check`,
  `cargo clippy --all-targets -- -D warnings`, `cargo test` (34 passed), and
  `agda ImplProofs.agda` all pass. Spec files, persistence, and HTTP code
  remain unchanged; changes are uncommitted per the current task instruction.
