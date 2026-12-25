# todo.md — formal-twitter backend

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

## Session validation helper — contract and stub task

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

Delegated task (tests and proofs stage; production behavior deliberately left
unimplemented):

- Added `backend/src/session.rs` type/signature stubs with `unimplemented!()`
  and exported it from `src/lib.rs`.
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
- Verified in the Nix dev shell:
  - `cargo fmt --check`: pass
  - `cargo clippy --all-targets -- -D warnings`: pass
  - `agda ImplProofs.agda`: pass
  - `cargo test`: 9 existing tweet-summary tests pass; all 11 new session
    tests fail with `not implemented` panics from the deliberate production
    stubs, ready for the implementation stage.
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
  - `prop_entries_retain_ids_and_order` ↔ `entries-retain-ids-and-order`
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

- Implement the stubbed session validation helpers and `SessionId::{new,value}`
  in `src/session.rs` so the 11 session unit/QuickCheck tests pass while
  keeping the Agda proofs aligned.
- Integrate the summary DTOs with the read layer and hydrated timeline /
  batch tweet lookup endpoints; keep unavailable reasons non-disclosing and
  build entries from authorized projections only.
- Add endpoint-level proofs and integration tests (remain with endpoint tasks).
- Define hydrated timeline / batch tweet lookup response contract in
  `spec/Interface.agda` when spec changes are allowed; otherwise keep the
  accepted contract above as the source for endpoint work.
