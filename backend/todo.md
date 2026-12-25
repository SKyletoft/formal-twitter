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
  explicit assumption because `Interface.agda` postulates `escape`, `show`,
  and `_++_` without defining their concrete inverse.
- Serialize implementations are intentionally stubbed with `todo!()`; the
  tests compile and fail against the stubs pending implementation.

## Next

- Implement `Serialize` for `TweetId` (decimal string via `collect_str`),
  `TweetSummary` (serde struct fields), and `TweetEntry` (summary object vs
  ID-only unavailable object) to make the serialization tests pass.
- Integrate the summary DTOs with the read layer and hydrated timeline /
  batch tweet lookup endpoints; keep unavailable reasons non-disclosing.
- Add endpoint-level proofs and integration tests.
- Define hydrated timeline / batch tweet lookup response contract in
  `spec/Interface.agda` when spec changes are allowed; otherwise keep the
  accepted contract above as the source for endpoint work.
