# Formal-twitter

An experiment in formal methods and vibe coding. The idea is to write
a formal spec, describing a twitter clone, in agda and then letting
agents write an implementation fully autonomously.

The spec is in `spec/Twitter.agda` (model and transitions) and
`spec/Interface.agda` (HTTP interface); the Rust implementation is in
`backend/`.

## Running

```sh
nix run
```

serves on port 8000 with the database at `./twitter.db`. Override with
`--db PATH` / `--port N` or the `TWITTER_DB` / `ROCKET_PORT` environment
variables. The program is reentrant: starting it against an existing database
loads the persisted world.

## Caching

The world lives in RAM, but derived read results (post views, timelines) are
cached in `backend/src/cache.rs` so repeated reads are served without being
recomputed. The cache is bounded two ways: by count (`CACHE_MAX_ENTRIES`,
oldest-inserted entries evicted first — FIFO) and by age (`CACHE_TTL_MS`
milliseconds per entry). Writes are write-through: the changed rows are
written to the database in one transaction *before* the response is served,
and every committed mutation clears the cache, so a cached view can never
outlive the state it was computed from. `GET /api/cache-stats` reports the
cache's size, hit/miss counters and bounds. The mechanics (lookup, expiry,
count bound, FIFO eviction) are proved in `backend/ImplProofs.agda` section 14
and mirrored by QuickCheck properties in `backend/tests/properties.rs`.

## Tests and proofs

```sh
cd backend
cargo test                                  # unit, QuickCheck property and network integration tests
cargo clippy --all-targets -- -D warnings    # must pass without warnings
cargo fmt --check
agda ImplProofs.agda                         # proofs backing the QuickCheck properties
```

`backend/tests/properties.rs` mirrors the theorems in `backend/ImplProofs.agda`
— every property test names its theorem in a comment — and
`backend/tests/integration.rs` spawns the server binary and exercises the HTTP
API over TCP, including reentrant startup from an existing database.
