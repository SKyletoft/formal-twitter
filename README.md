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
