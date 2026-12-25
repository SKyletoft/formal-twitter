# Tasks

- [ ] flake.nix with devShell and `nix run` entrypoint
- [ ] Diesel schema and migrations for the spec's entities
- [ ] Reentrant startup that opens or initializes the persistent SQLite DB
- [ ] Implement core model logic: users, signup/login/logout with session tokens, tweets, replies, likes, follows, persisted in SQLite
- [ ] Implement Rocket HTTP endpoints matching `spec/Interface.agda` request/response format for all 13 actions
- [ ] Write unit tests and QuickCheck property tests covering every `forall` in the spec
- [ ] Write network integration tests against a running server
- [ ] Add matching proofs in `backend/ImplProofs.agda`; pass Agda typecheck without postulates, `cargo fmt`, and `cargo clippy --all-targets -- -D warnings`
- [ ] Implement the frontend.
- [ ] Cargo project with Diesel/Rocket/SQLite/quickcheck dependencies
