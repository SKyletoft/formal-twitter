# Tasks

- [ ] Users: SQLite schema, model, CRUD, and unit tests
- [ ] Signup/login/logout with session tokens and password hashing, plus tests
- [ ] Tweets: create/delete/list timeline, plus tests
- [ ] Replies: link tweets to parents, list replies, plus tests
- [ ] Likes: follow/like/unlike models and queries, plus tests
- [ ] Follows: follow/unfollow models, follower/following queries, plus tests
- [ ] Session middleware and Rocket route wiring for all endpoints
- [ ] Integration tests over HTTP for signup, login, tweets, replies, likes, follows
- [ ] Implement Rocket HTTP endpoints matching `spec/Interface.agda` request/response format for all 13 actions
- [ ] Write unit tests and QuickCheck property tests covering every `forall` in the spec
- [ ] Write network integration tests against a running server
- [ ] Add matching proofs in `backend/ImplProofs.agda`; pass Agda typecheck without postulates, `cargo fmt`, and `cargo clippy --all-targets -- -D warnings`
- [ ] Implement the frontend.
- [ ] Cargo project with Diesel/Rocket/SQLite/quickcheck dependencies
- [ ] flake.nix with devShell and `nix run` entrypoint
- [ ] Reentrant startup that opens or initializes the persistent SQLite DB
- [x] Diesel schema and migrations for the spec's entities
