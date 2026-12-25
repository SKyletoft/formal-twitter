# Tasks

## Backend

- [ ] Implement the Rust domain model and `World` invariants matching `spec/Twitter.agda`, with Diesel/SQLite schema, migrations, and persistent reentrant startup from an existing database
- [ ] Implement account transitions: signup with duplicate-username rejection, login with credential validation and session issuance, logout, and session timeout semantics
- [ ] Implement tweet lifecycle transitions: post and reply publishing with reply visibility inheritance and newest-first ordering, deletion with author checks and deleted-post tombstones, and reading with public/followers-only visibility and live/deleted status checks
- [ ] Implement likes, unlikes, follows, and unfollows with permission checks, duplicate-free like lists, and relationship updates
- [ ] Implement public, authenticated-global, and personal timelines with filtering-before-truncation and newest-first order, plus auth-dependent availability, default selection, dispatch to the timeline read functions, and explicit rejection of unavailable or unauthenticated selections; cover with unit/property tests and aligned `ImplProofs.agda` proofs
- [ ] Verify and complete request/response encoding and all `Action`/`Command`/`Result` mappings from `spec/Interface.agda`; document a spec-derived request-field reference table for every endpoint and add unit tests asserting parsed fields, ordering, and framing match the spec
- [ ] Wire all API endpoints into the Rocket server and serve the static frontend
- [ ] Add optional timeline hydration on the backend: response serialization with an optional `tweets` map, `hydrate` support on timeline endpoints, and a batch tweet lookup endpoint, with tests and aligned `ImplProofs.agda` proofs
- [ ] Configure `nix run` for the backend and frontend and verify flake packaging

## Frontend

- [ ] Update the frontend to use the POST endpoints and response behavior defined in `spec/Interface.agda`
- [ ] Add an auth-aware frontend timeline selector for public, authenticated-global, and private timelines; wire timeline fetching with auth enforcement; reset or fall back on login, logout, and session expiry; add tests for auth-dependent selection and defaults
- [ ] Update frontend timeline and reply rendering to consume hydrated tweet data instead of per-ID get-tweet requests, cache rendered tweet data across re-renders and reply expansion, replace `parseResponse`'s quote substitution and regex fallback with proper JSON parsing, and add integration tests verifying no N+1 get-tweet requests and correct handling of unavailable tweets
- [ ] Add automated performance benchmarks and repeated-request timing for timeline endpoints and frontend hydration under the Nix devShell

## Tests and proofs

- [ ] Add valid and malformed request-shape unit and QuickCheck tests for `POST /api/post-tweet` covering malformed method, route, and line-count cases; valid token, text, and line-ending shapes; malformed framing, UTF-8, token, and text cases; and encode/decode round-trips, with aligned `ImplProofs.agda` proofs
- [ ] Add valid and malformed request-shape unit tests with aligned `ImplProofs.agda` proofs for `POST /api/post-reply`, `POST /api/delete-tweet`, `POST /api/like-tweet`, and `POST /api/unlike-tweet`
- [ ] Add valid and malformed request-shape unit tests with aligned `ImplProofs.agda` proofs for `POST /api/follow-user`, `POST /api/unfollow-user`, `POST /api/get-tweet`, `POST /api/global-timeline`, and `POST /api/private-timeline`
- [ ] Add valid and malformed request-shape unit tests with aligned `ImplProofs.agda` proofs for `POST /api/login`, `POST /api/signup`, and `POST /api/logout`
- [ ] Add encode/decode round-trip unit tests, QuickCheck properties, and aligned `ImplProofs.agda` proofs for every request shape and for tweet summary JSON rendering/parsing, covering canonical wire forms, boundary token and text shapes, framing variants, and rejection of malformed payloads
- [ ] Add validation-order and failure-precedence tests, exact error-response mapping tests, and `Interface` `from-input`/`to-request`/`to-output` mapping tests with aligned `ImplProofs.agda` proofs
- [ ] Complete request decoder and validator coverage with aligned `ImplProofs.agda` proofs: UTF-8 handling, LF/CRLF/mixed line endings, empty bodies and exact line counts, method/path matching, malformed branches, token/limit/tweet-id parsing (valid values, leading zeros, overflow, bounds), and single-line text constraints; audit existing unit, property, and integration tests for uncovered valid-body and malformed-shape cases and close every gap
- [ ] Audit `spec/Interface.agda` `to-request` route paths and trailing-slash behavior against backend route matching; align routes and add unit/property tests and proofs for wrong paths, trailing slashes, case variants, query strings, duplicate slashes, and missing leading slashes, raising `SPEC_FIX` if the spec is silent
- [ ] Audit every `forall` in `spec/Twitter.agda`: map each to its implementing function, QuickCheck property test, and `ImplProofs.agda` theorem; add missing tests and proofs for internal functions, fix divergent assertions, remove unrelated or redundant proofs, audit auth/session, validation, visibility, and timeline modules for uncovered branches, and keep `ImplProofs.agda` typechecking without postulates
- [ ] Add network integration tests under `backend/tests` covering all API endpoints over HTTP: valid and malformed requests, malformed method/route/line-count/UTF-8/framing cases, auth and session flows, timeline selection and hydration, and error responses

## Completed

- [x] Define and implement backend tweet summary serialization
- [x] Implement session validation helper
- [x] Implement visibility and filter helpers for timeline reads
- [x] Wire session validation and visibility helpers into timeline read paths
- [x] Specify timeline selection request fields, parameters, and semantics
- [x] Define validation rules and errors for post, reply, and delete requests
- [x] Define validation rules and errors for like, unlike, follow, and unfollow requests
- [x] Define validation rules and errors for tweet reads and timeline requests
- [x] Consolidate all request validation rules into a complete error-response contract
- [x] Validate signup, login, and logout request fields and errors
- [x] Validate like, unlike, follow, and unfollow request fields and errors
- [x] Validate limit bounds
- [x] Map malformed and semantic validation failures to explicit error responses
- [x] Add decoder unit/property tests for empty bodies and exact line counts
- [x] Add tweet ID parsing tests for valid values, leading zeros, overflow, and bounds
- [x] Add matching Agda proofs for token parsing properties
- [x] Identify all Rust test modules in `backend/src` and `backend/tests` that touch request decoding
- [x] Search unit tests under backend/src for POST /api/post-tweet request decode coverage
- [x] Enumerate all valid `Action` request shapes and fields from `spec/Interface.agda` and `spec/Twitter.agda`, grouped by endpoint
- [x] Locate backend/src/request_validation.rs
