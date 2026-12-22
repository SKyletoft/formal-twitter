# Working agreement

This repository is a Rust implementation of the formal Twitter specification in `spec/`. The spec is the source of truth.

## Boundaries

- Read only `spec/Twitter.agda` and `spec/Interface.agda` under `spec/`. Never modify any file under `spec/`.
- The root `todo.md` is the loop's queue. Do not edit it, and do not use `backend/todo.md` for coordination.
- Do not commit, merge, or switch branches. The loop commits and merges accepted work.
- Work only within the assigned worktree and task.

## Implementation

- Implement the backend in Rust using Diesel, Rocket, and SQLite. Keep dependencies conservative.
- The program must be reentrant and must be able to start from an existing database.
- The production database must be persistent. In-memory caching is allowed, but persist before serving.
- Put non-Rust packages in `flake.nix`; the whole program must be runnable with `nix run`.
- Use the Nix devShell for commands. Run `cargo fmt`; `cargo clippy --all-targets -- -D warnings` must pass.
- Consider performance; both correctness and performance are graded.

## Tests and proofs

- Every unit test of internal functionality must have a matching proof in `backend/ImplProofs.agda`. Make sure proofs and property tests check the same thing, and remove proofs unrelated to the spec or useless.
- Write unit tests and QuickCheck property tests (`quickcheck = 1`, `quickcheck_macros = 1`). Cover every `forall` in the Agda spec with a property test. Every property must have a matching proof.
- Write integration tests that exercise the functionality over the network.
- Run the Agda typecheck without postulates, all tests, and clippy in the Nix devShell.

## Loop phases

- When asked to write tests and proofs, do not implement production code.
- When asked to implement, keep the tests and proofs aligned and passing.
- If a required property cannot be proved, start your reply with `SPEC_FIX` and explain the problem and the spec fix needed.

## Documentation

You may fetch documentation from docs.rust-lang.org, docs.rs, rocket.rs, and diesel.rs. After compiling dependencies, `cargo doc` provides local docs.
