You are building a rust implementation of the spec described in @spec/Twitter.agda and @spec/Interface.agda. You may not read other files in @spec/.

All tests of functionality of internal functions must have an associated proof in @backend/ImplProofs.agda.
Review all tests and proofs to make sure they align in what they show.
Write your tests with QuickCheck (quickcheck=1, quickcheck_macros=1) over any forall in Agda.

You also need to write integration tests that actually test functionality over the network.

The program needs to be reentrant and be able to start with an existing database.

Non-rust packages are to be installed with nix in @flake.nix and the entire program must be runnable with `nix run`.

Cargo clippy must pass without warnings.
Use cargo fmt before presenting your results.

Commit often, but never push.

