You are building a rust implementation of the spec described in @spec/Twitter.agda and @spec/Interface.agda. You may not read other files in @spec/.

All tests of functionality of internal functions must have an associated proof in @backend/ImplProofs.agda.
Review all tests and proofs to make sure they align in what they show.
Write your tests with QuickCheck (quickcheck=1, quickcheck_macros=1) over any forall in Agda.
Spend extra effort on designing any Arbitrary impl. Use more than 100 runs of each property.

You also need to write integration tests that actually test functionality over the network.

You also need to write performance tests and optimise your solution.

The program needs to be reentrant and be able to start with an existing database.

You can't keep the entire world state in RAM, but you can cache data as long as it's evicted after a while. Stale data within TTL is ok. Reads and writes should be batched as long as you don't destroy latency.
Everything must be written to the database before it's served.

Agda tokens should be represented with u128. CreateNew should be cryptographically secure pseudo-rng, not just increment last.

Non-rust packages are to be installed with nix in @flake.nix and the entire program must be runnable with `nix run`.

Cargo clippy must pass without warnings.
Use cargo fmt before presenting your results.

Commit often. Every small feature is a commit. Never push. Credit yourself (maki@modelname) as a co-author.
