# Formal-twitter

An experiment in formal methods and vibe coding. The idea is to write
a formal spec, describing a twitter clone, in agda and then letting
agents write an implementation fully autonomously.

## Running

`nix run` serves the API and both frontends on <http://127.0.0.1:8000>. State is
kept in SQLite and picked up again on the next start.

| Variable                         | Default             | Meaning                                        |
| -------------------------------- | ------------------- | ---------------------------------------------- |
| `FORMAL_TWITTER_DB`              | `formal-twitter.db` | Path of the database                           |
| `FORMAL_TWITTER_SESSION_TIMEOUT` | `86400`             | Seconds between revoking all sessions at once  |
| `ROCKET_ADDRESS`, `ROCKET_PORT`  | `127.0.0.1`, `8000` | Where to listen                                |

## Checking

- `cargo test` in `backend/` runs the unit tests, each of which samples the
  theorem of the same name in `backend/ImplProofs.agda`, and the network tests.
- `nix flake check` typechecks the proofs.
