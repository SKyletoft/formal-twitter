# todo.md — formal-twitter backend

## Done

- Store, wire format, server and frontends; `run-refines` proves the model of
  the store against `Step`, for every command.
- Unit tests named after their theorems, network tests, `nix run`.

## Next

- `Outcome.changed` speaks of any world that the resulting tables represent. It
  is not yet proven that there always is one, i.e. that the invariants in
  `World` are preserved. The database keeps them through keys and constraints.
- Passwords are stored as is, since `Account.password` in the spec is the
  password itself. Hashing them needs a decision on how to model that.
