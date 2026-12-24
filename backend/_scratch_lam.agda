module _scratch_lam where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Data.Nat using (Nat; zero; suc)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat.Properties using (_≟_)

-- v8: lambda-with INSIDE a top-level `with` branch (the signup-lemma context).
v8 : ∀ (nsid sid : Nat) → Maybe Nat
v8 nsid sid
  with nsid ≟ sid
... | yes _ =
  λ (y : Nat) →
  with nsid ≟ zero
  ... | yes _ = just zero
  ... | no  _ = nothing
... | no  _ = nothing

-- v9: same, but lambda-with as the ENTIRE branch body via `where`-free nesting.
v9 : ∀ (b : Bool) → Nat → Maybe Nat
v9 b y
  with b
... | true =
  λ z →
  with y ≟ zero
  ... | yes _ = just zero
  ... | no  _ = nothing
... | false = nothing