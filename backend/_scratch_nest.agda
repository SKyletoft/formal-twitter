module _scratch_nest where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Data.Nat.Properties using (_≟_)
open import Relation.Nullary.Decidable.Core using (yes; no)

-- 3-level nesting: each nested `with` is the body of the LAST branch of its
-- enclosing `with`, written without a trailing `=`.
f : Nat → Nat → Nat → Nat
f a b c
  with a ≟ b
... | yes _ = zero
... | no _
  with b ≟ c
... | no _ = zero
... | yes _
  with a ≟ c
... | no _ = zero
... | yes _ = zero