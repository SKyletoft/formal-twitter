open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Nat using (Nat)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans)
open import Relation.Nullary.Decidable.Core using (yes; no)
open import Relation.Nullary.Negation.Core using (¬_)

module _scratch_with where

postulate nothing≢just : ∀ {a b} {A : Set a} {B : A → Set b} {x} → nothing ≡ just x → ⊥

-- Test 1: partial with chain driven by an equation hypothesis
test1 : ∀ (m : Maybe Nat) → m ≡ just 3 → Nat
test1 m h
  with m | h
... | just x | refl = x

-- Test 2: partial chain where the written branch is forced by the hypothesis
test2 : ∀ (m : Maybe Nat) → m ≡ nothing → Nat
test2 m h
  with m | h
... | nothing | refl = 0

-- Test 3: nested chain, outer branch completed by inner with's rhs
test3 : ∀ (m : Maybe Nat) (n : Maybe Nat) → m ≡ just 1 → n ≡ just 2 → Nat
test3 m n h h'
  with m | h
... | just x | refl
  with n | h'
... | just y | refl = x