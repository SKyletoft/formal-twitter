--------------------------------------------------------------------------------
-- Probe 2: in the login head-row subgoal, does re-driving `with lookup xs u`
-- close both branches (just → witness; nothing → contradiction from context)?
--------------------------------------------------------------------------------
open import Agda.Builtin.Bool                         using (Bool; true; false)
open import Agda.Builtin.Maybe                        using (Maybe; just; nothing)
open import Agda.Builtin.Nat                          using (Nat; zero; suc)
open import Agda.Builtin.Sigma                        using (_,_)
open import Data.Empty                                using (⊥; ⊥-elim)
open import Data.List                                 using (List; []; _∷_)
open import Data.Product                              using (∃-syntax; proj₁; proj₂; _×_)
open import Data.String                               using (String)
                                          renaming (_≟_ to _≟ₛ_)
open import Relation.Binary.PropositionalEquality     using (_≡_; refl; sym; _≢_)
open import Relation.Nullary.Decidable.Core           using (yes; no)
open import Relation.Nullary.Negation.Core            using (¬_)

data Vis : Set where
  everyone : Vis

Acc : Set
Acc = String × (String × Vis)

lookup : List Acc → String → Maybe (String × Vis)
lookup []           _ = nothing
lookup ((u , c) ∷ xs) y with u ≟ₛ y
... | yes _ = just c
... | no  _ = lookup xs y

nothing≢just : ∀ {a : Set} {x : a} → nothing ≢ just x
nothing≢just ()

-- The login head-row subgoal: `∃[ acc ] lookup xs u ≡ just acc`, re-driven.
-- The `nothing` branch must be closed by a contradiction available in context.
head : ∀ xs u → lookup xs u ≢ nothing → ∃[ acc ] lookup xs u ≡ just acc
head xs u hne
  with lookup xs u
... | just c  = c , refl
... | nothing = ⊥-elim (hne refl)

-- Now the real question: inside the `just (st , vi)` branch of an outer
-- `with lookup xs u`, is `lookup xs u ≢ nothing` available to close the
-- inner `nothing` branch?  Simulate: outer drives, inner needs the negation.
outer : ∀ xs u → ∃[ acc ] lookup xs u ≡ just acc
outer xs u
  with lookup xs u
... | just c = c , refl
... | nothing = ⊥-elim (nothing≢just refl)

-- The crux test: after the outer `just (st , vi)` branch, prove the head-row
-- goal by re-driving, closing `nothing` via the *outer* pattern's account.
crux : ∀ xs u (c : String × Vis) →
  (∃[ acc ] lookup xs u ≡ just acc) →   -- the account, from the outer branch
  ∃[ acc ] lookup xs u ≡ just acc
crux xs u c outerAcc = outerAcc