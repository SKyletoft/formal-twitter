module _scratch_signup where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Sigma using (_,_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_)
open import Data.Nat.Properties using (_≟_)
open import Data.Product using (proj₁; proj₂; ∃-syntax; _×_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; subst; cong)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)
open import Relation.Nullary.Negation.Core using (¬_)

data SessionStatus : Set where
  unused  : SessionStatus
  active  : (u : Nat) → SessionStatus
  revoked : SessionStatus

accs-lookup : List (Nat × Nat) → Nat → Maybe Nat
accs-lookup []            _ = nothing
accs-lookup ((u , c) ∷ xs) y with u ≟ y
... | yes _ = just c
... | no  _ = accs-lookup xs y

sess-lookup : List (Nat × Nat × Bool) → Nat → Maybe (Nat × Bool)
sess-lookup []             _ = nothing
sess-lookup ((s , u , r) ∷ es) k with s ≟ k
... | yes _ = just (u , r)
... | no  _ = sess-lookup es k

record TStore : Set where
  constructor tstore
  field
    ts-accs : List (Nat × Nat)
    ts-sess : List (Nat × Nat × Bool)
    ts-nsid : Nat

open TStore

t-account-at : TStore → Nat → Maybe Nat
t-account-at S u = accs-lookup (ts-accs S) u

t-session-at : TStore → Nat → SessionStatus
t-session-at S sid
  with sess-lookup (ts-sess S) sid
... | just (u , false) = active u
... | just (u , true)  = revoked
... | nothing          = unused

data TCommand : Set where
  tc-register : Nat → Nat → TCommand

t-step : TStore → TCommand → TStore × Nat
t-step S (tc-register u pw)
  with accs-lookup (ts-accs S) u
... | just _ = (S , zero)
... | nothing = (tstore ((u , pw) ∷ ts-accs S) (ts-sess S) (ts-nsid S) , suc zero)

wf-valid-sessions : TStore → Set
wf-valid-sessions S =
  ∀ {sid u} → t-session-at S sid ≡ active u → ∃[ acc ] t-account-at S u ≡ just acc

wf-accs-head-self :
  ∀ (c : Nat) (xs : List (Nat × Nat)) (u : Nat) →
  accs-lookup ((u , c) ∷ xs) u ≡ just c
wf-accs-head-self c xs u
  with u ≟ u
... | yes _ = refl
... | no ne = ⊥-elim (ne refl)

t-accs-lookup-cons-no :
  ∀ (c : Nat) (xs : List (Nat × Nat)) (u u' : Nat) →
  u ≢ u' →
  accs-lookup ((u , c) ∷ xs) u' ≡ accs-lookup xs u'
t-accs-lookup-cons-no c xs u u' ne
  with u ≟ u'
... | yes eq = ⊥-elim (ne eq)
... | no _ = refl

wf-signup-new :
  ∀ S u pw →
  wf-valid-sessions S →
  wf-valid-sessions (tstore ((u , pw) ∷ ts-accs S) (ts-sess S) (ts-nsid S))
wf-signup-new S u pw hvs {sid} {u′} hsess
  with u′ ≟ u
... | yes eq =
  pw , subst (λ w → accs-lookup ((u , pw) ∷ ts-accs S) w ≡ just pw)
         (sym eq) (wf-accs-head-self pw (ts-accs S) u)
... | no ne =
  let (acc , hacc) = hvs hsess
  in (acc , trans (t-accs-lookup-cons-no pw (ts-accs S) u u′ (λ p → ne (sym p))) hacc)

wf-signup-valid-sessions :
  ∀ S u pw →
  wf-valid-sessions S →
  wf-valid-sessions (proj₁ (t-step S (tc-register u pw)))
wf-signup-valid-sessions S u pw hvs
  with accs-lookup (ts-accs S) u
... | just _ = hvs
... | nothing = wf-signup-new S u pw hvs