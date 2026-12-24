module _scratch_min where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Sigma using (_,_)
open import Data.List using (List; []; _∷_)
open import Data.Nat.Properties using (_≟_)
open import Data.Product using (∃-syntax; _×_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; subst; trans; _≢_)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)
open import Data.Empty using (⊥; ⊥-elim)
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

wf-valid-sessions : TStore → Set
wf-valid-sessions S =
  ∀ {sid u} → t-session-at S sid ≡ active u → ∃[ acc ] t-account-at S u ≡ just acc

-- Test 1 (goal refinement, head): does `with nsid ≟ nsid` refine the goal's
-- buried decision so the head row reduces to `active u`?  The `no` branch is
-- contradictory (`nsid ≢ nsid`).
wf-sess-at-head :
  ∀ S u →
  t-session-at (tstore (ts-accs S) ((ts-nsid S , u , false) ∷ ts-sess S)
                (suc (ts-nsid S))) (ts-nsid S) ≡ active u
wf-sess-at-head S u
  with ts-nsid S ≟ ts-nsid S
... | yes _ = refl
... | no f = ⊥-elim (f refl)

-- Test 2 (goal refinement, tail): for `sid ≢ nsid`, the lookup skips the head
-- and agrees with the tail store `S`.
wf-sess-at-cons-no :
  ∀ S u sid →
  ts-nsid S ≢ sid →
  t-session-at (tstore (ts-accs S) ((ts-nsid S , u , false) ∷ ts-sess S)
                (suc (ts-nsid S))) sid ≡ t-session-at S sid
wf-sess-at-cons-no S u sid ne
  with ts-nsid S ≟ sid
... | yes p = ⊥-elim (ne p)
... | no _ = refl

-- Injectivity of the `active` constructor.
active-inj : ∀ {u u′ : Nat} → active u ≡ active u′ → u ≡ u′
active-inj refl = refl

-- Success-store preservation, with the account equation as a premise.  Split
-- on `ts-nsid S ≟ sid`: the tail case rewrites the session equation with
-- `wf-sess-at-cons-no` and reuses `hvs`; the head case identifies `u′ = u`
-- through `wf-sess-at-head` and supplies the fresh account `st`.
wf-login-succ-eq :
  ∀ S u st →
  accs-lookup (ts-accs S) u ≡ just st →
  wf-valid-sessions S →
  wf-valid-sessions
    (tstore (ts-accs S) ((ts-nsid S , u , false) ∷ ts-sess S) (suc (ts-nsid S)))
wf-login-succ-eq S u st h hvs {sid} {u′} hsess
  with ts-nsid S ≟ sid
... | no ne = hvs hsess
... | yes eq =
  subst (λ w → ∃[ acc ] t-account-at
           (tstore (ts-accs S) ((ts-nsid S , u , false) ∷ ts-sess S)
             (suc (ts-nsid S))) w ≡ just acc)
        (active-inj hsess)
        (st , h)