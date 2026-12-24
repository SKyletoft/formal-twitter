module _scratch_wtest where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Sigma using (_,_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_)
open import Data.Nat.Properties using (_≟_)
open import Data.Product using (proj₁; proj₂; ∃-syntax; _×_; Σ)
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
  tc-auth : Nat → Nat → TCommand

t-step : TStore → TCommand → TStore × Nat
t-step S (tc-auth u pw)
  with accs-lookup (ts-accs S) u
... | nothing = (S , zero)
... | just stored
  with stored ≟ pw
... | no _ = (S , zero)
... | yes _ = (tstore (ts-accs S) ((ts-nsid S , u , false) ∷ ts-sess S) (suc (ts-nsid S)) , suc zero)

wf-valid-sessions : TStore → Set
wf-valid-sessions S =
  ∀ {sid u} → t-session-at S sid ≡ active u → ∃[ acc ] t-account-at S u ≡ just acc

-- Helper: success-store preservation, given the account equation as a premise.
wf-login-succ-eq :
  ∀ S u st →
  accs-lookup (ts-accs S) u ≡ just st →
  wf-valid-sessions S →
  wf-valid-sessions
    (tstore (ts-accs S) ((ts-nsid S , u , false) ∷ ts-sess S) (suc (ts-nsid S)))
wf-login-succ-eq S u st h hvs {sid} {u′} hsess
  with ts-nsid S ≟ sid
... | no _ = hvs hsess
... | yes _
  with hsess
... | refl = (st , h)

-- Typed inspect helper (untyped ∃ binder, as used elsewhere in the repo).
wf-inspect : ∀ {a} {A : Set a} (x : A) → ∃[ y ] (y ≡ x)
wf-inspect x = x , refl

-- Step equation for the no-account case (equation as premise, repo idiom).
tstep-no :
  ∀ S u pw → accs-lookup (ts-accs S) u ≡ nothing →
  t-step S (tc-auth u pw) ≡ (S , zero)
tstep-no S u pw h
  with accs-lookup (ts-accs S) u | h
... | nothing | refl = refl

-- Step equations (equation as premise, repo idiom): wrong password and
-- successful login.  The impossible `nothing` branch is omitted, as in
-- ImplProofs' `t-login-success` / `t-login-failed`.
tstep-failed :
  ∀ S u pw st → accs-lookup (ts-accs S) u ≡ just st → st ≢ pw →
  t-step S (tc-auth u pw) ≡ (S , zero)
tstep-failed S u pw st h hne
  with accs-lookup (ts-accs S) u | h
... | just st' | refl
  with st' ≟ pw
... | yes p = ⊥-elim (hne p)
... | no _ = refl

tstep-succ :
  ∀ S u pw st → accs-lookup (ts-accs S) u ≡ just st → st ≡ pw →
  t-step S (tc-auth u pw) ≡
  (tstore (ts-accs S) ((ts-nsid S , u , false) ∷ ts-sess S) (suc (ts-nsid S)) , suc zero)
tstep-succ S u pw st h heq
  with accs-lookup (ts-accs S) u | h
... | just st' | refl
  with st' ≟ pw
... | yes _ = refl
... | no np = ⊥-elim (np heq)

-- Equation-free login preservation: the account equation is recovered via
-- `wf-inspect` (the scrutinee does not refine the goal), and the two
-- step-equation lemmas transport the invariant through `subst`.
wf-login-just :
  ∀ S u pw st →
  accs-lookup (ts-accs S) u ≡ just st →
  wf-valid-sessions S →
  wf-valid-sessions (proj₁ (t-step S (tc-auth u pw)))
wf-login-just S u pw st h hvs
  with st ≟ pw
... | no np =
  subst (λ p → wf-valid-sessions (proj₁ p)) (sym (tstep-failed S u pw st h np)) hvs
... | yes p =
  subst (λ p → wf-valid-sessions (proj₁ p)) (sym (tstep-succ S u pw st h p))
        (wf-login-succ-eq S u st h hvs)

wf-login-valid-sessions :
  ∀ S u pw →
  wf-valid-sessions S →
  wf-valid-sessions (proj₁ (t-step S (tc-auth u pw)))
wf-login-valid-sessions S u pw hvs
  with wf-inspect (accs-lookup (ts-accs S) u)
... | (nothing , eq) =
  subst (λ p → wf-valid-sessions (proj₁ p)) (sym (tstep-no S u pw (sym eq))) hvs
... | (just st , eq) =
  wf-login-just S u pw st (sym eq) hvs