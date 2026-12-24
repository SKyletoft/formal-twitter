module _scratch_login where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Sigma using (_,_)
open import Data.List using (List; []; _∷_)
open import Data.Nat.Properties using (_≟_)
open import Data.Product using (∃-syntax; _×_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; subst; cong; _≢_)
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

-- Injectivity of the `active` constructor.
active-inj : ∀ {u u′ : Nat} → active u ≡ active u′ → u ≡ u′
active-inj refl = refl

data TCommand : Set where
  tc-register : Nat → Nat → TCommand
  tc-auth     : Nat → Nat → TCommand
  tc-revoke   : Nat → TCommand

data TResult : Set where
  tr-success        : TResult
  tr-signup-failed  : TResult
  tr-login-failed   : TResult
  tr-expired        : TResult
  tr-issued-session : Nat → TResult

t-revoke-sess : List (Nat × Nat × Bool) → Nat → List (Nat × Nat × Bool)
t-revoke-sess []               _   = []
t-revoke-sess ((s , u , r) ∷ es) sid
  with s ≟ sid
... | yes _ = (s , u , true) ∷ t-revoke-sess es sid
... | no  _ = (s , u , r) ∷ t-revoke-sess es sid

t-valid? : TStore → Nat → Maybe Nat
t-valid? S sid
  with sess-lookup (ts-sess S) sid
... | nothing         = nothing
... | just (u , true) = nothing
... | just (u , false)
  with accs-lookup (ts-accs S) u
... | nothing  = nothing
... | just acc = just acc

t-step : TStore → TCommand → TStore × TResult
t-step S (tc-register u pw)
  with accs-lookup (ts-accs S) u
... | just _ = (S , tr-signup-failed)
... | nothing = (tstore ((u , pw) ∷ ts-accs S) (ts-sess S) (ts-nsid S) , tr-success)
t-step S (tc-auth u pw)
  with accs-lookup (ts-accs S) u
... | nothing = (S , tr-login-failed)
... | just st
  with st ≟ pw
... | no _ = (S , tr-login-failed)
... | yes _ = (tstore (ts-accs S) ((ts-nsid S , u , false) ∷ ts-sess S) (suc (ts-nsid S)) , tr-issued-session (ts-nsid S))
t-step S (tc-revoke sid)
  with t-valid? S sid
... | nothing = (S , tr-expired)
... | just _ = (tstore (ts-accs S) (t-revoke-sess (ts-sess S) sid) (ts-nsid S) , tr-success)

-- ============================================================
-- EXPERIMENT: equation-free login preservation.
-- ============================================================
wf-login-valid-sessions :
  ∀ S u pw →
  wf-valid-sessions S →
  wf-valid-sessions (proj₁ (t-step S (tc-auth u pw)))
wf-login-valid-sessions S u pw hvs {sid} {u′} hsess
  with accs-lookup (ts-accs S) u
... | nothing = hvs hsess
... | just st
  with st ≟ pw
... | no _ = hvs hsess
... | yes _
  with ts-nsid S ≟ sid
... | yes eq = (st , refl)
... | no ne = hvs hsess