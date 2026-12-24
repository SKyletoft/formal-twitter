module _scratch_logout where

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

-- 8.4 The revoke flip.
t-revoke-sess : List (Nat × Nat × Bool) → Nat → List (Nat × Nat × Bool)
t-revoke-sess []               _   = []
t-revoke-sess ((s , u , r) ∷ es) sid
  with s ≟ sid
... | yes _ = (s , u , true) ∷ t-revoke-sess es sid
... | no  _ = (s , u , r) ∷ t-revoke-sess es sid

wf-revoke-flag : Maybe (Nat × Bool) → Maybe (Nat × Bool)
wf-revoke-flag nothing        = nothing
wf-revoke-flag (just (u , _)) = just (u , true)

wf-status : Maybe (Nat × Bool) → SessionStatus
wf-status nothing           = unused
wf-status (just (u , false)) = active u
wf-status (just (u , true))  = revoked

-- Single-stage `sess-lookup` on a cons head: the decision is the head's own,
-- so one `with` drives it (no nested reduction to expose a second decision).
wf-sess-lookup-cons-yes :
  ∀ (s k u : Nat) (r : Bool) (xs : List (Nat × Nat × Bool)) →
  s ≡ k → sess-lookup ((s , u , r) ∷ xs) k ≡ just (u , r)
wf-sess-lookup-cons-yes s k u r xs eq
  with s ≟ k
... | yes _ = refl
... | no ne = ⊥-elim (ne eq)

wf-sess-lookup-cons-no :
  ∀ (s k u : Nat) (r : Bool) (xs : List (Nat × Nat × Bool)) →
  s ≢ k → sess-lookup ((s , u , r) ∷ xs) k ≡ sess-lookup xs k
wf-sess-lookup-cons-no s k u r xs ne
  with s ≟ k
... | yes eq = ⊥-elim (ne eq)
... | no _ = refl

wf-revoke-sess-lookup :
  ∀ (es : List (Nat × Nat × Bool)) (sid : Nat) →
  sess-lookup (t-revoke-sess es sid) sid ≡ wf-revoke-flag (sess-lookup es sid)
wf-revoke-sess-lookup [] sid = refl
wf-revoke-sess-lookup ((s , u , r) ∷ es) sid
  with s ≟ sid
... | no ne =
  trans (wf-sess-lookup-cons-no s sid u r (t-revoke-sess es sid) ne)
        (wf-revoke-sess-lookup es sid)
... | yes pe =
  wf-sess-lookup-cons-yes s sid u true (t-revoke-sess es sid) pe

wf-revoke-sess-lookup-other :
  ∀ (es : List (Nat × Nat × Bool)) (sid sid₀ : Nat) →
  sid₀ ≢ sid →
  sess-lookup (t-revoke-sess es sid) sid₀ ≡ sess-lookup es sid₀
wf-revoke-sess-lookup-other [] sid sid₀ ne = refl
wf-revoke-sess-lookup-other ((s , u , r) ∷ es) sid sid₀ ne
  with s ≟ sid
... | yes ps =
  trans (wf-sess-lookup-cons-no s sid₀ u true (t-revoke-sess es sid)
          (λ p → ne (trans (sym p) ps)))
    (trans (wf-revoke-sess-lookup-other es sid sid₀ ne)
       (sym (wf-sess-lookup-cons-no s sid₀ u r es
             (λ p → ne (trans (sym p) ps)))))
... | no _
  with s ≟ sid₀
... | yes pe = refl
... | no ne' = wf-revoke-sess-lookup-other es sid sid₀ ne

wf-t-session-at :
  ∀ S sid →
  t-session-at S sid ≡ wf-status (sess-lookup (ts-sess S) sid)
wf-t-session-at S sid
  with sess-lookup (ts-sess S) sid
... | nothing = refl
... | just (u , false) = refl
... | just (u , true) = refl

wf-valid-sessions : TStore → Set
wf-valid-sessions S =
  ∀ {sid u} → t-session-at S sid ≡ active u → ∃[ acc ] t-account-at S u ≡ just acc

wf-active≢revoked : ∀ {u : Nat} → active u ≢ revoked
wf-active≢revoked ()

wf-active≢unused : ∀ {u : Nat} → active u ≢ unused
wf-active≢unused ()

-- The revoked id's own answer, read off the flip: `revoked` or `unused`.
wf-revoke-kills-eq :
  ∀ S sid →
  t-session-at (tstore (ts-accs S) (t-revoke-sess (ts-sess S) sid) (ts-nsid S)) sid ≡
  wf-status (wf-revoke-flag (sess-lookup (ts-sess S) sid))
wf-revoke-kills-eq S sid =
  trans (wf-t-session-at
    (tstore (ts-accs S) (t-revoke-sess (ts-sess S) sid) (ts-nsid S)) sid)
  (cong wf-status (wf-revoke-sess-lookup (ts-sess S) sid))

wf-revoke-kills :
  ∀ S sid {u : Nat} →
  wf-status (wf-revoke-flag (sess-lookup (ts-sess S) sid)) ≡ active u → ⊥
wf-revoke-kills S sid {u} h
  with sess-lookup (ts-sess S) sid
... | just (u₁ , _) = ⊥-elim (wf-active≢revoked (sym h))
... | nothing = ⊥-elim (wf-active≢unused (sym h))

-- The flip changes the session answer of every id but its own.
wf-revoke-sess-session-at-no :
  ∀ S sid sid₀ →
  sid₀ ≢ sid →
  t-session-at (tstore (ts-accs S) (t-revoke-sess (ts-sess S) sid) (ts-nsid S)) sid₀ ≡
  t-session-at S sid₀
wf-revoke-sess-session-at-no S sid sid₀ ne =
  trans (wf-t-session-at
    (tstore (ts-accs S) (t-revoke-sess (ts-sess S) sid) (ts-nsid S)) sid₀)
  (trans (cong wf-status
    (wf-revoke-sess-lookup-other (ts-sess S) sid sid₀ ne))
  (sym (wf-t-session-at S sid₀)))

wf-revoke-preserves :
  ∀ S sid →
  wf-valid-sessions S →
  wf-valid-sessions
    (tstore (ts-accs S) (t-revoke-sess (ts-sess S) sid) (ts-nsid S))
wf-revoke-preserves S sid hvs {sid₀} {u₀} hsess
  with sid₀ ≟ sid
... | yes p =
  ⊥-elim (wf-revoke-kills S sid
    (trans (sym (wf-revoke-kills-eq S sid))
      (subst (λ w → t-session-at
        (tstore (ts-accs S) (t-revoke-sess (ts-sess S) sid) (ts-nsid S)) w
        ≡ active u₀)
        p hsess)))
... | no ne =
  hvs (trans (sym (wf-revoke-sess-session-at-no S sid sid₀ ne)) hsess)

-- 8.5 The dispatcher (logout only).
t-valid? : TStore → Nat → Maybe (Nat × Nat)
t-valid? S sid
  with sess-lookup (ts-sess S) sid
... | nothing         = nothing
... | just (u , true) = nothing
... | just (u , false)
  with accs-lookup (ts-accs S) u
... | nothing = nothing
... | just c  = just (u , c)

data TCommand : Set where
  tc-revoke : Nat → TCommand

t-step : TStore → TCommand → TStore × Nat
t-step S (tc-revoke sid)
  with t-valid? S sid
... | nothing = (S , zero)
... | just _ = (tstore (ts-accs S) (t-revoke-sess (ts-sess S) sid) (ts-nsid S) , suc zero)

wf-logout-valid-sessions :
  ∀ S sid →
  wf-valid-sessions S →
  wf-valid-sessions (proj₁ (t-step S (tc-revoke sid)))
wf-logout-valid-sessions S sid hvs
  with t-valid? S sid
... | nothing = hvs
... | just _ = wf-revoke-preserves S sid hvs