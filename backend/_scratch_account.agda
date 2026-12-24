--------------------------------------------------------------------------------
-- Scratch: settle the proof idioms for the account-creation/lookup proofs.
-- Miniature model of §8's TStore/t-step and §11's wf-seq.
--------------------------------------------------------------------------------
open import Agda.Builtin.Bool                         using (Bool; true; false)
open import Agda.Builtin.Maybe                        using (Maybe; just; nothing)
open import Agda.Builtin.Nat                          using (Nat; zero; suc)
open import Agda.Builtin.Sigma                        using (Σ; _,_)
open import Data.Empty                                using (⊥; ⊥-elim)
open import Data.List                                 using (List; []; _∷_; map)
open import Data.Nat.Properties                       using ()
                                          renaming (_≟_ to _≟ₙ_)
open import Data.Product                              using (∃-syntax; proj₁; proj₂)
open import Data.String                               using (String)
                                          renaming (_≟_ to _≟ₛ_)
open import Data.Sum                                  using (_⊎_; inj₁; inj₂)
open import Function                                  using (_∘_)
open import Relation.Binary.PropositionalEquality     using (_≡_; _≢_; refl; sym; trans; subst; cong)
open import Relation.Nullary.Decidable.Core           using (yes; no)
open import Relation.Nullary.Negation.Core            using (¬_)

infixr 2 _×_
_×_ : Set → Set → Set
a × b = Σ a (λ _ → b)

data Vis : Set where
  everyone : Vis

Acc : Set
Acc = String × (String × Vis)

Sess : Set
Sess = Nat × String × Bool

lookup : List Acc → String → Maybe (String × Vis)
lookup []           _ = nothing
lookup ((u , c) ∷ xs) y with u ≟ₛ y
... | yes _ = just c
... | no  _ = lookup xs y

sess-lookup : List Sess → Nat → Maybe (String × Bool)
sess-lookup []             _ = nothing
sess-lookup ((s , u , r) ∷ es) k with s ≟ₙ k
... | yes _ = just (u , r)
... | no  _ = sess-lookup es k

data St : Set where
  unused  : St
  act     : String → St
  revoked : St

record Store : Set where
  constructor mk
  field
    xs : List Acc
    es : List Sess
    n  : Nat

open Store

sess-at : Store → Nat → St
sess-at s sid
  with sess-lookup (es s) sid
... | just (u , false) = act u
... | just (u , true)  = revoked
... | nothing          = unused

acct-at : Store → String → Maybe (String × Vis)
acct-at s u = lookup (xs s) u

revoke : List Sess → Nat → List Sess
revoke []               _   = []
revoke ((s , u , r) ∷ es) sid
  with s ≟ₙ sid
... | yes _ = (s , u , true) ∷ revoke es sid
... | no  _ = (s , u , r) ∷ revoke es sid

valid? : Store → Nat → Maybe (String × Vis)
valid? s sid
  with sess-lookup (es s) sid
... | nothing         = nothing
... | just (u , true) = nothing
... | just (u , false)
  with lookup (xs s) u
... | nothing        = nothing
... | just (pw , vis) = just (u , vis)

data Cmd : Set where
  reg : String → String → Cmd
  aut : String → String → Cmd
  rev : Nat → Cmd

step : Store → Cmd → Store × Bool
step s (reg u pw)
  with lookup (xs s) u
... | just _  = (s , false)
... | nothing = (mk ((u , (pw , everyone)) ∷ xs s) (es s) (n s) , true)
step s (aut u pw)
  with lookup (xs s) u
... | nothing = (s , false)
... | just (st , vi)
  with st ≟ₛ pw
... | no _  = (s , false)
... | yes _ = (mk (xs s) ((n s , u , false) ∷ es s) (suc (n s)) , true)
step s (rev sid)
  with valid? s sid
... | nothing = (s , false)
... | just _  = (mk (xs s) (revoke (es s) sid) (n s) , true)

nothing≢just : ∀ {a : Set} {x : a} → nothing ≢ just x
nothing≢just ()

just-injective : ∀ {a : Set} {x y : a} → just x ≡ just y → x ≡ y
just-injective refl = refl

infix 4 _∈_
data _∈_ {a : Set} (x : a) : List a → Set where
  here  : ∀ {xs : List a}            → x ∈ (x ∷ xs)
  there : ∀ {y : a} {xs : List a} → x ∈ xs → x ∈ (y ∷ xs)

∈-sym : ∀ {a : Set} {x y : a} {xs : List a} → x ≡ y → y ∈ xs → x ∈ xs
∈-sym refl m∈ = m∈

∈-cons-split : ∀ {a : Set} {x y : a} {xs : List a} →
  x ∈ y ∷ xs → (x ≡ y) ⊎ (x ∈ xs)
∈-cons-split {x = x} {y = y} {xs} (here {xs}) = inj₁ refl
∈-cons-split {x = x} {y = y} {xs} (there m)   = inj₂ m

≡× : ∀ {a b : Set} {x₁ x₂ : a} {y₁ y₂ : b} →
  x₁ ≡ x₂ → y₁ ≡ y₂ → (x₁ , y₁) ≡ (x₂ , y₂)
≡× refl refl = refl

active-inj : ∀ {u u' : String} → act u ≡ act u' → u ≡ u'
active-inj refl = refl

revoked≢act : ∀ {u : String} → revoked ≢ act u
revoked≢act ()

unused≢act : ∀ {u : String} → unused ≢ act u
unused≢act ()

cons-no : ∀ (c : String × Vis) (xs : List Acc) (u u' : String) →
  u ≢ u' → lookup ((u , c) ∷ xs) u' ≡ lookup xs u'
cons-no c xs u u' ne
  with u ≟ₛ u'
... | yes eq = ⊥-elim (ne eq)
... | no  _  = refl

--------------------------------------------------------------------------------
-- 1. The row-form invariant and the bridge to the accessor form.

wf-inv-row : Store → Set
wf-inv-row s = ∀ {row : Sess} → row ∈ es s →
  ∃[ acc ] lookup (xs s) (proj₁ (proj₂ row)) ≡ just acc

wf-inv : Store → Set
wf-inv s = ∀ {sid u} → sess-at s sid ≡ act u →
  ∃[ acc ] acct-at s u ≡ just acc

-- Membership of a looked-up session row: drive the head decision *before*
-- introducing the hypothesis (the decision occurs under the binder, inside
-- `sess-lookup`'s body), and co-drive the hypothesis with `refl`.
sess-lookup-∈ : ∀ es k {u r} →
  sess-lookup es k ≡ just (u , r) → (k , u , r) ∈ es
sess-lookup-∈ [] k h = ⊥-elim (nothing≢just h)
sess-lookup-∈ ((s , u′ , r′) ∷ es) k h
  with s ≟ₙ k | h
... | yes eq | refl = ∈-sym (≡× (sym eq) refl) here
... | no  _  | h′   = there (sess-lookup-∈ es k h′)

-- Extract the lookup equation from the `sess-at` equation: drive the lookup
-- with the equation itself as the goal (so the goal's occurrences reduce), and
-- the `sess-at` hypothesis's type is rewritten through delta so `active-inj`
-- applies.
sess-at-eqn : ∀ s sid {u} → sess-at s sid ≡ act u →
  sess-lookup (es s) sid ≡ just (u , false)
sess-at-eqn s sid {u} h
  with sess-lookup (es s) sid
... | just (u′ , false) = cong just (≡× (sym (active-inj h)) refl)
... | just (u′ , true)  = ⊥-elim (revoked≢act h)
... | nothing           = ⊥-elim (unused≢act h)

sess-at-∈ : ∀ s sid {u} → sess-at s sid ≡ act u → (sid , u , false) ∈ es s
sess-at-∈ s sid {u} h =
  sess-lookup-∈ (es s) sid (sess-at-eqn s sid h)

wf-inv-from-row : ∀ s → wf-inv-row s → wf-inv s
wf-inv-from-row s hrow {sid} {u} h2 =
  hrow (sess-at-∈ s sid h2)

--------------------------------------------------------------------------------
-- 2. Step preservation, row form (unfolded conclusions so the sequence
--    theorem can apply them at the explicit post-stores).

-- signup: fresh adds an account row, never a session row.
sg-step : ∀ s u pw → wf-inv-row s →
  ∀ {row : Sess} → row ∈ es s →
  ∃[ acc ] lookup ((u , (pw , everyone)) ∷ xs s) (proj₁ (proj₂ row)) ≡ just acc
sg-step s u pw h {row} {m∈}
  with u ≟ₛ proj₁ (proj₂ row)
... | yes _ = (pw , everyone) , refl
... | no  ne =
      proj₁ (h m∈)
    , trans (cons-no (pw , everyone) (xs s) u _ ne) (proj₂ (h m∈))

-- login: success appends the session row `(n s , u , false)`; the head row's
-- user is the logging-in one, whose account is the login premise.
lg-step : ∀ s u pw st vi → lookup (xs s) u ≡ just (st , vi) → wf-inv-row s →
  ∀ {row : Sess} → row ∈ ((n s , u , false) ∷ es s) →
  ∃[ acc ] lookup (xs s) (proj₁ (proj₂ row)) ≡ just acc
lg-step s u pw st vi hacc h {row} {m∈}
  with ∈-cons-split m∈
... | inj₁ eqrow =
      subst (λ r₀ → ∃[ acc ] lookup (xs s) (proj₁ (proj₂ r₀)) ≡ just acc)
            (sym eqrow) ((st , vi) , hacc)
... | inj₂ m∈′ = h m∈′

-- logout: the revoked list keeps the row's (id , user); the invariant is
-- stated over the row list itself so the induction can go through.
lo-row : ∀ es (s : Store) sid →
  (∀ {row : Sess} → row ∈ es →
     ∃[ acc ] lookup (xs s) (proj₁ (proj₂ row)) ≡ just acc) →
  ∀ {row : Sess} → row ∈ revoke es sid →
  ∃[ acc ] lookup (xs s) (proj₁ (proj₂ row)) ≡ just acc
lo-row [] s sid h {row} ()
lo-row ((s₀ , u₀ , r₀) ∷ es) s sid h {row} {m∈}
  with s₀ ≟ₙ sid | m∈
... | yes _ | here    = h here
... | yes _ | there m = lo-row es s sid h m
... | no  _ | here    = h here
... | no  _ | there m = lo-row es s sid h m

lo-step : ∀ s sid → wf-inv-row s →
  ∀ {row : Sess} → row ∈ revoke (es s) sid →
  ∃[ acc ] lookup (xs s) (proj₁ (proj₂ row)) ≡ just acc
lo-step s sid h = lo-row (es s) s sid h

--------------------------------------------------------------------------------
-- 3. The flow as a sequence and the sequence theorem.

data Act : Set where
  asg : String → String → Act
  alg : String → String → Act
  alo : Nat → Act

acmd : Act → Cmd
acmd (asg u pw) = reg u pw
acmd (alg u pw) = aut u pw
acmd (alo sid)  = rev sid

seq : Store → List Act → Store × List Bool
seq s []        = (s , [])
seq s (a ∷ cs) with step s (acmd a)
... | (s′ , r) with seq s′ cs
...   | (s″ , rs) = (s″ , r ∷ rs)

seq-row : ∀ cs → ∀ s → wf-inv-row s → wf-inv-row (proj₁ (seq s cs))
seq-row []       s h = h
seq-row (asg u pw ∷ cs) s h
  with lookup (xs s) u
... | just _  = seq-row cs s h
... | nothing =
      seq-row cs (mk ((u , (pw , everyone)) ∷ xs s) (es s) (n s))
                (sg-step s u pw h)
seq-row (alg u pw ∷ cs) s h
  with lookup (xs s) u
... | nothing = seq-row cs s h
... | just (st , vi)
  with st ≟ₛ pw
... | no _  = seq-row cs s h
... | yes _ =
      seq-row cs (mk (xs s) ((n s , u , false) ∷ es s) (suc (n s)))
                (lg-step s u pw st vi (refl {x = lookup (xs s) u}) h)
seq-row (alo sid ∷ cs) s h
  with valid? s sid
... | nothing = seq-row cs s h
... | just _  =
      seq-row cs (mk (xs s) (revoke (es s) sid) (n s))
                (lo-step s sid h)

--------------------------------------------------------------------------------
-- 4. The accessor-form sequence theorem (what `only-valid-sessions` says).

seq-inv : ∀ cs → ∀ s → wf-inv s → wf-inv (proj₁ (seq s cs))
seq-inv []       s h = h
seq-inv (asg u pw ∷ cs) s h
  with lookup (xs s) u
... | just _  = seq-inv cs s h
... | nothing =
      seq-inv cs (mk ((u , (pw , everyone)) ∷ xs s) (es s) (n s))
                (wf-inv-from-row _ (sg-step s u pw (wf-inv-from-row s h)))
seq-inv (alg u pw ∷ cs) s h
  with lookup (xs s) u
... | nothing = seq-inv cs s h
... | just (st , vi)
  with st ≟ₛ pw
... | no _  = seq-inv cs s h
... | yes _ =
      seq-inv cs (mk (xs s) ((n s , u , false) ∷ es s) (suc (n s)))
                (wf-inv-from-row _
                   (lg-step s u pw st vi (refl {x = lookup (xs s) u})
                            (wf-inv-from-row s h)))
seq-inv (alo sid ∷ cs) s h
  with valid? s sid
... | nothing = seq-inv cs s h
... | just _  =
      seq-inv cs (mk (xs s) (revoke (es s) sid) (n s))
                (wf-inv-from-row _ (lo-step s sid (wf-inv-from-row s h)))