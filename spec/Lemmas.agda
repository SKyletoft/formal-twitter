open import Agda.Builtin.List
open import Agda.Builtin.Maybe
open import Agda.Builtin.Sigma


open import Data.Empty                            using (⊥-elim)
open import Data.List.Membership.Propositional    using (_∈_; _∉_; _─_)
open import Data.List.Relation.Unary.Any          using (here; there)
open import Data.Unit                             using (tt)
open import Relation.Nullary.Decidable.Core       using (Dec; yes; no)
open import Relation.Nullary.Negation.Core        using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; subst)
open import Data.Product                          using (∃-syntax)

open import Helpers

module Lemmas where

nothing≢just : ∀ {x : a} → nothing ≢ just x ; nothing≢just {_} ()

∉-head : ∀ {x y : a} {xs : List a} → x ∉ (y ∷ xs) → x ≢ y
∉-head neq refl = neq (here refl)

∉-tail : ∀ {x y : a} {xs : List a} → x ∉ (y ∷ xs) → x ∉ xs
∉-tail neq m = neq (there m)

∉-prepend : ∀ {x y : a} {xs : List a} → x ≢ y → x ∉ xs → x ∉ (y ∷ xs)
∉-prepend ne ne′ m∈ with m∈
... | here refl = ne refl
... | there m∈′ = ne′ m∈′

uniq-cons : (x : a) (xs : List a) → x ∉ xs → uniq xs → uniq (x ∷ xs)
uniq-cons x xs x∉xs u = x∉xs , u

uniq-≡[] : (xs : List a) → xs ≡ [] → uniq xs ; uniq-≡[] xs refl = tt

Dec-elim : ∀ {a b} {A : Set a} {B : Set b} →
  Dec A → (A → B) → (¬ A → B) → B
Dec-elim (yes p) f g = f p
Dec-elim (no ¬p) f g = g ¬p

∉-distinct : ∀ {xs : List a} {f : a → Maybe b} {pid : a} →
  f pid ≡ nothing →
  (∀ {z} → z ∈ xs → ∃[ post ] f z ≡ just post) →
  ∀ {pid'} → pid' ∈ xs → pid ≢ pid'
∉-distinct {f = f} {pid = pid} absent F m e =
  let post' , eq = F m
  in nothing≢just (trans (sym absent) (subst (λ z → f z ≡ just post') (sym e) eq))

∉-witnessed : ∀ {xs : List a} {f : a → Maybe b} {pid : a} →
  f pid ≡ nothing →
  (∀ {z} → z ∈ xs → ∃[ post ] f z ≡ just post) →
  pid ∉ xs
∉-witnessed absent F m = ∉-distinct absent F m refl

∈-splice : ∀ {user user′ : a} {pl : List a} {p : user ∈ pl} →
           user′ ∈ (pl ─ p) → user′ ∈ pl
∈-splice {p = here refl} m∈ = there m∈
∈-splice {pl = y ∷ ys} {p = there p′} m∈ with m∈
... | here refl     = here refl
... | there m∈′     = there (∈-splice {p = p′} m∈′)

∈-remove : ∀ {user user′ : a} {pl : List a} {p : user ∈ pl} →
           user ≢ user′ → user′ ∈ pl → user′ ∈ (pl ─ p)
∈-remove {p = here refl} ne m∈ with m∈
... | here refl     = ⊥-elim (ne refl)
... | there m∈′     = m∈′
∈-remove {pl = y ∷ ys} {p = there p′} ne m∈ with m∈
... | here refl     = here refl
... | there m∈′     = there (∈-remove {p = p′} ne m∈′)

∉-splice : ∀ {user user′ : a} {pl : List a} {p : user ∈ pl} →
           user ≢ user′ → user′ ∉ (pl ─ p) → user′ ∉ pl
∉-splice ne m∉ m∈ = m∉ (∈-remove ne m∈)

remove-transport :
  ∀ {user user′ : a} {pl : List a} {p : user ∈ pl} →
  user ≢ user′ →
  (user′ ∈ (pl ─ p) → user′ ∈ pl)
  ∧ (user′ ∉ (pl ─ p) → user′ ∉ pl)
remove-transport ne = ∈-splice , ∉-splice ne

remove-loses : ∀ {user : a} {pl : List a} (p : user ∈ pl) →
               uniq pl → user ∉ (pl ─ p)
remove-loses (here refl) (y∉ys , u) = y∉ys
remove-loses (there p′) (y∉ys , u-ys) m∈ with m∈
... | here refl         = y∉ys p′
... | there m∈′         = remove-loses p′ u-ys m∈′

remove-uniq : ∀ {user : a} {pl : List a} (p : user ∈ pl) →
              uniq pl → uniq (pl ─ p)
remove-uniq (here refl) (y∉ys , u-ys) = u-ys
remove-uniq (there p′) (y∉ys , u-ys) =
    (λ m∈ → y∉ys (∈-splice {p = p′} m∈)) , remove-uniq p′ u-ys
