open import Agda.Builtin.List
open import Agda.Builtin.Maybe
open import Agda.Builtin.Sigma

open import Data.Empty                                               using (⊥-elim)
open import Data.List.Membership.Propositional                       using (_∈_; _∉_; _─_)
open import Data.List.Relation.Unary.All                             using (lookup)
open import Data.List.Relation.Unary.All.Properties                  using (─⁺)
open import Data.List.Relation.Unary.Any                             using (here; there)
import Data.List.Relation.Unary.Unique.Propositional as U
open import Data.List.Relation.Unary.Unique.Propositional            using (Unique)
open import Data.List.Relation.Unary.Unique.Propositional.Properties using (Unique[x∷xs]⇒x∉xs)
open import Data.Product                                             using (∃-syntax)
open import Relation.Binary.PropositionalEquality                    using (_≡_; _≢_; refl; sym;
                                                                            trans; subst)
open import Relation.Nullary.Decidable.Core                          using (Dec; yes; no)
open import Relation.Nullary.Negation.Core                           using (¬_)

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
               Unique pl → user ∉ (pl ─ p)
remove-loses (here refl) u = Unique[x∷xs]⇒x∉xs u
remove-loses (there p′) u m∈ with m∈
... | here refl         = lookup (U.head u) p′ refl
... | there m∈′         = remove-loses p′ (U.tail u) m∈′

remove-uniq : ∀ {user : a} {pl : List a} (p : user ∈ pl) →
              Unique pl → Unique (pl ─ p)
remove-uniq (here refl) u = U.tail u
remove-uniq (there p′) u =
    U._∷_ (─⁺ p′ (U.head u)) (remove-uniq p′ (U.tail u))
