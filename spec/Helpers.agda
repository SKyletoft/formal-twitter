open import Agda.Builtin.List

open import Data.Unit                             using (⊤)
open import Data.Product                          using (Σ; _,_; _×_)
open import Data.List.Membership.Propositional    using (_∈_; _∉_)

module Helpers where

variable a b : Set

infixr 2 _∧_
_∧_ = _×_

uniq : List a → Set
uniq []       = ⊤
uniq (x ∷ xs) = (x ∉ xs) × uniq xs

CreateNew : Set → Set
CreateNew element =
  (us : List element) →
  Σ ((List element) × element) (λ { (us' , sid) → sid ∉ us ∧
                                                  sid ∈ us' ∧
                                                  (∀ {s} → s ∈ us → s ∈ us') })
