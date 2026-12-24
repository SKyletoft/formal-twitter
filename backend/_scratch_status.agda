open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Nat using (Nat; zero; suc)

open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; map)
open import Data.String using (String)
open import Relation.Binary.Definitions using (DecidableEquality)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; subst; cong)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)
open import Relation.Nullary.Negation.Core using (¬_)

module _scratch_status where

postulate _≟ₙ_ : DecidableEquality Nat
postulate nothing≢just : ∀ {a b} {A : Set a} {B : A → Set b} {x} → nothing ≡ just x → ⊥
postulate just-injective : ∀ {x y} → just x ≡ just y → x ≡ y

data Visibility : Set where
  everyone       : Visibility
  followers-only : Visibility

data PostStatus : Set where
  live    : PostStatus
  deleted : PostStatus

record TPost : Set where
  constructor tpost
  field
    tp-id      : Nat
    tp-author  : String
    tp-text    : String
    tp-vis     : Visibility
    tp-status  : PostStatus
    tp-likes   : List String
    tp-replies : List Nat
    tp-parent  : Maybe Nat

open TPost

posts-lookup : List TPost → Nat → Maybe TPost
posts-lookup []       _ = nothing
posts-lookup (p ∷ ps) k with tp-id p ≟ₙ k
... | yes _ = just p
... | no  _ = posts-lookup ps k

t-update-post : (TPost → TPost) → Nat → List TPost → List TPost
t-update-post g pid []           = []
t-update-post g pid (p ∷ ps)
  with tp-id p ≟ₙ pid
... | yes _ = g p ∷ ps
... | no  _ = p ∷ t-update-post g pid ps

-- 1. record-update field preservation
rec-id : ∀ (q : TPost) → tp-id (record q { tp-status = deleted }) ≡ tp-id q
rec-id q = refl

-- 2. scan lemma
wf-update-post-lookup-after :
  ∀ (g : TPost → TPost) (pid : Nat) (rows : List TPost) →
  (∀ q → tp-id (g q) ≡ tp-id q) →
  ∀ {p} → posts-lookup rows pid ≡ just p →
  posts-lookup (t-update-post g pid rows) pid ≡ just (g p)
wf-update-post-lookup-after g pid [] gid ()
wf-update-post-lookup-after g pid (p ∷ ps) gid h
  with tp-id p ≟ₙ pid | h
... | yes eq | refl
  with tp-id (g p) ≟ₙ pid
... | yes _ = refl
... | no ne = ⊥-elim (ne (trans (gid p) eq))
... | no _ | h = wf-update-post-lookup-after g pid ps gid h

-- 3. frame lemma
wf-update-post-lookup-frame :
  ∀ (g : TPost → TPost) (pid other : Nat) (rows : List TPost) →
  (∀ q → tp-id (g q) ≡ tp-id q) →
  other ≢ pid →
  posts-lookup (t-update-post g pid rows) other ≡ posts-lookup rows other
wf-update-post-lookup-frame g pid other [] gid ne = refl
wf-update-post-lookup-frame g pid other (p ∷ ps) gid ne
  with tp-id p ≟ₙ pid
... | yes eq
  with tp-id p ≟ₙ other
... | yes e2 = ⊥-elim (ne (trans (sym e2) eq))
... | no n2
  with tp-id (g p) ≟ₙ other
... | yes e3 = ⊥-elim (n2 (trans (sym (gid p)) e3))
... | no _ = refl
... | no _
  with tp-id p ≟ₙ other
... | yes e2 = refl
... | no _ = wf-update-post-lookup-frame g pid other ps gid ne