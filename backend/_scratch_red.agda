open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_)
open import Data.String using (String)
open import Relation.Binary.Definitions using (DecidableEquality)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)
open import Relation.Nullary.Negation.Core using (¬_)

module _scratch_red where

postulate _≟ₙ_ : DecidableEquality Nat

data Visibility : Set where
  everyone followers-only : Visibility

data PostStatus : Set where
  live deleted : PostStatus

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

postulate nothing≢just : ∀ {x : TPost} → nothing ≡ just x → ⊥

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

posts-lookup-here :
  ∀ (p : TPost) (ps : List TPost) (pid : Nat) →
  tp-id p ≡ pid →
  posts-lookup (p ∷ ps) pid ≡ just p
posts-lookup-here p ps pid eq
  with tp-id p ≟ₙ pid
... | yes _ = refl
... | no ¬a = ⊥-elim (¬a eq)

posts-lookup-skip :
  ∀ (p : TPost) (ps : List TPost) (pid : Nat) →
  tp-id p ≢ pid →
  posts-lookup (p ∷ ps) pid ≡ posts-lookup ps pid
posts-lookup-skip p ps pid ne
  with tp-id p ≟ₙ pid
... | yes e = ⊥-elim (ne e)
... | no _ = refl

t-update-post-here :
  ∀ (g : TPost → TPost) (p : TPost) (ps : List TPost) (pid : Nat) →
  tp-id p ≡ pid →
  t-update-post g pid (p ∷ ps) ≡ g p ∷ ps
t-update-post-here g p ps pid eq
  with tp-id p ≟ₙ pid
... | yes _ = refl
... | no ¬a = ⊥-elim (¬a eq)

wf-update-post-lookup-after :
  ∀ (g : TPost → TPost) (pid : Nat) (rows : List TPost) →
  (∀ q → tp-id (g q) ≡ tp-id q) →
  ∀ {p} → posts-lookup rows pid ≡ just p →
  posts-lookup (t-update-post g pid rows) pid ≡ just (g p)
wf-update-post-lookup-after g pid [] gid ()
wf-update-post-lookup-after g pid (p ∷ ps) gid h
  with tp-id p ≟ₙ pid | h
... | yes eq | refl = posts-lookup-here (g p) ps pid (trans (gid p) eq)
... | no ¬a | h =
    trans (posts-lookup-skip p (t-update-post g pid ps) pid ¬a)
          (wf-update-post-lookup-after g pid ps gid h)

wf-update-post-lookup-frame :
  ∀ (g : TPost → TPost) (pid other : Nat) (rows : List TPost) →
  (∀ q → tp-id (g q) ≡ tp-id q) →
  other ≢ pid →
  ∀ {q} → posts-lookup rows other ≡ just q →
  posts-lookup (t-update-post g pid rows) other ≡ just q
wf-update-post-lookup-frame g pid other [] gid ne h =
  ⊥-elim (nothing≢just h)
wf-update-post-lookup-frame g pid other (p ∷ ps) gid ne h
  with tp-id p ≟ₙ other | tp-id p ≟ₙ pid | h
... | yes e2 | yes eq | _ = ⊥-elim (ne (trans (sym e2) eq))
... | yes e2 | no ¬a | h =
    trans (posts-lookup-here p (t-update-post g pid ps) other e2) h
... | no n2 | yes eq | h =
    trans (posts-lookup-skip (g p) ps other (λ e → n2 (trans (sym (gid p)) e)))
          h
... | no n2 | no ¬a | h =
    trans (posts-lookup-skip p (t-update-post g pid ps) other n2)
          (wf-update-post-lookup-frame g pid other ps gid ne h)

-- Instantiations mirroring the §22 uses.

gdel : TPost → TPost
gdel r = record r { tp-status = deleted }

gid-del : ∀ q → tp-id (gdel q) ≡ tp-id q
gid-del q = refl

wf-delete-flip :
  ∀ (rows : List TPost) (pid : Nat) {p} →
  posts-lookup rows pid ≡ just p →
  posts-lookup (t-update-post gdel pid rows) pid ≡
  just (record p { tp-status = deleted })
wf-delete-flip rows pid h = wf-update-post-lookup-after gdel pid rows gid-del h

wf-delete-frame :
  ∀ (rows : List TPost) (pid other : Nat) →
  other ≢ pid →
  ∀ {q} → posts-lookup rows other ≡ just q →
  posts-lookup (t-update-post gdel pid rows) other ≡ just q
wf-delete-frame rows pid other ne h =
  wf-update-post-lookup-frame gdel pid other rows gid-del ne h

glike : TPost → TPost
glike r = record r { tp-likes = [] }

gid-like : ∀ q → tp-id (glike q) ≡ tp-id q
gid-like q = refl

gstatus-like : ∀ q → tp-status (glike q) ≡ tp-status q
gstatus-like q = refl

wf-like-frame :
  ∀ (rows : List TPost) (pid other : Nat) →
  other ≢ pid →
  ∀ {q} → posts-lookup rows other ≡ just q →
  posts-lookup (t-update-post glike pid rows) other ≡ just q
wf-like-frame rows pid other ne h =
  wf-update-post-lookup-frame glike pid other rows gid-like ne h