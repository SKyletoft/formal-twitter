open import Agda.Builtin.List
open import Agda.Builtin.Maybe
open import Agda.Builtin.Sigma
open import Data.Empty                            using (⊥-elim)
open import Data.Product                          using (proj₁; proj₂)
open import Data.String                           using (String)
open import Relation.Binary.Definitions           using (DecidableEquality)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym;
                                                         trans; subst)
open import Relation.Nullary.Decidable.Core       using (Dec; yes; no)
open import Relation.Nullary.Negation.Core        using (¬_)

open import Helpers
open import Lemmas                                using (nothing≢just;
                                                         ∈-decidable; uniq-cons)

module ImplProofs
        (SessionId PostId : Set)
        (new-sid : CreateNew SessionId)
        (new-pid : CreateNew PostId)
        (_≟ₚ_ : DecidableEquality PostId)
        (_≟ₛᵢ_ : DecidableEquality SessionId)
        where

open import Twitter SessionId PostId _≟ₚ_ _≟ₛᵢ_

--------------------------------------------------------------------------------
--  Invariants enforced by the Diesel/SQLite schema
--
--  Each lemma below states a spec invariant that the schema is designed to
--  preserve, and each has a matching QuickCheck property test in
--  tests/properties.rs.
--------------------------------------------------------------------------------

-- World.only-valid-posts, contrapositive: a post id that has no post yet
-- cannot appear in newest-first. The schema relies on this: newest-first is
-- derived from the posts table (SELECT id FROM posts ORDER BY id DESC), and
-- AUTOINCREMENT never reuses an id, so a freshly allocated pid can never
-- collide with an entry already in newest-first.
--
-- Property test: publish_prepends_fresh_pid_preserves_unique_newest_first.
fresh-pid-not-in-newest-first :
  ∀ {w : World} {pid : PostId} →
  World.post-at w pid ≡ nothing →
  pid ∉ World.newest-first w
fresh-pid-not-in-newest-first {w} {pid} absent pid∈nf =
  ⊥-elim (nothing≢just
            (sym (trans (sym (proj₂ (World.only-valid-posts w pid∈nf)))
                        absent)))

-- Step.successful-post prepends the fresh pid to newest-first, and the world
-- invariant World.no-duplicate-posts (uniq newest-first) must be preserved.
-- Schema: posts.id is the primary key and fresh ids are allocated
-- monotonically, so the derived newest-first list stays duplicate-free.
--
-- Property test: publish_prepends_fresh_pid_preserves_unique_newest_first.
publish-preserves-no-duplicate-posts :
  ∀ {before after : World} {pid : PostId} →
  World.post-at before pid ≡ nothing →
  pid ∷ World.newest-first before ≡ World.newest-first after →
  uniq (World.newest-first before) →
  uniq (World.newest-first after)
publish-preserves-no-duplicate-posts {before} {after} {pid} absent prepend ubefore =
  subst uniq prepend
    (uniq-cons pid (World.newest-first before)
      (fresh-pid-not-in-newest-first {before} {pid} absent) ubefore)

-- Set-style like insertion, mirroring INSERT OR IGNORE against the schema's
-- likes table: a user is only added when absent.
add-like : String → List String → List String
add-like u likes with ∈-decidable u likes
... | yes _ = likes
... | no _  = u ∷ likes

-- The schema stores likes in a join table with
-- PRIMARY KEY (post_id, username), so likes are maintained set-style and
-- adding a like preserves the spec's World.no-duplicate-likes invariant
-- (uniq (Post.likes post)).
--
-- Property test: like_insertion_preserves_unique_likes.
like-preserves-no-duplicate-likes :
  ∀ (u : String) (p : Post) →
  uniq (Post.likes p) →
  uniq (Post.likes (record p { likes = add-like u (Post.likes p) }))
like-preserves-no-duplicate-likes u p uq
  with ∈-decidable u (Post.likes p)
... | yes _ = uq
... | no ¬p = uniq-cons u (Post.likes p) ¬p uq

-- CreateNew (spec/Helpers.agda) is the spec's account of fresh id allocation:
-- each allocation returns an id outside the used set and extends that set.
-- The schema's AUTOINCREMENT columns (posts.id, sessions.id) implement such
-- an allocator; the spec needs freshness for login (which requires
-- World.session-at sid ≡ unused) and for Step.successful-post /
-- Step.successful-reply (PostIsNew: World.post-at before pid ≡ nothing).
--
-- Property test: successive_allocations_are_distinct.
alloc-used : ∀ {type : Set} → CreateNew type → (type → Set) → type → Set
alloc-used new used = proj₁ (proj₁ (new used))

alloc-sid : ∀ {type : Set} → CreateNew type → (type → Set) → type
alloc-sid new used = proj₂ (proj₁ (new used))

-- The id returned by an allocation is fresh with respect to the input used set.
alloc-fresh :
  ∀ {type : Set} {new : CreateNew type} {used : type → Set} →
  ¬ (used (alloc-sid new used))
alloc-fresh {type} {new} {used} with new used
... | (used′ , sid) , fresh , _ , _ = fresh

-- The allocated id belongs to the extended used set.
alloc-valid :
  ∀ {type : Set} {new : CreateNew type} {used : type → Set} →
  alloc-used new used (alloc-sid new used)
alloc-valid {type} {new} {used} with new used
... | (used′ , sid) , _ , valid , _ = valid

-- Two successive fresh-id allocations yield distinct ids: the id returned by
-- the second allocation is fresh with respect to the used set extended by the
-- first allocation, which contains the first id. Holds for both new-sid and
-- new-pid (the lemma is generic in the allocation function).
--
-- Property test: successive_allocations_are_distinct.
allocations-distinct :
  ∀ {type : Set} (new : CreateNew type) (used : type → Set) →
  alloc-sid new (alloc-used new used) ≢ alloc-sid new used
allocations-distinct new used eq =
  alloc-fresh {new = new} {used = alloc-used new used}
    (subst (alloc-used new used) (sym eq) (alloc-valid {new = new} {used = used}))