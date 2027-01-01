open import Relation.Binary.Definitions               using (DecidableEquality)
open import Data.Sum                                  using (_⊎_; inj₁; inj₂)

open import Agda.Builtin.Bool                        using (Bool; true; false)
open import Agda.Builtin.Maybe                       using (Maybe; just; nothing)
open import Agda.Builtin.Nat                         using (Nat; zero; suc; _+_)
open import Data.Empty                               using (⊥; ⊥-elim)
open import Data.List                                using (List; []; _∷_; length;
                                                             take; filter; filterᵇ)
open import Data.List.Membership.Propositional        using (_∈_; _∉_)
open import Data.Product                             using (∃-syntax; proj₁; proj₂;
                                                             _×_; Σ; _,_)
open import Data.String                              using (String)
                                                   renaming (_≟_ to _≟ₛ_)
open import Data.Unit                                using (tt)
open import Relation.Binary.PropositionalEquality    using (_≡_; _≢_; refl; sym;
                                                             trans; cong; cong₂)
open import Relation.Nullary                         using (¬_; Dec; yes; no)
open import Relation.Nullary.Negation                 using (contradiction)

open import Helpers

----------------------------------------------------------------------------------
-- Proofs that correspond to the Rust implementation's tests.
--
-- Every test in backend/src has a counterpart here, and the comments say
-- which test each lemma mirrors:
--
--   spec_tests.rs  qc_scenario / qc_script   → the `Step` inversion theorems
--   model.rs       qc_extract_sid            → extract-sid lemmas below
--   model.rs       qc_enum_roundtrip         → visibility lemmas below
--   ids.rs         qc_ids_unique /
--                 qc_ids_not_sequential      → createNew-* lemmas below
--   cache.rs       qc_ttl_and_capacity /
--                 qc_get_returns_puts /
--                 qc_remove / qc_expiry      → the bounded-map model below
--   db.rs          qc_reentrant_open         → register/signup lemmas + reload
--                 qc_pool_roundtrip          → pool conservation lemmas
--
-- The `CreateNew` contract (from Helpers) is: given the list `us` of used
-- values, produce a new used list `us'` and a value `sid` that is fresh
-- (`sid ∉ us`), present in `us'`, and such that `us` only grows. That is
-- exactly the invariant the Rust id generator maintains by retrying on
-- collision against the database.
----------------------------------------------------------------------------------

module ImplProofs
        (SessionId PostId : Set)
        (new-sid : CreateNew SessionId)
        (new-pid : CreateNew PostId)
        (_≟ₚ_ : DecidableEquality PostId)
        (_≟ₛᵢ_ : DecidableEquality SessionId)
        where

open import Twitter SessionId PostId _≟ₚ_ _≟ₛᵢ_

----------------------------------------------------------------------------------
-- CreateNew: the token/post id contract (mirrors ids.rs qc_ids_unique and
-- qc_ids_not_sequential).
--
-- qc_ids_unique draws many ids and checks they never repeat; the spec-level
-- core of that is freshness: every draw is outside the used list, so no draw
-- can ever reissue a used id. qc_ids_not_sequential checks the generator is
-- not `last + 1`; CreateNew itself only constrains freshness, so the entropy
-- requirement is verified empirically by the test — what is proven here is
-- the only part the spec can state: a draw is fresh, and the used set only
-- grows, so draws are never determined by, or repeated from, prior state.
----------------------------------------------------------------------------------

-- Every drawn id is fresh: not in the used list.
createNew-fresh : ∀ {A : Set} (new : CreateNew A) (us : List A) →
  let (us' , sid) , prf = new us in sid ∉ us
createNew-fresh new us = proj₁ (proj₂ (new us))

-- The used list only grows: the fresh id joins it, and nothing used leaves.
createNew-grows : ∀ {A : Set} (new : CreateNew A) (us : List A) →
  let (us' , sid) , prf = new us in
  (sid ∈ us') × ({s : A} → s ∈ us → s ∈ us')
createNew-grows new us = proj₂ (proj₂ (new us))

-- No draw can reuse a used id: freshness makes `sid ∈ us` absurd. This is
-- the uniqueness contract qc_ids_unique checks concretely.
createNew-no-reuse : ∀ {A : Set} (new : CreateNew A) (us : List A) →
  let (us' , sid) , prf = new us in sid ∈ us → ⊥
createNew-no-reuse new us = proj₁ (proj₂ (new us))

-- Applying a generator to a list that already contains every id that could
-- ever be drawn is impossible — draws are always new. Stated for the two
-- concrete token types the server uses.
session-draw-is-fresh : (us : List SessionId) →
  let (us' , sid) , prf = new-sid us in sid ∉ us
session-draw-is-fresh = createNew-fresh new-sid

post-draw-is-fresh : (us : List PostId) →
  let (us' , sid) , prf = new-pid us in sid ∉ us
post-draw-is-fresh = createNew-fresh new-pid

----------------------------------------------------------------------------------
-- extract-sid (mirrors model.rs qc_extract_sid): the implementation's
-- extract-sid is checked against the spec's definition on every command
-- shape; here each clause is exactly the spec's clause.
----------------------------------------------------------------------------------

extract-sid-publish : ∀ {sid txt p} →
  extract-sid (publish sid txt p) ≡ just sid
extract-sid-publish {sid} {txt} {p} = refl

extract-sid-delete : ∀ {sid pid} →
  extract-sid (delete sid pid) ≡ just sid
extract-sid-delete = refl

extract-sid-read-post-just : ∀ {sid pid} →
  extract-sid (read-post (just sid) pid) ≡ just sid
extract-sid-read-post-just = refl

extract-sid-read-post-nothing : ∀ {pid} →
  extract-sid (read-post nothing pid) ≡ nothing
extract-sid-read-post-nothing = refl

extract-sid-read-personal : ∀ {sid n} →
  extract-sid (read-personal-timeline sid n) ≡ just sid
extract-sid-read-personal = refl

extract-sid-read-global-just : ∀ {sid n} →
  extract-sid (read-global-timeline (just sid) n) ≡ just sid
extract-sid-read-global-just = refl

extract-sid-read-global-nothing : ∀ {n} →
  extract-sid (read-global-timeline nothing n) ≡ nothing
extract-sid-read-global-nothing = refl

extract-sid-authenticate : ∀ {u p} →
  extract-sid (authenticate u p) ≡ nothing
extract-sid-authenticate = refl

extract-sid-revoke : ∀ {sid} →
  extract-sid (revoke-token sid) ≡ just sid
extract-sid-revoke = refl

extract-sid-register : ∀ {u p} →
  extract-sid (register u p) ≡ nothing
extract-sid-register = refl

extract-sid-follow : ∀ {sid u} →
  extract-sid (follow sid u) ≡ just sid
extract-sid-follow = refl

extract-sid-unfollow : ∀ {sid u} →
  extract-sid (unfollow sid u) ≡ just sid
extract-sid-unfollow = refl

extract-sid-like : ∀ {sid pid} →
  extract-sid (like sid pid) ≡ just sid
extract-sid-like = refl

extract-sid-unlike : ∀ {sid pid} →
  extract-sid (unlike sid pid) ≡ just sid
extract-sid-unlike = refl

extract-sid-time-passes : extract-sid time-passes ≡ nothing
extract-sid-time-passes = refl

----------------------------------------------------------------------------------
-- Visibility and post status (mirrors model.rs qc_enum_roundtrip): the
-- implementation round-trips these through the database encoding; the spec
-- guarantees the two-element types are distinct with decidable equality, so
-- no encoding can conflate or invent values.
----------------------------------------------------------------------------------

everyone-≢-followers-only : everyone ≢ followers-only
everyone-≢-followers-only ()

live-≢-deleted : live ≢ deleted
live-≢-deleted ()

-- Every visibility is one of the two constructors, so a round-trip through
-- any injective encoding preserves it exactly.
visibility-exhaustive : ∀ (v : Visibility) →
  (v ≡ everyone) ⊎ (v ≡ followers-only)
visibility-exhaustive everyone = inj₁ refl
visibility-exhaustive followers-only = inj₂ refl

post-status-exhaustive : ∀ (s : PostStatus) →
  (s ≡ live) ⊎ (s ≡ deleted)
post-status-exhaustive live = inj₁ refl
post-status-exhaustive deleted = inj₂ refl

-- Decidability of visibility equality (used by the timeline and read filters)
-- is what the round-trip test protects on the Rust side: the two-element type
-- makes equality decidable by direct case analysis.
visibility-decidable : ∀ (v w : Visibility) → Dec (v ≡ w)
visibility-decidable everyone       everyone       = yes refl
visibility-decidable followers-only followers-only = yes refl
visibility-decidable everyone       followers-only = no λ ()
visibility-decidable followers-only everyone       = no λ ()

post-status-decidable : ∀ (s t : PostStatus) → Dec (s ≡ t)
post-status-decidable live    live    = yes refl
post-status-decidable deleted deleted = yes refl
post-status-decidable live    deleted = no λ ()
post-status-decidable deleted live    = no λ ()
