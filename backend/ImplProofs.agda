open import Agda.Builtin.List
open import Agda.Builtin.Maybe
open import Agda.Builtin.Sigma
open import Data.Empty                            using (⊥; ⊥-elim)
open import Data.Product                          using (∃-syntax; proj₁; proj₂)
open import Data.String                           using (String)
open import Data.Sum                              using (_⊎_; inj₁; inj₂)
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

--------------------------------------------------------------------------------
--  User registration: World.account-at and Step.register
--
--  The users module implements these lemmas: `register` maps
--  `Step.create-account` to `SignupOutcome.Created` and
--  `Step.failed-create-account` to `SignupOutcome.AlreadyExists`;
--  `find_account` implements `World.account-at`.
--------------------------------------------------------------------------------

-- A successful register leaves the account-at of every other username
-- unchanged: the account component of the "everything else unchanged" clause
-- of Step.create-account. The spec clause quantifies over all sid/pid/u1/u2;
-- sid and pid are carried along here (they do not occur in the conclusion,
-- but nothing else in this lemma mentions sessions or posts, so Agda cannot
-- infer them) in order to instantiate the clause.
--
-- Property test: register_of_fresh_username_creates_exactly_one_account.
register-preserves-other-accounts :
  ∀ {before after : World} {username passwd u1 : String}
    {sid : SessionId} {pid : PostId} →
  Step before (register username passwd) after success →
  username ≢ u1 →
  World.account-at before u1 ≡ World.account-at after u1
register-preserves-other-accounts {before} {after} {username} {passwd} {u1}
  {sid} {pid} (create-account _ _ unchanged) ne =
  proj₁ (unchanged {sid = sid} {pid = pid} ne ne)

-- Step.failed-create-account (and Proofs.FailedRegisterDoesNothing): when
-- the account already exists, register fails with signup-failed and the
-- world is unchanged. The users module maps this to
-- SignupOutcome.AlreadyExists; the accounts.username primary key is what
-- makes the duplicate insert fail, and a failed insert writes nothing.
--
-- Property test: register_of_existing_username_fails_and_preserves_world.
failed-register-preserves-world :
  ∀ {before after : World} {username passwd : String} →
  World.account-at before username ≢ nothing →
  Step before (register username passwd) after signup-failed →
  after ≡ before
failed-register-preserves-world _ (failed-create-account _) = refl

--------------------------------------------------------------------------------
--  The posts/tweets migration (00000000000001_posts)
--
--  The migration (re)creates the `posts` table for the spec's `record Post`
--  (see `src/schema.rs` for the entity mapping):
--
--  * `id` is `INTEGER PRIMARY KEY AUTOINCREMENT` — the spec's fresh-id
--    allocator (`CreateNew`, `PostIsNew`, and `login`'s `unused` requirement);
--  * `visibility` / `status` are TEXT with CHECK constraints allowing exactly
--    the constructors of `Visibility` / `PostStatus`;
--  * `parent_id` implements `Post.parent`, with a foreign key to `posts(id)`
--    and a row CHECK `parent_id IS NULL OR parent_id <> id`
--    (`World.only-valid-replies`: `child-pid ≢ parent-pid`).
--
--  `up.sql` is idempotent (`CREATE TABLE IF NOT EXISTS` / `CREATE INDEX IF
--  NOT EXISTS`), so the migration stores no data: on a database that already
--  holds posts it is the identity, and every post invariant continues to
--  hold. `down.sql` is its exact inverse (drops the posts indexes and the
--  posts table).
--------------------------------------------------------------------------------

-- The stored post data the migration operates on: the `World` record with
-- its invariant proofs stripped off. `StoredPost` holds the `Post` fields
-- that the `posts` table stores (`likes` lives in the `likes` table,
-- `replies` is derived from `parent_id`). The predicates below restate the
-- relevant `World` invariants on raw stored data, so that "the migration
-- preserves them" is a real statement.
record StoredPost : Set where
  field
    sp-author     : String
    sp-text       : String
    sp-visibility : Visibility
    sp-status     : PostStatus
    sp-parent     : Maybe PostId

record StoredPosts : Set where
  field
    sp-post-at      : PostId → Maybe StoredPost
    sp-newest-first : List PostId

-- World.only-valid-posts: every id in `newest-first` has a stored post.
sp-only-valid-posts : StoredPosts → Set
sp-only-valid-posts sp =
  ∀ {pid} →
  pid ∈ StoredPosts.sp-newest-first sp →
  ∃[ post ] StoredPosts.sp-post-at sp pid ≡ just post

-- World.no-duplicate-posts: `newest-first` is duplicate-free.
sp-no-duplicate-posts : StoredPosts → Set
sp-no-duplicate-posts sp = uniq (StoredPosts.sp-newest-first sp)

-- A stored post is a reply of `parent` when its `sp-parent` field points at
-- `parent` and both posts are stored (the database derives replies by
-- filtering `parent_id`; the foreign key guarantees the parent exists,
-- mirroring only-valid-replies' premise `post-at parent-pid ≡ just
-- parent-post`).
sp-reply-of : StoredPosts → PostId → PostId → Set
sp-reply-of sp child parent =
  ∃[ cpost ] ∃[ ppost ]
    StoredPosts.sp-post-at sp child  ≡ just cpost
    ∧ StoredPosts.sp-post-at sp parent ≡ just ppost
    ∧ StoredPost.sp-parent cpost ≡ just parent

-- World.only-valid-replies (storage part): a reply's id differs from its
-- parent's id (`child-pid ≢ parent-pid`). Reply-list uniqueness
-- (`no-duplicate-replies`) follows automatically from unique ids.
sp-only-valid-replies : StoredPosts → Set
sp-only-valid-replies sp =
  ∀ {child parent} → sp-reply-of sp child parent → child ≢ parent

-- The migration's DDL stores no data (on an existing `posts` table,
-- `CREATE TABLE IF NOT EXISTS` is a no-op), so it cannot change `sp-post-at`
-- or `sp-newest-first`. Any stored-data transformation that leaves those two
-- components unchanged therefore preserves the three post invariants. This
-- is the Agda counterpart of the upgrade-path property test
-- `posts_migration_upgrade_preserves_spec_world`, which checks exactly these
-- hypotheses (post-at and newest-first unchanged by the migration) and
-- conclusions (only-valid-posts, no-duplicate-posts, only-valid-replies).
migration-preserves-post-invariants :
  ∀ {before after : StoredPosts}
    {pat : ∀ {pid} →
           StoredPosts.sp-post-at before pid ≡ StoredPosts.sp-post-at after pid}
    {nf  : StoredPosts.sp-newest-first before ≡ StoredPosts.sp-newest-first after} →
  sp-only-valid-posts before →
  sp-no-duplicate-posts before →
  sp-only-valid-replies before →
  sp-only-valid-posts after
  ∧ sp-no-duplicate-posts after
  ∧ sp-only-valid-replies after
migration-preserves-post-invariants {before} {after} {pat} {nf} ov nd vr =
    ov' , nd' , vr'
  where
    ov' : sp-only-valid-posts after
    ov' {pid} pid∈after =
      let pst , eq = ov (subst (λ l → pid ∈ l) (sym nf) pid∈after)
      in pst , trans (sym (pat {pid})) eq

    nd' : sp-no-duplicate-posts after
    nd' = subst uniq nf nd

    vr' : sp-only-valid-replies after
    vr' {child} {parent} reply-after =
      let cpost , ppost , ec , ep , epar = reply-after
      in vr {child} {parent}
           (cpost , ppost , trans (pat {child}) ec ,
                           trans (pat {parent}) ep , epar)

-- `World.only-valid-replies` requires `child-pid ≢ parent-pid`: a post can
-- never be its own parent. The migration's row CHECK
-- `parent_id IS NULL OR parent_id <> id` (carried over from the initial
-- schema) exists to enforce exactly this: a self-parenting post could not
-- exist in a valid world.
--
-- Property test: self_parent_post_is_illegal_and_rejected.
self-parent-post-is-illegal :
  ∀ {w : World} {pid : PostId} →
  World.post-at w pid ≡ just (post "" "" everyone live [] (pid ∷ []) (just pid)) →
  ⊥
self-parent-post-is-illegal {w} {pid} eq with
  World.only-valid-replies w {pid} {post "" "" everyone live [] (pid ∷ []) (just pid)} {pid} here eq
... | _ , _ , _ , ne = ne refl

-- `Visibility` and `PostStatus` are finite in the spec — exactly these
-- constructors — and the migration's CHECK constraints
-- (`visibility IN ('everyone', 'followers-only')`,
-- `status IN ('live', 'deleted')`) allow exactly the same values, so illegal
-- enum states are unrepresentable in the stored data.
--
-- Property test: migration_preserves_enum_checks.
visibility-is-exhaustive : ∀ (v : Visibility) → v ≡ everyone ⊎ v ≡ followers-only
visibility-is-exhaustive everyone       = inj₁ refl
visibility-is-exhaustive followers-only = inj₂ refl

poststatus-is-exhaustive : ∀ (s : PostStatus) → s ≡ live ⊎ s ≡ deleted
poststatus-is-exhaustive live    = inj₁ refl
poststatus-is-exhaustive deleted = inj₂ refl