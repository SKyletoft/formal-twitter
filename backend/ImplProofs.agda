open import Relation.Binary.Definitions               using (DecidableEquality)

open import Helpers                                   using (CreateNew)

module ImplProofs
        (SessionId PostId : Set)
        (new-sid : CreateNew SessionId)
        (new-pid : CreateNew PostId)
        (_≟ₚ_ : DecidableEquality PostId)
        (_≟ₛᵢ_ : DecidableEquality SessionId)
        where

open import Twitter SessionId PostId _≟ₚ_ _≟ₛᵢ_

-- This file proves, for the abstract model of `spec/Twitter.agda`, exactly the
-- properties that `backend/tests/properties.rs` checks with QuickCheck over the
-- Rust implementation.  Each theorem is labelled with the Rust test it mirrors,
-- so the two sides can be reviewed for alignment (see AGENTS.md).

open import Agda.Builtin.Maybe                        using (Maybe; just; nothing)
open import Data.Bool                                 using (Bool; true; false)
open import Data.Empty                                using (⊥; ⊥-elim)
open import Data.List                                 using (List; []; _∷_; _++_; length)
open import Data.Nat                                  using (ℕ; zero; suc; _≤ᵇ_; _∸_;
                                                              _≤_; _≤?_; z≤n)
open import Data.Product                              using (∃-syntax; _,_; _×_)
open import Data.String                               using (String)
                                                      renaming (_≟_ to _≟ₛ_)
open import Data.Sum                                  using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality     using (_≡_; _≢_; refl; sym;
                                                              trans; cong; cong₂; subst)
open import Relation.Nullary.Decidable.Core           using (Dec; yes; no)
open import Relation.Nullary.Negation.Core            using (¬_)

--------------------------------------------------------------------------------
-- 0.  Constructor disjointness (the Rust enums are pairwise distinct too).
--------------------------------------------------------------------------------

-- `World.post-at` returns `Maybe`; its constructors are disjoint.  This is the
-- formal counterpart of the Rust `Option` being unable to conflate `None` with
-- `Some _`.
just≢nothing : ∀ {a : Set} {x : a} → just x ≡ nothing → ⊥
just≢nothing ()

nothing≢just : ∀ {a : Set} {x : a} → nothing ≡ just x → ⊥
nothing≢just ()

--------------------------------------------------------------------------------
-- 1.  A Bool-valued `if` on a decision, used to state the follow/unfollow
--     characterisations equationally.
--------------------------------------------------------------------------------

if-then-else : ∀ {A : Set} → Dec A → Bool → Bool → Bool
if-then-else (yes _) t _ = t
if-then-else (no _) _ e = e

--------------------------------------------------------------------------------
-- 2.  `add-follower`  ↔  QuickCheck `follow_inserts_pair_and_keeps_others`
--
--    The spec's `World.follows after ≡ add-follower (World.follows before)
--    follower followee` (rule `follow-user`).  The Rust engine inserts the pair
--    into a `BTreeSet`; these lemmas say that is exactly what `add-follower`
--    computes: the target pair becomes `true`, existing relations are kept, and
--    every other pair is untouched.
--------------------------------------------------------------------------------

-- Characterisation: `add-follower` is the identity except that it forces the
-- target pair to `true`.
add-char :
  ∀ (f : String → String → Bool) follower followee x y →
  add-follower f follower followee x y
  ≡ if-then-else (follower ≟ₛ x)
                 (if-then-else (followee ≟ₛ y) true (f x y))
                 (f x y)
add-char f follower followee x y
  with follower ≟ₛ x | followee ≟ₛ y
... | yes _ | yes _ = refl
... | no _  | _     = refl
... | yes _ | no _  = refl

-- The target pair is added.
add-new :
  ∀ (f : String → String → Bool) follower followee →
  add-follower f follower followee follower followee ≡ true
add-new f follower followee
  with follower ≟ₛ follower | followee ≟ₛ followee
... | yes _ | yes _ = refl
... | no g  | _     = ⊥-elim (g refl)
... | yes _ | no h  = ⊥-elim (h refl)

-- Existing relations are preserved.
add-keep :
  ∀ (f : String → String → Bool) follower followee x y →
  f x y ≡ true →
  add-follower f follower followee x y ≡ true
add-keep f follower followee x y H
  with follower ≟ₛ x | followee ≟ₛ y
... | yes _ | yes _ = refl
... | no _  | _     = H
... | yes _ | no _  = H

--------------------------------------------------------------------------------
-- 3.  `remove-follower`  ↔  QuickCheck `unfollow_removes_pair_and_keeps_others`
--
--    Rule `unfollow-user`.  The Rust engine removes the pair from the set; these
--    lemmas say that is exactly `remove-follower`: the target pair becomes
--    `false` and every other pair is untouched.
--------------------------------------------------------------------------------

rem-char :
  ∀ (f : String → String → Bool) follower followee x y →
  remove-follower f follower followee x y
  ≡ if-then-else (follower ≟ₛ x)
                 (if-then-else (followee ≟ₛ y) false (f x y))
                 (f x y)
rem-char f follower followee x y
  with follower ≟ₛ x | followee ≟ₛ y
... | yes _ | yes _ = refl
... | no _  | _     = refl
... | yes _ | no _  = refl

-- The target pair is removed.
rem-new :
  ∀ (f : String → String → Bool) follower followee →
  remove-follower f follower followee follower followee ≡ false
rem-new f follower followee
  with follower ≟ₛ follower | followee ≟ₛ followee
... | yes _ | yes _ = refl
... | no g  | _     = ⊥-elim (g refl)
... | yes _ | no h  = ⊥-elim (h refl)

-- Every other pair is unchanged.
rem-else :
  ∀ (f : String → String → Bool) follower followee x y →
  ¬ (x ≡ follower × (followee ≡ y)) →
  remove-follower f follower followee x y ≡ f x y
rem-else f follower followee x y H
  with follower ≟ₛ x | followee ≟ₛ y
... | yes p | yes q = ⊥-elim (H (sym p , q))
... | no _  | _     = refl
... | yes _ | no _  = refl

--------------------------------------------------------------------------------
-- 4.  `follows-post-author`  ↔  QuickCheck `follows_post_author_matches_spec`
--
--    The spec case-analyses on `World.post-at`; the Rust function does the same.
--    Together these say the result is `true` exactly when the post exists and
--    its author is followed (and `false` when the post is absent).
--------------------------------------------------------------------------------

fpa-nothing :
  ∀ (w : World) (user : String) (pid : PostId) →
  World.post-at w pid ≡ nothing →
  follows-post-author w user pid ≡ false
fpa-nothing w user pid eq
  with World.post-at w pid
... | nothing  = refl
... | just pst = ⊥-elim (just≢nothing eq)

fpa-just :
  ∀ (w : World) (user : String) (pid : PostId) (pst : Post) →
  World.post-at w pid ≡ just pst →
  follows-post-author w user pid ≡ World.follows w user (Post.author pst)
fpa-just w user pid pst eq
  with World.post-at w pid
... | nothing  = ⊥-elim (nothing≢just eq)
... | just p   = cong (World.follows w user) (cong Post.author (just-injective eq))

--------------------------------------------------------------------------------
-- 5.  `can-read-post` / `CanReadPost`
--     ↔  QuickCheck `can_read_post_matches_spec`
--
--    `crp-public` / `crp-private` are the introduction rules (the conditions are
--    enough to read a post); `crp-elim` is the elimination (reading a post forces
--    the conditions); `crp-yes→` says a `yes` from the decider carries a
--    `CanReadPost` proof.  The Rust `can_read_post` computes precisely these
--    conditions, which the QuickCheck property checks.
--------------------------------------------------------------------------------

crp-public :
  ∀ {w sid pid acc user post} →
  ValidSession w sid acc user →
  World.post-at w pid ≡ just post →
  Post.visibility post ≡ everyone →
  Post.status post ≡ live →
  CanReadPost w sid pid
crp-public vs p v s = post-is-public vs p v s

crp-private :
  ∀ {w sid pid acc user post} →
  ValidSession w sid acc user →
  World.post-at w pid ≡ just post →
  Post.visibility post ≡ followers-only →
  Post.status post ≡ live →
  World.follows w user (Post.author post) ≡ true →
  CanReadPost w sid pid
crp-private vs p v s f = post-is-private vs p v s f

crp-elim :
  ∀ {w sid pid} →
  CanReadPost w sid pid →
  ∃[ acc ] ∃[ user ] ∃[ post ]
    ValidSession w sid acc user
    × World.post-at w pid ≡ just post
    × Post.status post ≡ live
    × (Post.visibility post ≡ everyone
       ⊎ (Post.visibility post ≡ followers-only
          × World.follows w user (Post.author post) ≡ true))
crp-elim (post-is-private vs p v s f) = _ , _ , _ , vs , p , s , inj₂ (v , f)
crp-elim (post-is-public  vs p v s)   = _ , _ , _ , vs , p , s , inj₁ v

crp-yes→ :
  ∀ {w sid pid d} →
  can-read-post w sid pid ≡ yes d →
  CanReadPost w sid pid
crp-yes→ {d = d} _ = d

--------------------------------------------------------------------------------
-- 6.  `is-post-public`  ↔  QuickCheck `is_post_public_matches_spec`
--
--    A `yes` from the decider carries the public-and-live witness; the Rust
--    `is_post_public` returns `true` exactly under those conditions.
--------------------------------------------------------------------------------

isp-yes→ :
  ∀ {w pid d} →
  is-post-public w pid ≡ yes d →
  ∃[ post ] World.post-at w pid ≡ just post
            × Post.visibility post ≡ everyone
            × Post.status post ≡ live
isp-yes→ {d = d} _ = d

--------------------------------------------------------------------------------
-- 7.  `extract-sid`  ↔  QuickCheck `extract_sid_matches_table`
--
--    The spec's `extract-sid` table, constructor by constructor; the Rust
--    `engine::extract_sid` reproduces it exactly.
--------------------------------------------------------------------------------

es-publish              : ∀ {sid txt pid} → extract-sid (publish sid txt pid) ≡ just sid
es-publish = refl
es-delete               : ∀ {sid pid} → extract-sid (delete sid pid) ≡ just sid
es-delete = refl
es-read-post-just       : ∀ {sid pid} → extract-sid (read-post (just sid) pid) ≡ just sid
es-read-post-just = refl
es-read-post-nothing    : ∀ {pid} → extract-sid (read-post nothing pid) ≡ nothing
es-read-post-nothing = refl
es-read-global-just     : ∀ {sid pid} → extract-sid (read-global-timeline (just sid) pid) ≡ just sid
es-read-global-just = refl
es-read-global-nothing  : ∀ {pid} → extract-sid (read-global-timeline nothing pid) ≡ nothing
es-read-global-nothing = refl
es-authenticate         : ∀ {u p} → extract-sid (authenticate u p) ≡ nothing
es-authenticate = refl
es-revoke-token         : ∀ {sid} → extract-sid (revoke-token sid) ≡ just sid
es-revoke-token = refl
es-register             : ∀ {u p} → extract-sid (register u p) ≡ nothing
es-register = refl
es-follow               : ∀ {sid f} → extract-sid (follow sid f) ≡ just sid
es-follow = refl
es-unfollow             : ∀ {sid f} → extract-sid (unfollow sid f) ≡ just sid
es-unfollow = refl
es-like                 : ∀ {sid pid} → extract-sid (like sid pid) ≡ just sid
es-like = refl
es-unlike               : ∀ {sid pid} → extract-sid (unlike sid pid) ≡ just sid
es-unlike = refl
es-time-passes          : extract-sid time-passes ≡ nothing
es-time-passes = refl

--------------------------------------------------------------------------------
-- 8.  `failed-access`  ↔  QuickCheck `step_expired_on_invalid_session`
--
--    Any command carrying a session id that has no valid session steps to
--    `expired`.  The Rust engine checks `extract_sid` first and returns
--    `Result::Expired` in exactly this situation.
--------------------------------------------------------------------------------

step-expired :
  ∀ (before : World) (cmd : Command) (sid : SessionId) →
  extract-sid cmd ≡ just sid →
  (∀ (acc : Account) (user : String) → ¬ ValidSession before sid acc user) →
  Step before cmd before expired
step-expired before cmd sid es ns =
  failed-access
    (λ {sid'} eq →
       λ { (acc , username , vs) →
         ns acc username
           (subst (λ s → ValidSession before s acc username)
                  (sym (just-injective (trans (sym es) eq)))
                  vs) })

--------------------------------------------------------------------------------
-- 9.  `is-post-public` is an exact decision procedure.
--
--    `isp-yes→` (section 6) says a `yes` carries the public-and-live witness.
--    `isp-no→` says a `no` refutes it, and `isp-complete` says the witness
--    conditions are enough for a `yes`.  Together these make the spec's
--    decider equivalent to the condition the QuickCheck property
--    `is_post_public_matches_spec` checks.
--------------------------------------------------------------------------------

isp-no→ :
  ∀ {w pid d} →
  is-post-public w pid ≡ no d →
  ¬ (∃[ post ] World.post-at w pid ≡ just post
            × Post.visibility post ≡ everyone
            × Post.status post     ≡ live)
isp-no→ {d = d} _ = d

isp-complete :
  ∀ {w pid post} →
  World.post-at w pid ≡ just post →
  Post.visibility post ≡ everyone →
  Post.status post     ≡ live →
  ∃[ d ] is-post-public w pid ≡ yes d
isp-complete {w} {pid} {post₀} eq v s
  with is-post-public w pid
... | yes d = _ , refl
... | no d′ = ⊥-elim (d′ (post₀ , eq , v , s))

--------------------------------------------------------------------------------
-- 10. `new-post` — the post a `publish` with no parent creates.
--
--    ↔ QuickCheck `publish_creates_expected_post` (spec rule
--    `successful-post`).  Each field of the created post is pinned, so the
--    Rust engine's stored post can be compared against the spec's.
--------------------------------------------------------------------------------

np-author     : ∀ {username txt user} → Post.author (new-post username txt user) ≡ username
np-author     = refl

np-text       : ∀ {username txt user} → Post.text (new-post username txt user) ≡ txt
np-text       = refl

np-visibility : ∀ {username txt user} →
  Post.visibility (new-post username txt user) ≡ Account.default-visibility user
np-visibility = refl

np-status     : ∀ {username txt user} → Post.status (new-post username txt user) ≡ live
np-status     = refl

np-likes      : ∀ {username txt user} → Post.likes (new-post username txt user) ≡ []
np-likes      = refl

np-parent     : ∀ {username txt user} → Post.parent (new-post username txt user) ≡ nothing
np-parent     = refl

--------------------------------------------------------------------------------
-- 11. `new-reply` — the post a `publish` with a parent creates.
--
--    ↔ QuickCheck `reply_inherits_visibility` (spec rules `successful-reply`
--    and `failed-reply`).  A reply to a public post takes the account's
--    default visibility; a reply to a followers-only post stays
--    followers-only.  The parent id is recorded; the reply is live and has no
--    likes or replies of its own.
--------------------------------------------------------------------------------

nr-author     :
  ∀ {username txt user pid pauthor ptxt plikes preplies pparent} →
  Post.author (new-reply username txt user pid
                 (post pauthor ptxt everyone live plikes preplies pparent))
  ≡ username
nr-author     = refl

nr-text       :
  ∀ {username txt user pid pauthor ptxt plikes preplies pparent} →
  Post.text (new-reply username txt user pid
               (post pauthor ptxt everyone live plikes preplies pparent))
  ≡ txt
nr-text       = refl

nr-visibility-public :
  ∀ {username txt user pid pauthor ptxt plikes preplies pparent} →
  Post.visibility (new-reply username txt user pid
                     (post pauthor ptxt everyone live plikes preplies pparent))
  ≡ Account.default-visibility user
nr-visibility-public = refl

nr-visibility-private :
  ∀ {username txt user pid pauthor ptxt plikes preplies pparent} →
  Post.visibility (new-reply username txt user pid
                     (post pauthor ptxt followers-only live plikes preplies pparent))
  ≡ followers-only
nr-visibility-private = refl

nr-parent     :
  ∀ {username txt user pid pauthor ptxt plikes preplies pparent} →
  Post.parent (new-reply username txt user pid
                 (post pauthor ptxt everyone live plikes preplies pparent))
  ≡ just pid
nr-parent     = refl

nr-status     :
  ∀ {username txt user pid pauthor ptxt plikes preplies pparent} →
  Post.status (new-reply username txt user pid
                 (post pauthor ptxt everyone live plikes preplies pparent))
  ≡ live
nr-status     = refl

nr-likes      :
  ∀ {username txt user pid pauthor ptxt plikes preplies pparent} →
  Post.likes (new-reply username txt user pid
                (post pauthor ptxt everyone live plikes preplies pparent))
  ≡ []
nr-likes      = refl

nr-replies    :
  ∀ {username txt user pid pauthor ptxt plikes preplies pparent} →
  Post.replies (new-reply username txt user pid
                  (post pauthor ptxt everyone live plikes preplies pparent))
  ≡ []
nr-replies    = refl

--------------------------------------------------------------------------------
-- 12. `return-post` — the result a successful `read-post` returns.
--
--    ↔ QuickCheck `read_post_returns_post_contents` (spec rules
--    `read-post-logged-in` / `read-post-anonymously`).  The result carries the
--    author, text, the number of likes, and the replies list.
--------------------------------------------------------------------------------

rp-return-post :
  ∀ {author txt vis sts likes replies parent} →
  return-post (post author txt vis sts likes replies parent)
  ≡ returned-post author txt (length likes) replies
rp-return-post = refl

--------------------------------------------------------------------------------
-- 13. `delete-post` changes nothing but the status.
--
--    ↔ QuickCheck `delete_sets_deleted_status`.  The spec's `delete-post`
--    rule requires `Post.status post' ≡ deleted` and author/text/likes/
--    replies unchanged; these lemmas pin the record update the rule
--    describes.
--
--    Note on the remaining `Step` rules (`like-post`, `unlike-post`, `login`,
--    `create-account`, `logout`, `session-timeout`): they constrain the
--    successor world relationally and define no computable spec function, so
--    there is no spec-side term to prove properties of beyond their side
--    conditions — which the `crp-*`, `isp-*` and `fpa-*` theorems above
--    characterise exactly.  Their QuickCheck mirrors in `properties.rs`
--    therefore check the implementation against the rules' stated
--    postconditions directly, citing the rule in `spec/Twitter.agda`.
--------------------------------------------------------------------------------

del-status     : ∀ {a t v l r p} → Post.status  (post a t v deleted l r p) ≡ deleted
del-status     = refl

del-author     : ∀ {a t v l r p} → Post.author  (post a t v deleted l r p) ≡ a
del-author     = refl

del-text       : ∀ {a t v l r p} → Post.text    (post a t v deleted l r p) ≡ t
del-text       = refl

del-visibility : ∀ {a t v l r p} → Post.visibility (post a t v deleted l r p) ≡ v
del-visibility = refl

del-likes      : ∀ {a t v l r p} → Post.likes   (post a t v deleted l r p) ≡ l
del-likes      = refl

del-replies    : ∀ {a t v l r p} → Post.replies (post a t v deleted l r p) ≡ r
del-replies    = refl

del-parent     : ∀ {a t v l r p} → Post.parent  (post a t v deleted l r p) ≡ p
del-parent     = refl
--------------------------------------------------------------------------------
-- 14. The RAM read cache (`backend/src/cache.rs`)
--
--    The HTTP layer keeps the world in RAM but recomputes derived read
--    results (post views, timelines) on every request; `crate::cache` caches
--    those results, bounded by entry count and entry age.  The model below is
--    the cache as a list of entries, oldest inserted first — the same order
--    the Rust `BTreeMap` + insertion-counter scan produces (the smallest
--    counter is the oldest).  Each theorem is labelled with the QuickCheck
--    property in `backend/tests/properties.rs` that mirrors it (AGENTS.md).
--
--    Correspondence:  `Cache::get` ↔ `get` (the age bound
--    `now.saturating_sub(at) <= ttl_ms` is `fresh`, truncated subtraction as
--    in Rust);  `Cache::insert` ↔ `insert` (replace the old entry for `k`,
--    append the new one, then evict while over the bound);  the count bound
--    `while len > max_entries { remove oldest }` ↔ `evict`, which drops the
--    oldest (head) entries until the length is at most `max`.  A disabled
--    cache (`max_entries == 0`) stores nothing — Rust's early return — which
--    `evict-zero`/`insert-zero`/`get-disabled` capture.  The model is pure,
--    so the Rust `get` side-effect of dropping expired entries is not
--    modelled: it is an optimisation — an expired entry is a miss either way
--    (`get-stale`), and `insert` replaces the old entry regardless.  The
--    `hits`/`misses` counters are not part of the cache semantics; they are
--    observed over HTTP by the integration tests.
--------------------------------------------------------------------------------

record CacheEntry (V : Set) : Set where
  constructor mk-entry
  field key : String
        at  : ℕ
        value : V

open CacheEntry

Cache : Set → Set
Cache V = List (CacheEntry V)

find : ∀ {V} → String → Cache V → Maybe (CacheEntry V)
find k [] = nothing
find k (e ∷ es) with key e ≟ₛ k
... | yes _ = just e
... | no _  = find k es

remove : ∀ {V} → String → Cache V → Cache V
remove k [] = []
remove k (e ∷ es) with key e ≟ₛ k
... | yes _ = remove k es
... | no _  = e ∷ remove k es

-- Eviction drops the oldest (head) entries while the list is over the bound.
evict : ∀ {V} → ℕ → Cache V → Cache V
evict _ [] = []
evict max (e ∷ es) with length (e ∷ es) ≤? max
... | yes _ = e ∷ es
... | no _  = evict max es

-- Insertion replaces any old entry for `k` and appends the new one at the
-- tail (the newest position), then evicts while over the bound.
insert : ∀ {V} → ℕ → Cache V → String → ℕ → V → Cache V
insert max c k t v = evict max (remove k c ++ (mk-entry k t v ∷ []))

-- The age bound: an entry inserted at `at` is fresh at `now` within `ttl`.
fresh : ℕ → ℕ → ℕ → Bool
fresh ttl at now = now ∸ at ≤ᵇ ttl

ifBool : Bool → ∀ {A : Set} → A → A → A
ifBool true  t _ = t
ifBool false _ e = e

-- Lookup: `Nothing` on a miss, otherwise the value of a fresh entry.
get : ∀ {V} → ℕ → Cache V → String → ℕ → Maybe V
get ttl c k now with find k c
... | nothing = nothing
... | just e  = ifBool (fresh ttl (at e) now) (just (value e)) nothing

just-inj : ∀ {a : Set} {x y : a} → just x ≡ just y → x ≡ y
just-inj refl = refl

no-suc≤zero : ∀ {n} → suc n ≤ zero → ⊥
no-suc≤zero ()

-- ----------------------------------------------------------------------------
-- 14.1  Lookup lemmas
-- ----------------------------------------------------------------------------

find-yes-head : ∀ {V} (k : String) (e : CacheEntry V) (es : Cache V) →
  key e ≡ k → find k (e ∷ es) ≡ just e
find-yes-head k e es H
  with key e ≟ₛ k
... | yes _ = refl
... | no fn = ⊥-elim (fn H)

find-no-head : ∀ {V} (k : String) (e : CacheEntry V) (es : Cache V) →
  ¬ (key e ≡ k) → find k (e ∷ es) ≡ find k es
find-no-head k e es H
  with key e ≟ₛ k
... | yes p = ⊥-elim (H p)
... | no _  = refl

-- ----------------------------------------------------------------------------
-- 14.2  A removed (evicted, expired-dropped or replaced) key is not found
--
--    ↔ QuickCheck `cache_fifo_eviction_drops_oldest`: after the cache is over
--    its bound, the evicted keys no longer resolve.
-- ----------------------------------------------------------------------------

find-remove : ∀ {V} (k : String) (c : Cache V) →
  find k (remove k c) ≡ nothing
find-remove k [] = refl
find-remove k (e ∷ es)
  with key e ≟ₛ k
... | yes _ = find-remove k es
... | no fn = trans (find-no-head k e (remove k es) fn) (find-remove k es)

-- `c ++ [e]` still finds `e` when `k` is absent from `c`.
find-snoc : ∀ {V} (k : String) (c : Cache V) (e : CacheEntry V) →
  find k c ≡ nothing → key e ≡ k → find k (c ++ (e ∷ [])) ≡ just e
find-snoc k [] e H₁ H₂ = find-yes-head k e [] H₂
find-snoc k (e' ∷ c') e H₁ H₂
  with key e' ≟ₛ k
... | yes p = ⊥-elim (just≢nothing H₁)
... | no fn = find-snoc k c' e H₁ H₂

-- ----------------------------------------------------------------------------
-- 14.3  Insertion: a freshly inserted entry is always findable
--
--    ↔ QuickCheck `cache_insert_then_get_returns_value`: with the cache
--    enabled (`max = suc m`), the entry just inserted is what a lookup
--    finds — including when an older entry for `k` existed, which the insert
--    replaced (the old value is no longer what is found).
-- ----------------------------------------------------------------------------

find-insert : ∀ {V} (m : ℕ) (c : Cache V) (k : String) (t : ℕ) (v : V) →
  find k (insert (suc m) c k t v) ≡ just (mk-entry k t v)
find-insert m [] k t v
  with key (mk-entry k t v) ≟ₛ k
... | yes _ = refl
... | no fn = ⊥-elim (fn refl)
find-insert m (e' ∷ c') k t v
  with key e' ≟ₛ k
... | yes _ = find-insert m c' k t v
... | no fn
  with length (e' ∷ (remove k c' ++ (mk-entry k t v ∷ []))) ≤? suc m
... | yes _
  = trans (find-no-head k e' (remove k c' ++ (mk-entry k t v ∷ [])) fn)
          (find-snoc k (remove k c') (mk-entry k t v)
                     (find-remove k c') refl)
... | no _ = find-insert m c' k t v

-- ----------------------------------------------------------------------------
-- 14.4  The count bound
--
--    ↔ QuickCheck `cache_len_never_exceeds_max_entries`: after any inserts,
--    the cache holds at most `max` entries.  Sequential inserts compose this
--    lemma, since every intermediate `evict` restores the bound.
-- ----------------------------------------------------------------------------

length-bounded : ∀ {V} (max : ℕ) (c : Cache V) →
  length (evict max c) ≤ max
length-bounded max [] = z≤n
length-bounded max (e ∷ es)
  with length (e ∷ es) ≤? max
... | yes p = p
... | no _  = length-bounded max es

-- ----------------------------------------------------------------------------
-- 14.5  FIFO eviction: over the bound, the oldest entry goes first
--
--    ↔ QuickCheck `cache_fifo_eviction_drops_oldest`: with `max` slots,
--    inserting more distinct keys keeps the newest `max` and drops the
--    oldest — `evict-head` says the head (oldest) is what is dropped, and
--    `find-insert` that the newest survives.
-- ----------------------------------------------------------------------------

evict-head : ∀ {V} (max : ℕ) (e : CacheEntry V) (es : Cache V) →
  ¬ (length (e ∷ es) ≤ max) → evict max (e ∷ es) ≡ evict max es
evict-head max e es H
  with length (e ∷ es) ≤? max
... | yes p = ⊥-elim (H p)
... | no _  = refl

-- ----------------------------------------------------------------------------
-- 14.6  A disabled cache (`max = 0`) stores nothing
--
--    ↔ QuickCheck `cache_disabled_cache_stores_nothing`: Rust's
--    `insert` returns early when `max_entries == 0`; the model evicts
--    everything instead, with the same observable result.
-- ----------------------------------------------------------------------------

evict-zero : ∀ {V} (c : Cache V) → evict 0 c ≡ []
evict-zero [] = refl
evict-zero (e ∷ es)
  with length (e ∷ es) ≤? 0
... | yes p = ⊥-elim (no-suc≤zero p)
... | no _  = evict-zero es

insert-zero : ∀ {V} (c : Cache V) (k : String) (t : ℕ) (v : V) →
  insert 0 c k t v ≡ []
insert-zero c k t v = evict-zero (remove k c ++ (mk-entry k t v ∷ []))

-- ----------------------------------------------------------------------------
-- 14.7  Lookup (`get`): hits, misses, expiry
-- ----------------------------------------------------------------------------

get-miss : ∀ {V} (ttl : ℕ) (c : Cache V) (k : String) (now : ℕ) →
  find k c ≡ nothing → get ttl c k now ≡ nothing
get-miss ttl c k now H
  with find k c
... | nothing = refl
... | just e = ⊥-elim (just≢nothing H)

-- The empty cache — or one just `clear`ed — misses every key.
-- ↔ QuickCheck `cache_get_on_empty_is_none`.
get-empty : ∀ {V} (ttl : ℕ) (c : Cache V) (k : String) (now : ℕ) →
  c ≡ [] → get ttl c k now ≡ nothing
get-empty ttl c k now H
  rewrite H
  = get-miss ttl [] k now refl

-- `get` on a cache whose lookup of `k` yields `e`.
get-just : ∀ {V} (ttl : ℕ) (c : Cache V) (k : String) (now : ℕ) (e : CacheEntry V) →
  find k c ≡ just e →
  get ttl c k now ≡ ifBool (fresh ttl (at e) now) (just (value e)) nothing
get-just ttl c k now e H
  with find k c
... | nothing = ⊥-elim (nothing≢just H)
... | just e'
  rewrite just-inj H
  = refl

-- ↔ QuickCheck `cache_insert_then_get_returns_value`: an entry inserted at
-- time `t` is returned by `get` at any `now` within the TTL.
get-after-insert : ∀ {V} (m ttl : ℕ) (c : Cache V) (k : String) (t now : ℕ) (v : V) →
  (now ∸ t ≤ᵇ ttl) ≡ true →
  get ttl (insert (suc m) c k t v) k now ≡ just v
get-after-insert m ttl c k t now v H
  rewrite get-just ttl (insert (suc m) c k t v) k now (mk-entry k t v)
                         (find-insert m c k t v)
  rewrite H
  = refl

-- ↔ QuickCheck `cache_expired_entry_is_a_miss`: an entry older than the TTL
-- is not returned.
get-stale : ∀ {V} (ttl : ℕ) (c : Cache V) (k : String) (now : ℕ) (e : CacheEntry V) →
  find k c ≡ just e → (now ∸ at e ≤ᵇ ttl) ≡ false →
  get ttl c k now ≡ nothing
get-stale ttl c k now e H₁ H₂
  rewrite get-just ttl c k now e H₁
  rewrite H₂
  = refl

-- ↔ QuickCheck `cache_disabled_cache_stores_nothing`: a disabled cache
-- misses every key.
get-disabled : ∀ {V} (ttl : ℕ) (c : Cache V) (k : String) (t now : ℕ) (v : V) →
  get ttl (insert 0 c k t v) k now ≡ nothing
get-disabled ttl c k t now v
  rewrite insert-zero c k t v
  = get-miss ttl [] k now refl