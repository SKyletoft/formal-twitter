open import Agda.Builtin.Bool
open import Agda.Builtin.List                           using (List; []; _∷_)
open import Agda.Builtin.Maybe
open import Agda.Builtin.String

open import Data.Empty                            using (⊥; ⊥-elim)
open import Data.Product                          using (Σ; ∃-syntax; proj₁; proj₂; _,_)
open import Data.Unit                             using (⊤; tt)
open import Relation.Binary.Definitions           using (DecidableEquality)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans;
                                                         cong; subst)
open import Relation.Nullary.Decidable.Core       using (Dec; yes; no)
open import Relation.Nullary.Negation.Core        using (¬_)

open import Helpers
open import Lemmas                                 using (nothing≢just; ∈[]; ∉-head;
                                                         ∉-tail; ∉-prepend)

module ImplProofs
        (SessionId PostId : Set)
        (new-sid : CreateNew SessionId)
        (new-pid : CreateNew PostId)
        (_≟ₚ_ : DecidableEquality PostId)
        (_≟ₛᵢ_ : DecidableEquality SessionId)
        where

open import Twitter SessionId PostId new-sid new-pid _≟ₚ_ _≟ₛᵢ_

--------------------------------------------------------------------------------
--                            INVARIANT CONSEQUENCES                            --
--------------------------------------------------------------------------------

just≢nothing : ∀ {a : Set} {x : a} → just x ≢ nothing
just≢nothing ()

revoked≢unused : revoked ≢ unused
revoked≢unused ()

revoked≢active : ∀ {user} → revoked ≢ active user
revoked≢active ()

unused≢active : ∀ {user} → unused ≢ active user
unused≢active ()

-- The conditions checked by `World::validate`, named after the Agda record
-- fields of `World`.
record WorldInvariants (w : World) : Set₁ where
  field
    used-post-sound :
      ∀ {pid} →
      pid ∈ World.used-post-ids w →
      World.post-at w pid ≢ nothing
    used-post-complete :
      ∀ {pid} →
      pid ∉ World.used-post-ids w →
      World.post-at w pid ≡ nothing
    used-session-sound :
      ∀ {sid} →
      sid ∈ World.used-session-ids w →
      World.session-at w sid ≢ unused
    used-session-complete :
      ∀ {sid} →
      sid ∉ World.used-session-ids w →
      World.session-at w sid ≡ unused
    valid-sessions :
      ∀ {sid username} →
      World.session-at w sid ≡ active username →
      ∃[ acc ] World.account-at w username ≡ just acc
    valid-posts :
      ∀ {pid} →
      pid ∈ World.newest-first w →
      ∃[ post ] World.post-at w pid ≡ just post
    valid-replies :
      ∀ {parent-pid parent-post child-pid} →
      child-pid ∈ Post.replies parent-post →
      World.post-at w parent-pid ≡ just parent-post →
      ∃[ child-post ]
        World.post-at w child-pid ≡ just child-post
        ∧ Post.parent child-post ≡ just parent-pid
        ∧ child-pid ≢ parent-pid
    unique-replies :
      ∀ {pid post} →
      World.post-at w pid ≡ just post →
      uniq (Post.replies post)
    unique-likes :
      ∀ {pid post} →
      World.post-at w pid ≡ just post →
      uniq (Post.likes post)
    unique-posts :
      uniq (World.newest-first w)

world-invariants : (w : World) → WorldInvariants w
world-invariants w = record
  { used-post-sound = λ { {pid} → proj₁ (World.only-used-pids w {pid}) }
  ; used-post-complete = λ { {pid} → proj₂ (World.only-used-pids w {pid}) }
  ; used-session-sound = λ { {sid} → proj₁ (World.only-used-sids w {sid}) }
  ; used-session-complete = λ { {sid} → proj₂ (World.only-used-sids w {sid}) }
  ; valid-sessions = λ { {sid} {username} → World.only-valid-sessions w }
  ; valid-posts = λ { {pid} → World.only-valid-posts w }
  ; valid-replies = λ { {parent-pid} {parent-post} {child-pid} →
                        World.only-valid-replies w }
  ; unique-replies = λ { {pid} {p} → World.no-duplicate-replies w }
  ; unique-likes = λ { {pid} {p} → World.no-duplicate-likes w }
  ; unique-posts = World.no-duplicate-posts w
  }

-- `prop_try_new_accepts_iff_reference_invariants` and
-- `prop_valid_worlds_are_accepted`: every spec world satisfies all invariant
-- conditions.
only-used-pids-sound :
  (w : World) {pid : PostId} →
  pid ∈ World.used-post-ids w →
  World.post-at w pid ≢ nothing
only-used-pids-sound w = WorldInvariants.used-post-sound (world-invariants w)

only-used-pids-complete :
  (w : World) {pid : PostId} →
  pid ∉ World.used-post-ids w →
  World.post-at w pid ≡ nothing
only-used-pids-complete w = WorldInvariants.used-post-complete (world-invariants w)

only-used-sids-sound :
  (w : World) {sid : SessionId} →
  sid ∈ World.used-session-ids w →
  World.session-at w sid ≢ unused
only-used-sids-sound w = WorldInvariants.used-session-sound (world-invariants w)

only-used-sids-complete :
  (w : World) {sid : SessionId} →
  sid ∉ World.used-session-ids w →
  World.session-at w sid ≡ unused
only-used-sids-complete w =
  WorldInvariants.used-session-complete (world-invariants w)

-- `only_valid_sessions_rejects_active_session_without_account` and
-- `prop_defect_only_valid_sessions_rejected`.
only-valid-sessions-sound :
  (w : World) {sid : SessionId} {username : String} →
  World.session-at w sid ≡ active username →
  ∃[ acc ] World.account-at w username ≡ just acc
only-valid-sessions-sound w =
  WorldInvariants.valid-sessions (world-invariants w)

-- `only_valid_posts_rejects_unknown_timeline_post` and
-- `prop_defect_only_valid_posts_rejected`.
only-valid-posts-sound :
  (w : World) {pid : PostId} →
  pid ∈ World.newest-first w →
  ∃[ post ] World.post-at w pid ≡ just post
only-valid-posts-sound w = WorldInvariants.valid-posts (world-invariants w)

-- `only_valid_replies_rejects_missing_child`,
-- `only_valid_replies_rejects_child_with_wrong_parent`,
-- `only_valid_replies_rejects_self_reply`, and
-- `prop_defect_only_valid_replies_rejected`.
only-valid-replies-sound :
  (w : World) {parent-pid child-pid : PostId} {parent-post : Post} →
  child-pid ∈ Post.replies parent-post →
  World.post-at w parent-pid ≡ just parent-post →
  ∃[ child-post ]
    World.post-at w child-pid ≡ just child-post
    ∧ Post.parent child-post ≡ just parent-pid
    ∧ child-pid ≢ parent-pid
only-valid-replies-sound w =
  WorldInvariants.valid-replies (world-invariants w)

-- `no_duplicate_replies_rejected` and
-- `prop_defect_no_duplicate_replies_rejected`.
no-duplicate-replies-sound :
  (w : World) {pid : PostId} {post : Post} →
  World.post-at w pid ≡ just post →
  uniq (Post.replies post)
no-duplicate-replies-sound w =
  WorldInvariants.unique-replies (world-invariants w)

-- `no_duplicate_likes_rejected` and
-- `prop_defect_no_duplicate_likes_rejected`.
no-duplicate-likes-sound :
  (w : World) {pid : PostId} {post : Post} →
  World.post-at w pid ≡ just post →
  uniq (Post.likes post)
no-duplicate-likes-sound w =
  WorldInvariants.unique-likes (world-invariants w)

-- `no_duplicate_posts_rejected` and
-- `prop_defect_no_duplicate_posts_rejected`.
no-duplicate-posts-sound :
  (w : World) → uniq (World.newest-first w)
no-duplicate-posts-sound w =
  WorldInvariants.unique-posts (world-invariants w)

-- `only_used_sids_rejects_stored_unused_session` and
-- `prop_defect_only_used_sids_rejected`: an unused session is never among the
-- used session ids.
unused-session-not-used :
  (w : World) {sid : SessionId} →
  World.session-at w sid ≡ unused →
  sid ∉ World.used-session-ids w
unused-session-not-used w {sid} eq m∈ =
  only-used-sids-sound w m∈ eq

-- `prop_only_used_pids_matches_post_presence` is the conjunction of
-- `only-used-pids-sound` and `only-used-pids-complete` above.

--------------------------------------------------------------------------------
--                              EMPTY WORLD                                   --
--------------------------------------------------------------------------------

empty-post-ids : List PostId
empty-post-ids = []

empty-session-ids : List SessionId
empty-session-ids = []

-- `empty_world_validates`: the empty world satisfies every invariant.
empty-world : World
empty-world = world
  (λ _ → nothing)
  (λ _ → unused)
  (λ _ → nothing)
  (λ _ _ → false)
  []
  empty-post-ids
  empty-session-ids
  (λ { {pid} → (λ m∈ → ⊥-elim (∈[] m∈)) , (λ _ → refl) })
  (λ { {sid} → (λ m∈ → ⊥-elim (∈[] m∈)) , (λ _ → refl) })
  (λ { {sid} {username} → λ () })
  (λ { {pid} m∈ → ⊥-elim (∈[] m∈) })
  (λ { {parent-pid} {parent-post} {child-pid} _ eq →
       ⊥-elim (nothing≢just eq) })
  (λ { {pid} {p} eq → ⊥-elim (nothing≢just eq) })
  (λ { {pid} {p} eq → ⊥-elim (nothing≢just eq) })
  tt

--------------------------------------------------------------------------------
--                          VALID EDGE-CASE WORLD                              --
--------------------------------------------------------------------------------

-- `accepts_deleted_posts`, `follows_may_reference_unknown_users`,
-- `parent_may_be_unlisted_in_parents_replies`,
-- `empty_replies_and_likes_are_valid`, and
-- `revoked_session_without_account_is_valid`: this world has a deleted post
-- whose parent is not listed in the parent's replies, empty likes/replies, a
-- revoked session with no account, and follows pointing at unknown users.
module EdgeWorld
  (pid1 pid2 : PostId)
  (pid1≢pid2 : pid1 ≢ pid2)
  (sid : SessionId)
  where

  parent-post : Post
  parent-post = post "alice" "" everyone live [] [] nothing

  child-post : Post
  child-post = post "bob" "" followers-only deleted [] [] (just pid1)

  edge-post-at : PostId → Maybe Post
  edge-post-at q with q ≟ₚ pid1 | q ≟ₚ pid2
  ... | yes _ | _      = just parent-post
  ... | no _  | yes _  = just child-post
  ... | no _  | no _   = nothing

  edge-post-at-other :
    (q : PostId) →
    q ≢ pid1 →
    q ≢ pid2 →
    edge-post-at q ≡ nothing
  edge-post-at-other q q≢1 q≢2 with q ≟ₚ pid1 | q ≟ₚ pid2
  ... | yes eq | _      = ⊥-elim (q≢1 eq)
  ... | no _   | yes eq = ⊥-elim (q≢2 eq)
  ... | no _   | no _   = refl

  edge-replies :
    (q : PostId) {p : Post} →
    edge-post-at q ≡ just p →
    Post.replies p ≡ []
  edge-replies q {p} eq with q ≟ₚ pid1 | q ≟ₚ pid2
  ... | yes _ | _      = sym (cong Post.replies (just-injective eq))
  ... | no _  | yes _  = sym (cong Post.replies (just-injective eq))
  ... | no _  | no _   = ⊥-elim (nothing≢just eq)

  edge-likes :
    (q : PostId) {p : Post} →
    edge-post-at q ≡ just p →
    Post.likes p ≡ []
  edge-likes q {p} eq with q ≟ₚ pid1 | q ≟ₚ pid2
  ... | yes _ | _      = sym (cong Post.likes (just-injective eq))
  ... | no _  | yes _  = sym (cong Post.likes (just-injective eq))
  ... | no _  | no _   = ⊥-elim (nothing≢just eq)

  edge-session-at : SessionId → SessionStatus
  edge-session-at q with q ≟ₛᵢ sid
  ... | yes _ = revoked
  ... | no _  = unused

  edge-session-at-other :
    (q : SessionId) →
    q ≢ sid →
    edge-session-at q ≡ unused
  edge-session-at-other q q≢sid with q ≟ₛᵢ sid
  ... | yes eq = ⊥-elim (q≢sid eq)
  ... | no _   = refl

  edge-session-not-active :
    (q : SessionId) {username : String} →
    edge-session-at q ≡ active username →
    ⊥
  edge-session-not-active q eq with q ≟ₛᵢ sid
  ... | yes _ = revoked≢active eq
  ... | no _  = unused≢active eq

  used-posts : List PostId
  used-posts = pid1 ∷ pid2 ∷ []

  used-sessions : List SessionId
  used-sessions = sid ∷ []

  timeline : List PostId
  timeline = []

  only-pids-proof :
    ∀ {pid : PostId} →
    (pid ∈ used-posts → edge-post-at pid ≢ nothing)
    ∧ (pid ∉ used-posts → edge-post-at pid ≡ nothing)
  only-pids-proof {q} = sound , complete
    where
      sound : q ∈ pid1 ∷ pid2 ∷ [] → edge-post-at q ≢ nothing
      sound m eq with q ≟ₚ pid1 | q ≟ₚ pid2
      ... | yes refl | _ = just≢nothing eq
      ... | no _ | yes refl = just≢nothing eq
      ... | no q≢1 | no q≢2 =
        ⊥-elim
          ((∉-prepend q≢1 (∉-prepend q≢2 (λ m∈ → ∈[] m∈))) m)

      complete : q ∉ pid1 ∷ pid2 ∷ [] → edge-post-at q ≡ nothing
      complete q∉ =
        edge-post-at-other q (∉-head q∉) (∉-head (∉-tail q∉))

  only-sids-proof :
    ∀ {s : SessionId} →
    (s ∈ used-sessions → edge-session-at s ≢ unused)
    ∧ (s ∉ used-sessions → edge-session-at s ≡ unused)
  only-sids-proof {q} = sound , complete
    where
      sound : q ∈ sid ∷ [] → edge-session-at q ≢ unused
      sound m eq with q ≟ₛᵢ sid
      ... | yes refl = revoked≢unused eq
      ... | no q≢sid =
        ⊥-elim ((∉-prepend q≢sid (λ m∈ → ∈[] m∈)) m)

      complete : q ∉ sid ∷ [] → edge-session-at q ≡ unused
      complete q∉ = edge-session-at-other q (∉-head q∉)

  only-sessions-proof :
    ∀ {s : SessionId} {username : String} →
    edge-session-at s ≡ active username →
    Σ Account (λ acc → nothing ≡ just acc)
  only-sessions-proof {s} eq = ⊥-elim (edge-session-not-active s eq)

  only-posts-proof :
    ∀ {p : PostId} →
    p ∈ timeline →
    Σ Post (λ post → edge-post-at p ≡ just post)
  only-posts-proof m∈ = ⊥-elim (∈[] m∈)

  only-replies-proof :
    ∀ {parent-pid : PostId} {parent-post : Post} {child-pid : PostId} →
    child-pid ∈ Post.replies parent-post →
    edge-post-at parent-pid ≡ just parent-post →
    Σ Post
      (λ child-post →
        edge-post-at child-pid ≡ just child-post
        ∧ Post.parent child-post ≡ just parent-pid
        ∧ child-pid ≢ parent-pid)
  only-replies-proof {parent-pid} {parent-post} {child-pid} child∈ peq =
    ⊥-elim
      (∈[] (subst (λ rs → child-pid ∈ rs) (edge-replies parent-pid peq) child∈))

  no-dup-replies-proof :
    ∀ {p : PostId} {post : Post} →
    edge-post-at p ≡ just post →
    uniq (Post.replies post)
  no-dup-replies-proof {p} peq =
    subst (λ rs → uniq rs) (sym (edge-replies p peq)) tt

  no-dup-likes-proof :
    ∀ {p : PostId} {post : Post} →
    edge-post-at p ≡ just post →
    uniq (Post.likes post)
  no-dup-likes-proof {p} peq =
    subst (λ ls → uniq ls) (sym (edge-likes p peq)) tt

  no-dup-posts-proof : uniq timeline
  no-dup-posts-proof = tt

  edge-world : World
  edge-world = world
    (λ _ → nothing)
    edge-session-at
    edge-post-at
    (λ _ _ → true)
    timeline
    used-posts
    used-sessions
    only-pids-proof
    only-sids-proof
    only-sessions-proof
    only-posts-proof
    only-replies-proof
    no-dup-replies-proof
    no-dup-likes-proof
    no-dup-posts-proof

edge-world-witness :
  (pid1 pid2 : PostId) →
  pid1 ≢ pid2 →
  (sid : SessionId) →
  World
edge-world-witness = EdgeWorld.edge-world
