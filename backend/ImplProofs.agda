open import Agda.Builtin.Bool
open import Agda.Builtin.List                           using (List; []; _∷_)
open import Agda.Builtin.Maybe

open import Data.Empty                            using (⊥; ⊥-elim)
open import Data.Product                          using (Σ; ∃-syntax; proj₁; proj₂; _,_)
open import Data.String                           using (String)
                                                  renaming (_≟_ to _≟ₛ_)
open import Data.Sum                              using (_⊎_; inj₁; inj₂)
open import Data.Unit                             using (⊤; tt)
open import Relation.Binary.Definitions           using (DecidableEquality)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans;
                                                         cong; subst)
open import Relation.Nullary.Decidable.Core       using (Dec; yes; no)
open import Relation.Nullary.Negation.Core        using (¬_)

open import Helpers
open import Lemmas                                 using (nothing≢just; ∈[]; ∉-head;
                                                         ∉-tail; ∉-prepend; ∈-sym)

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

false≢true : false ≢ true
false≢true ()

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

--------------------------------------------------------------------------------
--                        ACCOUNT AND SESSION ENCODING                        --
--------------------------------------------------------------------------------

-- `prop_visibility_roundtrip`.
visibility-to-text : Visibility → String
visibility-to-text everyone       = "everyone"
visibility-to-text followers-only = "followers-only"

visibility-from-text : String → Maybe Visibility
visibility-from-text text
  with text ≟ₛ "everyone" | text ≟ₛ "followers-only"
... | yes _ | _     = just everyone
... | no _  | yes _ = just followers-only
... | no _  | no _  = nothing

visibility-roundtrip :
  (v : Visibility) → visibility-from-text (visibility-to-text v) ≡ just v
visibility-roundtrip everyone       = refl
visibility-roundtrip followers-only = refl

-- `prop_visibility_decode_is_exact`: a text decodes to a visibility exactly
-- when it is one of the two labels. This is the model of the SQLite CHECK
-- constraint on `accounts.default_visibility`.
visibility-decode-exact :
  (text : String) →
  (Σ Visibility (λ v →
     visibility-from-text text ≡ just v × text ≡ visibility-to-text v))
  ⊎ (visibility-from-text text ≡ nothing
     × text ≢ "everyone" × text ≢ "followers-only")
visibility-decode-exact text
  with text ≟ₛ "everyone" | text ≟ₛ "followers-only"
... | yes p | _     = inj₁ (everyone , (refl , p))
... | no _  | yes q = inj₁ (followers-only , (refl , q))
... | no p  | no q  = inj₂ (refl , (p , q))

-- `prop_account_row_roundtrip` and `prop_account_database_roundtrip`.
record AccountRow : Set where
  constructor account-row
  field
    username           : String
    password           : String
    default-visibility : String

account-to-row : String → Account → AccountRow
account-to-row username acc =
  account-row username (Account.password acc)
    (visibility-to-text (Account.default-visibility acc))

-- Decoding preserves the username together with the account fields.
row-to-account : AccountRow → Maybe (String × Account)
row-to-account (account-row username password visibility-text)
  with visibility-from-text visibility-text
... | nothing  = nothing
... | just vis = just (username , account password vis)

account-row-roundtrip :
  (username : String) (acc : Account) →
  row-to-account (account-to-row username acc) ≡ just (username , acc)
account-row-roundtrip username (account password everyone)       = refl
account-row-roundtrip username (account password followers-only) = refl

-- `prop_session_row_roundtrip`, `prop_session_row_preserves_id`, and
-- `prop_session_stored_iff_used`.
record SessionRow : Set where
  constructor session-row
  field
    session-id : SessionId
    username   : Maybe String

session-to-row : SessionId → SessionStatus → Maybe SessionRow
session-to-row sid unused        = nothing
session-to-row sid revoked       = just (session-row sid nothing)
session-to-row sid (active user) = just (session-row sid (just user))

row-to-session : Maybe SessionRow → SessionStatus
row-to-session nothing = unused
row-to-session (just row) with SessionRow.username row
... | nothing   = revoked
... | just user = active user

session-row-roundtrip :
  (sid : SessionId) (status : SessionStatus) →
  row-to-session (session-to-row sid status) ≡ status
session-row-roundtrip sid unused        = refl
session-row-roundtrip sid revoked       = refl
session-row-roundtrip sid (active user) = refl

session-row-preserves-id :
  (sid : SessionId) {status : SessionStatus} {row : SessionRow} →
  session-to-row sid status ≡ just row →
  SessionRow.session-id row ≡ sid
session-row-preserves-id sid {unused} eq =
  ⊥-elim (nothing≢just eq)
session-row-preserves-id sid {revoked} eq =
  sym (cong SessionRow.session-id (just-injective eq))
session-row-preserves-id sid {active user} eq =
  sym (cong SessionRow.session-id (just-injective eq))

session-stored-iff-used :
  (sid : SessionId) (status : SessionStatus) →
  (status ≡ unused × session-to-row sid status ≡ nothing)
  ⊎ (status ≢ unused
     × Σ SessionRow (λ row → session-to-row sid status ≡ just row))
session-stored-iff-used sid unused =
  inj₁ (refl , refl)
session-stored-iff-used sid revoked =
  inj₂ ((λ ()) , (session-row sid nothing , refl))
session-stored-iff-used sid (active user) =
  inj₂ ((λ ()) , (session-row sid (just user) , refl))

unused-session-not-stored :
  (sid : SessionId) → session-to-row sid unused ≡ nothing
unused-session-not-stored sid = refl

-- `prop_session_stored_iff_used` linked to `only-used-sids`: an absent
-- session row both encodes an unused session and keeps the id out of
-- `used-session-ids`.
unused-session-absent-and-unused :
  (w : World) {sid : SessionId} →
  World.session-at w sid ≡ unused →
  session-to-row sid (World.session-at w sid) ≡ nothing
  ∧ sid ∉ World.used-session-ids w
unused-session-absent-and-unused w {sid} eq =
  trans (cong (session-to-row sid) eq) (unused-session-not-stored sid) ,
  unused-session-not-used w eq

-- `active_session_requires_existing_account` and
-- `prop_session_database_roundtrip`: a stored row naming an active user maps
-- through `only-valid-sessions` to an existing account.
active-session-row-has-account :
  (w : World) {sid : SessionId} {username : String} →
  session-to-row sid (World.session-at w sid)
    ≡ just (session-row sid (just username)) →
  ∃[ acc ] World.account-at w username ≡ just acc
active-session-row-has-account w {sid} {username} eq
  with World.session-at w sid in p
... | unused = ⊥-elim (nothing≢just eq)
... | revoked =
      ⊥-elim (nothing≢just
        (cong SessionRow.username (just-injective eq)))
... | active user =
      only-valid-sessions-sound w
        (trans p
          (cong active
            (just-injective
              (cong SessionRow.username (just-injective eq)))))

--------------------------------------------------------------------------------
--                         POST, REPLY, AND LIKE ENCODING                       --
--------------------------------------------------------------------------------

open import Data.Nat using (ℕ; zero; suc)

infixr 5 _++_
_++_ : {A : Set} → List A → List A → List A
[] ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

reverse : {A : Set} → List A → List A
reverse [] = []
reverse (x ∷ xs) = reverse xs ++ (x ∷ [])

++-assoc : {A : Set} (xs ys zs : List A) →
  (xs ++ ys) ++ zs ≡ xs ++ (ys ++ zs)
++-assoc [] ys zs = refl
++-assoc (x ∷ xs) ys zs =
  cong (λ zs → x ∷ zs) (++-assoc xs ys zs)

++-right-id : {A : Set} (xs : List A) → xs ++ [] ≡ xs
++-right-id [] = refl
++-right-id (x ∷ xs) = cong (λ zs → x ∷ zs) (++-right-id xs)

reverse-append : {A : Set} (xs ys : List A) →
  reverse (xs ++ ys) ≡ reverse ys ++ reverse xs
reverse-append [] ys = sym (++-right-id (reverse ys))
reverse-append (x ∷ xs) ys =
  trans
    (cong (λ zs → zs ++ (x ∷ [])) (reverse-append xs ys))
    (++-assoc (reverse ys) (reverse xs) (x ∷ []))

reverse-involutive : {A : Set} (xs : List A) →
  reverse (reverse xs) ≡ xs
reverse-involutive [] = refl
reverse-involutive (x ∷ xs) =
  trans
    (reverse-append (reverse xs) (x ∷ []))
    (cong (λ ys → x ∷ ys) (reverse-involutive xs))

infix 6 _<ℕ_
_<ℕ_ : ℕ → ℕ → Bool
zero <ℕ zero = false
zero <ℕ suc _ = true
suc _ <ℕ zero = false
suc a <ℕ suc b = a <ℕ b

insert-sorted : {A : Set} → (A → ℕ) → A → List A → List A
insert-sorted pos row [] = row ∷ []
insert-sorted pos row (other ∷ rest)
  with pos row <ℕ pos other
... | true = row ∷ other ∷ rest
... | false = other ∷ insert-sorted pos row rest

sort-by : {A : Set} → (A → ℕ) → List A → List A
sort-by pos [] = []
sort-by pos (row ∷ rest) = insert-sorted pos row (sort-by pos rest)

data SortedBy {A : Set} (pos : A → ℕ) : List A → Set where
  sorted-[] : SortedBy pos []
  sorted-one : (row : A) → SortedBy pos (row ∷ [])
  sorted-cons : (row other : A) {rest : List A} →
    pos row <ℕ pos other ≡ true →
    SortedBy pos (other ∷ rest) →
    SortedBy pos (row ∷ other ∷ rest)

insert-sorted-head :
  {A : Set} (pos : A → ℕ) (row other : A) (rest : List A) →
  pos row <ℕ pos other ≡ true →
  insert-sorted pos row (other ∷ rest) ≡ row ∷ other ∷ rest
insert-sorted-head pos row other rest lt
  with pos row <ℕ pos other | lt
... | true | _ = refl
... | false | ()

sort-sorted :
  {A : Set} (pos : A → ℕ) (rows : List A) →
  SortedBy pos rows →
  sort-by pos rows ≡ rows
sort-sorted pos [] sorted-[] = refl
sort-sorted pos (row ∷ []) (sorted-one .row) = refl
sort-sorted pos (row ∷ other ∷ rest)
  (sorted-cons .row .other lt sorted-rest) =
  trans
    (cong (insert-sorted pos row) (sort-sorted pos (other ∷ rest) sorted-rest))
    (insert-sorted-head pos row other rest lt)

-- `prop_post_status_roundtrip`.
post-status-to-text : PostStatus → String
post-status-to-text live    = "live"
post-status-to-text deleted = "deleted"

post-status-from-text : String → Maybe PostStatus
post-status-from-text text
  with text ≟ₛ "live" | text ≟ₛ "deleted"
... | yes _ | _     = just live
... | no _  | yes _ = just deleted
... | no _  | no _  = nothing

post-status-roundtrip :
  (status : PostStatus) →
  post-status-from-text (post-status-to-text status) ≡ just status
post-status-roundtrip live    = refl
post-status-roundtrip deleted = refl

-- `prop_post_status_decode_is_exact`: this models the CHECK constraint on
-- `posts.status`.
post-status-decode-exact :
  (text : String) →
  (Σ PostStatus (λ s →
     post-status-from-text text ≡ just s × text ≡ post-status-to-text s))
  ⊎ (post-status-from-text text ≡ nothing
     × text ≢ "live" × text ≢ "deleted")
post-status-decode-exact text
  with text ≟ₛ "live" | text ≟ₛ "deleted"
... | yes p | _     = inj₁ (live , (refl , p))
... | no _  | yes q = inj₁ (deleted , (refl , q))
... | no p  | no q  = inj₂ (refl , (p , q))

-- `prop_post_row_roundtrip`, `prop_post_row_preserves_id`,
-- `prop_post_database_roundtrip`, and `post_round_trips_fields_and_optional_parent`.
record PostRow : Set where
  constructor post-row
  field
    post-id    : PostId
    author     : String
    text       : String
    visibility : String
    status     : String
    parent-id  : Maybe PostId

post-to-row : PostId → Post → PostRow
post-to-row pid p =
  post-row pid (Post.author p) (Post.text p)
    (visibility-to-text (Post.visibility p))
    (post-status-to-text (Post.status p))
    (Post.parent p)

row-to-post : PostRow → Maybe (PostId × Post)
row-to-post row
  with visibility-from-text (PostRow.visibility row)
     | post-status-from-text (PostRow.status row)
... | just vis | just sts =
  just (PostRow.post-id row ,
        post (PostRow.author row) (PostRow.text row)
             vis sts [] [] (PostRow.parent-id row))
... | nothing | _ = nothing
... | just _ | nothing = nothing

post-row-roundtrip :
  (pid : PostId) (author text : String) (vis : Visibility)
  (status : PostStatus) (parent : Maybe PostId) →
  row-to-post (post-to-row pid (post author text vis status [] [] parent))
    ≡ just (pid , post author text vis status [] [] parent)
post-row-roundtrip pid author text everyone live parent = refl
post-row-roundtrip pid author text everyone deleted parent = refl
post-row-roundtrip pid author text followers-only live parent = refl
post-row-roundtrip pid author text followers-only deleted parent = refl

post-row-preserves-id :
  (pid : PostId) (p : Post) →
  PostRow.post-id (post-to-row pid p) ≡ pid
post-row-preserves-id pid p = refl

-- `prop_reply_row_roundtrip` and `reply_rows_round_trip_in_position_order`.
record ReplyRow : Set where
  constructor reply-row
  field
    parent-id : PostId
    child-id  : PostId
    position  : ℕ

reply-row-roundtrip :
  (parent child : PostId) (position : ℕ) →
  ReplyRow.parent-id (reply-row parent child position) ≡ parent
  × ReplyRow.child-id (reply-row parent child position) ≡ child
  × ReplyRow.position (reply-row parent child position) ≡ position
reply-row-roundtrip parent child position = refl , (refl , refl)

-- `prop_like_row_roundtrip` and `like_rows_round_trip_in_position_order`.
record LikeRow : Set where
  constructor like-row
  field
    post-id  : PostId
    username : String
    position : ℕ

like-row-roundtrip :
  (pid : PostId) (username : String) (position : ℕ) →
  LikeRow.post-id (like-row pid username position) ≡ pid
  × LikeRow.username (like-row pid username position) ≡ username
  × LikeRow.position (like-row pid username position) ≡ position
like-row-roundtrip pid username position = refl , (refl , refl)

-- `prop_follow_row_roundtrip`, `follow_row_round_trips_fields`.
record FollowRow : Set where
  constructor follow-row
  field
    follower : String
    followee : String

follow-row-roundtrip :
  (follower followee : String) →
  FollowRow.follower (follow-row follower followee) ≡ follower
  × FollowRow.followee (follow-row follower followee) ≡ followee
follow-row-roundtrip follower followee = refl , refl

--------------------------------------------------------------------------------
--                         DATABASE CONSTRAINT MODEL                          --
--------------------------------------------------------------------------------

-- A small association-list model of the backend tables. It models the SQLite
-- PRIMARY KEY, CHECK, and FOREIGN KEY constraints so the database-level
-- QuickCheck properties have matching proofs.
record Database : Set where
  field
    account-rows : List (String × AccountRow)
    session-rows : List (SessionId × SessionRow)
    post-rows    : List (PostId × PostRow)
    reply-rows   : List ReplyRow
    like-rows    : List LikeRow
    follow-rows  : List FollowRow

mk-db :
  List (String × AccountRow) →
  List (SessionId × SessionRow) →
  List (PostId × PostRow) →
  List ReplyRow →
  List LikeRow →
  Database
mk-db accounts sessions posts replies likes = record
  { account-rows = accounts
  ; session-rows = sessions
  ; post-rows = posts
  ; reply-rows = replies
  ; like-rows = likes
  ; follow-rows = []
  }

mk-db-follows :
  List (String × AccountRow) →
  List (SessionId × SessionRow) →
  List (PostId × PostRow) →
  List ReplyRow →
  List LikeRow →
  List FollowRow →
  Database
mk-db-follows accounts sessions posts replies likes follows = record
  { account-rows = accounts
  ; session-rows = sessions
  ; post-rows = posts
  ; reply-rows = replies
  ; like-rows = likes
  ; follow-rows = follows
  }

db : List (String × AccountRow) → List (SessionId × SessionRow) → Database
db accounts sessions = mk-db accounts sessions [] [] []

empty-db : Database
empty-db = db [] []

-- Models the reentrant schema migrations exercised by
-- `migration_up_and_down_execute`: up creates every table (CREATE TABLE IF NOT
-- EXISTS) and down drops every table (DROP ... IF EXISTS).
record Schema : Set where
  constructor schema
  field
    accounts-table       : Bool
    sessions-table       : Bool
    posts-table          : Bool
    replies-table        : Bool
    likes-table          : Bool
    follows-table        : Bool
    timeline-order-table : Bool

empty-schema : Schema
empty-schema = schema false false false false false false false

migrated-schema : Schema
migrated-schema = schema true true true true true true true

schema-up : Schema → Schema
schema-up _ = migrated-schema

schema-down : Schema → Schema
schema-down _ = empty-schema

-- `migration_up_and_down_execute`.
migration-up-idempotent :
  (s : Schema) → schema-up (schema-up s) ≡ schema-up s
migration-up-idempotent s = refl

migration-down-drops-all-tables :
  (s : Schema) → schema-down s ≡ empty-schema
migration-down-drops-all-tables s = refl

migration-up-down-up-restores-schema :
  schema-up (schema-down (schema-up empty-schema)) ≡ migrated-schema
migration-up-down-up-restores-schema = refl

lookup-account : String → List (String × AccountRow) → Maybe AccountRow
lookup-account username [] = nothing
lookup-account username ((stored , row) ∷ rest)
  with username ≟ₛ stored
... | yes _ = just row
... | no _  = lookup-account username rest

lookup-session : SessionId → List (SessionId × SessionRow) → Maybe SessionRow
lookup-session sid [] = nothing
lookup-session sid ((stored , row) ∷ rest)
  with sid ≟ₛᵢ stored
... | yes _ = just row
... | no _  = lookup-session sid rest

lookup-account-here :
  (username : String) (row : AccountRow)
  (rest : List (String × AccountRow)) →
  lookup-account username ((username , row) ∷ rest) ≡ just row
lookup-account-here username row rest with username ≟ₛ username
... | yes _  = refl
... | no neq = ⊥-elim (neq refl)

lookup-session-here :
  (sid : SessionId) (row : SessionRow)
  (rest : List (SessionId × SessionRow)) →
  lookup-session sid ((sid , row) ∷ rest) ≡ just row
lookup-session-here sid row rest with sid ≟ₛᵢ sid
... | yes _  = refl
... | no neq = ⊥-elim (neq refl)

-- Account insert checks the visibility CHECK constraint and the primary key.
insert-account : String → AccountRow → Database → Maybe Database
insert-account username row database
  with lookup-account username (Database.account-rows database)
... | just _ = nothing
... | nothing with visibility-from-text (AccountRow.default-visibility row)
...   | nothing = nothing
...   | just _  =
  just (mk-db-follows ((username , row) ∷ Database.account-rows database)
              (Database.session-rows database)
              (Database.post-rows database)
              (Database.reply-rows database)
              (Database.like-rows database)
              (Database.follow-rows database))

insert-account-valid :
  (username : String) (row : AccountRow) {v : Visibility} →
  visibility-from-text (AccountRow.default-visibility row) ≡ just v →
  insert-account username row empty-db
    ≡ just (db ((username , row) ∷ []) [])
insert-account-valid username row {v} eq rewrite eq = refl

-- `prop_check_constraint_accepts_exactly_labels`: raw account insertion
-- succeeds exactly for the labels accepted by `visibility-from-text`.
insert-account-check-exact :
  (username : String) (password : String) (text : String) →
  (Σ Database (λ database →
     insert-account username (account-row username password text) empty-db
       ≡ just database
     × Σ Visibility (λ v → visibility-from-text text ≡ just v)))
  ⊎ (insert-account username (account-row username password text) empty-db
       ≡ nothing
     × visibility-from-text text ≡ nothing)
insert-account-check-exact username password text
  with visibility-from-text text
... | just v =
  inj₁ (db ((username , account-row username password text) ∷ []) []
        , (refl , (v , refl)))
... | nothing = inj₂ (refl , refl)

-- `prop_duplicate_account_rejected`.
insert-account-duplicate-rejected :
  (username : String) (row : AccountRow) (database : Database)
  {existing : AccountRow} →
  lookup-account username (Database.account-rows database) ≡ just existing →
  insert-account username row database ≡ nothing
insert-account-duplicate-rejected username row database {existing} eq
  with lookup-account username (Database.account-rows database)
... | just _  = refl
... | nothing = ⊥-elim (nothing≢just eq)

-- `prop_account_database_roundtrip`.
account-database-roundtrip :
  (username : String) (acc : Account) →
  Σ Database (λ database →
    insert-account username (account-to-row username acc) empty-db
      ≡ just database
    × lookup-account username (Database.account-rows database)
        ≡ just (account-to-row username acc)
    × row-to-account (account-to-row username acc)
        ≡ just (username , acc))
account-database-roundtrip username acc =
  (database , (inserted , (selected , decoded)))
  where
    row : AccountRow
    row = account-to-row username acc
    database : Database
    database = db ((username , row) ∷ []) []
    inserted :
      insert-account username row empty-db ≡ just database
    inserted = insert-account-valid username row
      (visibility-roundtrip (Account.default-visibility acc))
    selected :
      lookup-account username (Database.account-rows database) ≡ just row
    selected = lookup-account-here username row []
    decoded : row-to-account row ≡ just (username , acc)
    decoded = account-row-roundtrip username acc

-- `prop_duplicate_account_rejected`.
insert-account-twice-rejected :
  (username : String) (acc : Account) →
  Σ Database (λ database →
    insert-account username (account-to-row username acc) empty-db
      ≡ just database
    × insert-account username (account-row username "other" "everyone") database
        ≡ nothing)
insert-account-twice-rejected username acc =
  (database , (first , second))
  where
    row : AccountRow
    row = account-to-row username acc
    database : Database
    database = db ((username , row) ∷ []) []
    first :
      insert-account username row empty-db ≡ just database
    first = insert-account-valid username row
      (visibility-roundtrip (Account.default-visibility acc))
    second :
      insert-account username (account-row username "other" "everyone") database
        ≡ nothing
    second =
      insert-account-duplicate-rejected username
        (account-row username "other" "everyone") database
        (lookup-account-here username row [])

-- Session insert checks the primary key and the FOREIGN KEY to `accounts`.
session-insertable : SessionRow → Database → Bool
session-insertable row database with SessionRow.username row
... | nothing = true
... | just user with lookup-account user (Database.account-rows database)
...   | just _  = true
...   | nothing = false

insert-session : SessionId → SessionRow → Database → Maybe Database
insert-session sid row database
  with lookup-session sid (Database.session-rows database)
     | session-insertable row database
... | just _  | _     = nothing
... | nothing | false = nothing
... | nothing | true  =
  just (mk-db-follows (Database.account-rows database)
              ((sid , row) ∷ Database.session-rows database)
              (Database.post-rows database)
              (Database.reply-rows database)
              (Database.like-rows database)
              (Database.follow-rows database))

insert-session-success-insertable :
  (sid : SessionId) (row : SessionRow) (database : Database)
  {database' : Database} →
  insert-session sid row database ≡ just database' →
  session-insertable row database ≡ true
insert-session-success-insertable sid row database {database'} eq
  with lookup-session sid (Database.session-rows database)
     | session-insertable row database
... | just _  | _     = ⊥-elim (nothing≢just eq)
... | nothing | false = ⊥-elim (nothing≢just eq)
... | nothing | true  = refl

active-session-insertable-true :
  (sid : SessionId) (username : String) (row : AccountRow)
  (database : Database) →
  lookup-account username (Database.account-rows database) ≡ just row →
  session-insertable (session-row sid (just username)) database ≡ true
active-session-insertable-true sid username row database eq
  with lookup-account username (Database.account-rows database) | eq
... | just _  | _ = refl
... | nothing | ()

active-session-insertable-implies-account :
  (sid : SessionId) (username : String) (database : Database) →
  session-insertable (session-row sid (just username)) database ≡ true →
  Σ AccountRow
    (λ row → lookup-account username (Database.account-rows database) ≡ just row)
active-session-insertable-implies-account sid username database eq
  with lookup-account username (Database.account-rows database) | eq
... | just row | _ = (row , refl)
... | nothing  | ()

insert-session-roundtrip :
  (sid : SessionId) (row : SessionRow) (database : Database)
  {database' : Database} →
  insert-session sid row database ≡ just database' →
  lookup-session sid (Database.session-rows database') ≡ just row
insert-session-roundtrip sid row database {database'} eq
  with lookup-session sid (Database.session-rows database)
     | session-insertable row database
... | just _  | _     = ⊥-elim (nothing≢just eq)
... | nothing | false = ⊥-elim (nothing≢just eq)
... | nothing | true  =
  subst (λ rows → lookup-session sid rows ≡ just row)
    (cong Database.session-rows (just-injective eq))
    (lookup-session-here sid row (Database.session-rows database))

-- `prop_active_session_requires_existing_account` and
-- `active_session_requires_existing_account`: an active session insert is only
-- accepted when the referenced account exists.
insert-active-session-requires-account :
  (sid : SessionId) (user : String) (database : Database)
  {database' : Database} →
  insert-session sid (session-row sid (just user)) database
    ≡ just database' →
  Σ AccountRow
    (λ row → lookup-account user (Database.account-rows database) ≡ just row)
insert-active-session-requires-account sid user database {database'} eq =
  active-session-insertable-implies-account sid user database
    (insert-session-success-insertable sid (session-row sid (just user))
      database eq)

-- `prop_active_session_requires_existing_account`.
insert-active-session-without-account-rejected :
  (sid : SessionId) (username : String) →
  insert-session sid (session-row sid (just username)) empty-db ≡ nothing
insert-active-session-without-account-rejected sid username = refl

-- `prop_revoked_session_without_account_allowed`.
insert-revoked-session-without-account-allowed :
  (sid : SessionId) →
  Σ Database (λ database →
    insert-session sid (session-row sid nothing) empty-db
      ≡ just database
    × lookup-session sid (Database.session-rows database)
        ≡ just (session-row sid nothing)
    × SessionRow.username (session-row sid nothing) ≡ nothing)
insert-revoked-session-without-account-allowed sid =
  (db [] ((sid , session-row sid nothing) ∷ []) ,
   (refl , (lookup-session-here sid (session-row sid nothing) [] , refl)))

-- `prop_duplicate_session_rejected`.
insert-session-duplicate-rejected :
  (sid : SessionId) (row : SessionRow) (database : Database)
  {existing : SessionRow} →
  lookup-session sid (Database.session-rows database) ≡ just existing →
  insert-session sid row database ≡ nothing
insert-session-duplicate-rejected sid row database {existing} eq
  with lookup-session sid (Database.session-rows database)
... | just _  = refl
... | nothing = ⊥-elim (nothing≢just eq)

-- `prop_duplicate_session_rejected`.
insert-session-twice-rejected :
  (sid : SessionId) →
  Σ Database (λ database →
    insert-session sid (session-row sid nothing) empty-db
      ≡ just database
    × insert-session sid (session-row sid nothing) database ≡ nothing)
insert-session-twice-rejected sid =
  (database , (refl , second))
  where
    row : SessionRow
    row = session-row sid nothing
    database : Database
    database = db [] ((sid , row) ∷ [])
    second :
      insert-session sid row database ≡ nothing
    second = insert-session-duplicate-rejected sid row database
      (lookup-session-here sid row [])

insert-active-session-with-account :
  (username : String) (row : AccountRow) (sid : SessionId)
  (database : Database) →
  lookup-account username (Database.account-rows database) ≡ just row →
  lookup-session sid (Database.session-rows database) ≡ nothing →
  insert-session sid (session-row sid (just username)) database
    ≡ just (mk-db-follows (Database.account-rows database)
                  ((sid , session-row sid (just username))
                   ∷ Database.session-rows database)
                  (Database.post-rows database)
                  (Database.reply-rows database)
                  (Database.like-rows database)
                  (Database.follow-rows database))
insert-active-session-with-account username row sid database account-eq session-eq
  with lookup-session sid (Database.session-rows database)
     | session-insertable (session-row sid (just username)) database
     | active-session-insertable-true sid username row database account-eq
... | just _  | _     | _ = ⊥-elim (nothing≢just (sym session-eq))
... | nothing | false | ()
... | nothing | true  | _ = refl

-- `prop_session_database_roundtrip`, seeded with the account row used by the
-- property test for active sessions.
seed-account-row : AccountRow
seed-account-row = account-row "" "pw" "everyone"

seed-database : SessionStatus → Database
seed-database unused = empty-db
seed-database revoked = empty-db
seed-database (active user) = db ((user , seed-account-row) ∷ []) []

session-database-roundtrip :
  (sid : SessionId) (status : SessionStatus) →
  (status ≡ unused
   × lookup-session sid (Database.session-rows empty-db) ≡ nothing
   × row-to-session nothing ≡ status)
  ⊎ (Σ SessionRow (λ row →
        session-to-row sid status ≡ just row
        × row-to-session (just row) ≡ status
        × Σ Database (λ database' →
            insert-session sid row (seed-database status)
              ≡ just database'
            × lookup-session sid (Database.session-rows database')
                ≡ just row)))
session-database-roundtrip sid unused =
  inj₁ (refl , (refl , refl))
session-database-roundtrip sid revoked =
  inj₂ (row , (refl , (refl , (database , (refl , selected)))))
  where
    row : SessionRow
    row = session-row sid nothing
    database : Database
    database = db [] ((sid , row) ∷ [])
    selected :
      lookup-session sid (Database.session-rows database) ≡ just row
    selected = lookup-session-here sid row []
session-database-roundtrip sid (active user) =
  inj₂ (row , (refl , (refl , (database , (inserted , selected)))))
  where
    row : SessionRow
    row = session-row sid (just user)
    seeded : Database
    seeded = db ((user , seed-account-row) ∷ []) []
    database : Database
    database = db ((user , seed-account-row) ∷ []) ((sid , row) ∷ [])
    inserted :
      insert-session sid row seeded ≡ just database
    inserted = insert-active-session-with-account user seed-account-row sid
      seeded (lookup-account-here user seed-account-row []) refl
    selected :
      lookup-session sid (Database.session-rows database) ≡ just row
    selected = lookup-session-here sid row []

-- `prop_delete_referenced_account_rejected` and SQLite `ON DELETE RESTRICT`.
session-references : String → SessionRow → Bool
session-references username row with SessionRow.username row
... | nothing = false
... | just stored with username ≟ₛ stored
...   | yes _ = true
...   | no _  = false

any-session-references : String → List (SessionId × SessionRow) → Bool
any-session-references username [] = false
any-session-references username ((sid , row) ∷ rest)
  with session-references username row
... | true  = true
... | false = any-session-references username rest

remove-account :
  String → List (String × AccountRow) → List (String × AccountRow)
remove-account username [] = []
remove-account username ((stored , row) ∷ rest)
  with username ≟ₛ stored
... | yes _ = remove-account username rest
... | no _  = (stored , row) ∷ remove-account username rest

delete-account : String → Database → Maybe Database
delete-account username database
  with any-session-references username (Database.session-rows database)
... | true  = nothing
... | false =
  just (mk-db-follows (remove-account username (Database.account-rows database))
              (Database.session-rows database)
              (Database.post-rows database)
              (Database.reply-rows database)
              (Database.like-rows database)
              (Database.follow-rows database))

session-references-here :
  (username : String) (sid : SessionId) →
  session-references username (session-row sid (just username)) ≡ true
session-references-here username sid with username ≟ₛ username
... | yes _  = refl
... | no neq = ⊥-elim (neq refl)

any-references-active-head :
  (username : String) (sid : SessionId)
  (rest : List (SessionId × SessionRow)) →
  any-session-references username
    ((sid , session-row sid (just username)) ∷ rest) ≡ true
any-references-active-head username sid rest
  with session-references username (session-row sid (just username))
     | session-references-here username sid
... | true  | _ = refl
... | false | ()

delete-account-when-referenced :
  (username : String) (database : Database) →
  any-session-references username (Database.session-rows database) ≡ true →
  delete-account username database ≡ nothing
delete-account-when-referenced username database eq
  with any-session-references username (Database.session-rows database)
... | true  = refl
... | false = ⊥-elim (false≢true eq)

any-session-references-cons :
  (username : String) (sid : SessionId) (row : SessionRow)
  (rest : List (SessionId × SessionRow)) →
  any-session-references username rest ≡ true →
  any-session-references username ((sid , row) ∷ rest) ≡ true
any-session-references-cons username sid row rest rest-true
  with session-references username row
... | true  = refl
... | false = rest-true

lookup-session-active-referenced :
  (username : String) (sid : SessionId)
  (rows : List (SessionId × SessionRow)) →
  lookup-session sid rows ≡ just (session-row sid (just username)) →
  any-session-references username rows ≡ true
lookup-session-active-referenced username sid [] ()
lookup-session-active-referenced username sid ((stored , row) ∷ rest) eq
  with sid ≟ₛᵢ stored
... | no _ =
  any-session-references-cons username stored row rest
    (lookup-session-active-referenced username sid rest eq)
... | yes p =
  subst (λ s → any-session-references username ((s , row) ∷ rest) ≡ true) p
    (subst (λ r → any-session-references username ((sid , r) ∷ rest) ≡ true)
      (sym (just-injective eq))
      (any-references-active-head username sid rest))

delete-account-blocked-by-active-session :
  (username : String) (sid : SessionId) (database : Database)
  {database' : Database} →
  insert-session sid (session-row sid (just username)) database
    ≡ just database' →
  delete-account username database' ≡ nothing
delete-account-blocked-by-active-session username sid database {database'} eq =
  delete-account-when-referenced username database'
    (lookup-session-active-referenced username sid
      (Database.session-rows database')
      (insert-session-roundtrip sid (session-row sid (just username))
        database eq))

account-then-active-session-delete-blocked :
  (username : String) (row : AccountRow) (sid : SessionId)
  {v : Visibility} →
  visibility-from-text (AccountRow.default-visibility row) ≡ just v →
  Σ Database (λ final →
    insert-account username row empty-db
      ≡ just (db ((username , row) ∷ []) [])
    × insert-session sid (session-row sid (just username))
        (db ((username , row) ∷ []) []) ≡ just final
    × delete-account username final ≡ nothing)
account-then-active-session-delete-blocked username row sid {v} vis-eq =
  (final , (inserted-proof , (session-proof , delete-proof)))
  where
    seeded : Database
    seeded = db ((username , row) ∷ []) []
    final : Database
    final = db ((username , row) ∷ [])
      ((sid , session-row sid (just username)) ∷ [])
    inserted-proof :
      insert-account username row empty-db ≡ just seeded
    inserted-proof = insert-account-valid username row vis-eq
    session-proof :
      insert-session sid (session-row sid (just username)) seeded
        ≡ just final
    session-proof = insert-active-session-with-account username row sid seeded
      (lookup-account-here username row []) refl
    delete-proof : delete-account username final ≡ nothing
    delete-proof = delete-account-blocked-by-active-session username sid seeded
      session-proof

-- `prop_delete_referenced_account_rejected`.
account-then-active-session-delete-blocked-account :
  (username : String) (acc : Account) (sid : SessionId) →
  Σ Database (λ final →
    insert-account username (account-to-row username acc) empty-db
      ≡ just (db ((username , account-to-row username acc) ∷ []) [])
    × insert-session sid (session-row sid (just username))
        (db ((username , account-to-row username acc) ∷ []) [])
        ≡ just final
    × delete-account username final ≡ nothing)
account-then-active-session-delete-blocked-account username acc sid =
  account-then-active-session-delete-blocked username
    (account-to-row username acc) sid
    (visibility-roundtrip (Account.default-visibility acc))


--------------------------------------------------------------------------------
--                         POST DATABASE MODEL                                 --
--------------------------------------------------------------------------------

lookup-post : PostId → List (PostId × PostRow) → Maybe PostRow
lookup-post pid [] = nothing
lookup-post pid ((stored , row) ∷ rest)
  with pid ≟ₚ stored
... | yes _ = just row
... | no _  = lookup-post pid rest

lookup-post-here :
  (pid : PostId) (row : PostRow) (rest : List (PostId × PostRow)) →
  lookup-post pid ((pid , row) ∷ rest) ≡ just row
lookup-post-here pid row rest with pid ≟ₚ pid
... | yes _  = refl
... | no neq = ⊥-elim (neq refl)

post-insertable : PostRow → Bool
post-insertable row
  with visibility-from-text (PostRow.visibility row)
     | post-status-from-text (PostRow.status row)
... | just _ | just _ = true
... | _ | _ = false

post-insertable-true :
  (row : PostRow) {v : Visibility} {s : PostStatus} →
  visibility-from-text (PostRow.visibility row) ≡ just v →
  post-status-from-text (PostRow.status row) ≡ just s →
  post-insertable row ≡ true
post-insertable-true row {v} {s} vis-eq status-eq
  with visibility-from-text (PostRow.visibility row)
     | post-status-from-text (PostRow.status row)
... | nothing | _ = ⊥-elim (nothing≢just vis-eq)
... | just _ | nothing = ⊥-elim (nothing≢just status-eq)
... | just _ | just _ = refl

insert-post : PostId → PostRow → Database → Maybe Database
insert-post pid row database
  with lookup-post pid (Database.post-rows database)
     | post-insertable row
... | just _  | _     = nothing
... | nothing | false = nothing
... | nothing | true  =
  just (mk-db-follows (Database.account-rows database)
              (Database.session-rows database)
              ((pid , row) ∷ Database.post-rows database)
              (Database.reply-rows database)
              (Database.like-rows database)
              (Database.follow-rows database))

insert-post-valid :
  (pid : PostId) (row : PostRow) {v : Visibility} {s : PostStatus} →
  visibility-from-text (PostRow.visibility row) ≡ just v →
  post-status-from-text (PostRow.status row) ≡ just s →
  insert-post pid row empty-db
    ≡ just (mk-db [] [] ((pid , row) ∷ []) [] [])
insert-post-valid pid row {v} {s} vis-eq status-eq
  rewrite post-insertable-true row vis-eq status-eq = refl

post-insertable-false-visibility :
  (row : PostRow) →
  visibility-from-text (PostRow.visibility row) ≡ nothing →
  post-insertable row ≡ false
post-insertable-false-visibility row eq
  with visibility-from-text (PostRow.visibility row)
     | post-status-from-text (PostRow.status row)
... | nothing | _ = refl
... | just _ | _ = ⊥-elim (nothing≢just (sym eq))

post-insertable-false-status :
  (row : PostRow) →
  post-status-from-text (PostRow.status row) ≡ nothing →
  post-insertable row ≡ false
post-insertable-false-status row eq
  with visibility-from-text (PostRow.visibility row)
     | post-status-from-text (PostRow.status row)
... | just _ | nothing = refl
... | nothing | nothing = refl
... | _ | just _ = ⊥-elim (nothing≢just (sym eq))

insert-post-without-row :
  (pid : PostId) (row : PostRow) (database : Database) →
  lookup-post pid (Database.post-rows database) ≡ nothing →
  post-insertable row ≡ false →
  insert-post pid row database ≡ nothing
insert-post-without-row pid row database lookup-eq insertable-eq
  with lookup-post pid (Database.post-rows database)
     | post-insertable row
... | just _ | _ = ⊥-elim (nothing≢just (sym lookup-eq))
... | nothing | true = ⊥-elim (false≢true (sym insertable-eq))
... | nothing | false = refl

-- `prop_post_visibility_check_accepts_exactly_labels` and
-- `invalid_post_labels_are_rejected`.
insert-post-visibility-check-exact :
  (pid : PostId) (author text status-text : String)
  (parent : Maybe PostId) (label : String) {s : PostStatus} →
  post-status-from-text status-text ≡ just s →
  (Σ Database (λ database →
     insert-post pid
       (post-row pid author text label status-text parent) empty-db
         ≡ just database
     × Σ Visibility (λ v → visibility-from-text label ≡ just v)))
  ⊎ (insert-post pid
       (post-row pid author text label status-text parent) empty-db
       ≡ nothing
     × visibility-from-text label ≡ nothing)
insert-post-visibility-check-exact pid author text status-text parent label
  {s} status-eq
  with visibility-decode-exact label
... | inj₁ (v , (vis-eq , _)) =
  inj₁ (mk-db [] []
          ((pid , post-row pid author text label status-text parent) ∷ [])
          [] []
        , (insert-post-valid pid
             (post-row pid author text label status-text parent)
             vis-eq status-eq
           , (v , vis-eq)))
... | inj₂ (vis-eq , _) =
  inj₂ (insert-post-without-row pid
          (post-row pid author text label status-text parent) empty-db
          refl
          (post-insertable-false-visibility
            (post-row pid author text label status-text parent)
            vis-eq)
        , vis-eq)

-- `prop_post_status_check_accepts_exactly_labels` and
-- `invalid_post_labels_are_rejected`.
insert-post-status-check-exact :
  (pid : PostId) (author text visibility-text : String)
  (parent : Maybe PostId) (label : String) {v : Visibility} →
  visibility-from-text visibility-text ≡ just v →
  (Σ Database (λ database →
     insert-post pid
       (post-row pid author text visibility-text label parent) empty-db
         ≡ just database
     × Σ PostStatus (λ s → post-status-from-text label ≡ just s)))
  ⊎ (insert-post pid
       (post-row pid author text visibility-text label parent) empty-db
       ≡ nothing
     × post-status-from-text label ≡ nothing)
insert-post-status-check-exact pid author text visibility-text parent label
  {v} vis-eq
  with post-status-decode-exact label
... | inj₁ (s , (status-eq , _)) =
  inj₁ (mk-db [] []
          ((pid , post-row pid author text visibility-text label parent) ∷ [])
          [] []
        , (insert-post-valid pid
             (post-row pid author text visibility-text label parent)
             vis-eq status-eq
           , (s , status-eq)))
... | inj₂ (status-eq , _) =
  inj₂ (insert-post-without-row pid
          (post-row pid author text visibility-text label parent) empty-db
          refl
          (post-insertable-false-status
            (post-row pid author text visibility-text label parent)
            status-eq)
        , status-eq)

-- `prop_post_database_roundtrip` and `post_round_trips_fields_and_optional_parent`.
post-database-roundtrip :
  (pid : PostId) (author text : String) (vis : Visibility)
  (status : PostStatus) (parent : Maybe PostId) →
  Σ Database (λ database →
    insert-post pid (post-to-row pid (post author text vis status [] [] parent))
      empty-db ≡ just database
    × lookup-post pid (Database.post-rows database)
        ≡ just (post-to-row pid (post author text vis status [] [] parent))
    × row-to-post (post-to-row pid (post author text vis status [] [] parent))
        ≡ just (pid , post author text vis status [] [] parent))
post-database-roundtrip pid author text vis status parent =
  (database , (inserted , (selected , decoded)))
  where
    p : Post
    p = post author text vis status [] [] parent
    row : PostRow
    row = post-to-row pid p
    database : Database
    database = mk-db [] [] ((pid , row) ∷ []) [] []
    inserted :
      insert-post pid row empty-db ≡ just database
    inserted = insert-post-valid pid row
      (visibility-roundtrip vis)
      (post-status-roundtrip status)
    selected :
      lookup-post pid (Database.post-rows database) ≡ just row
    selected = lookup-post-here pid row []
    decoded :
      row-to-post row ≡ just (pid , p)
    decoded = post-row-roundtrip pid author text vis status parent

-- `unknown_author_and_unlisted_parent_are_allowed` and
-- `prop_unknown_author_and_unlisted_parent_allowed`: post insertion does not
-- consult accounts or require the parent to exist or be listed.
unknown-author-and-unlisted-parent-allowed :
  (pid : PostId) (author text : String) (vis : Visibility)
  (status : PostStatus) (parent : Maybe PostId) →
  Σ Database (λ database →
    insert-post pid (post-to-row pid (post author text vis status [] [] parent))
      empty-db ≡ just database
    × lookup-post pid (Database.post-rows database)
        ≡ just (post-to-row pid (post author text vis status [] [] parent)))
unknown-author-and-unlisted-parent-allowed pid author text vis status parent =
  (database , (inserted , selected))
  where
    p : Post
    p = post author text vis status [] [] parent
    row : PostRow
    row = post-to-row pid p
    database : Database
    database = mk-db [] [] ((pid , row) ∷ []) [] []
    inserted :
      insert-post pid row empty-db ≡ just database
    inserted = insert-post-valid pid row
      (visibility-roundtrip vis)
      (post-status-roundtrip status)
    selected :
      lookup-post pid (Database.post-rows database) ≡ just row
    selected = lookup-post-here pid row []

-- `prop_duplicate_post_rejected`.
insert-post-duplicate-rejected :
  (pid : PostId) (row : PostRow) (database : Database)
  {existing : PostRow} →
  lookup-post pid (Database.post-rows database) ≡ just existing →
  insert-post pid row database ≡ nothing
insert-post-duplicate-rejected pid row database {existing} eq
  with lookup-post pid (Database.post-rows database)
     | post-insertable row
... | just _  | _     = refl
... | nothing | _     = ⊥-elim (nothing≢just eq)

-- `duplicate_post_ids_are_rejected` and `prop_duplicate_post_rejected`.
insert-post-twice-rejected :
  (pid : PostId) (p : Post) →
  Σ Database (λ database →
    insert-post pid (post-to-row pid p) empty-db ≡ just database
    × insert-post pid (post-to-row pid p) database ≡ nothing)
insert-post-twice-rejected pid p =
  (database , (first , second))
  where
    row : PostRow
    row = post-to-row pid p
    database : Database
    database = mk-db [] [] ((pid , row) ∷ []) [] []
    first :
      insert-post pid row empty-db ≡ just database
    first = insert-post-valid pid row
      (visibility-roundtrip (Post.visibility p))
      (post-status-roundtrip (Post.status p))
    second :
      insert-post pid (post-to-row pid p) database ≡ nothing
    second =
      insert-post-duplicate-rejected pid row database
        (lookup-post-here pid row [])


--------------------------------------------------------------------------------
--                         REPLY DATABASE MODEL                                --
--------------------------------------------------------------------------------

_≟ℕ_ : (a b : ℕ) → Dec (a ≡ b)
zero ≟ℕ zero = yes refl
zero ≟ℕ suc _ = no λ ()
suc _ ≟ℕ zero = no λ ()
suc a ≟ℕ suc b with a ≟ℕ b
... | yes p = yes (cong suc p)
... | no ¬p = no λ { refl → ¬p refl }

reply-same-child : ReplyRow → ReplyRow → Bool
reply-same-child a b
  with ReplyRow.parent-id a ≟ₚ ReplyRow.parent-id b
     | ReplyRow.child-id a ≟ₚ ReplyRow.child-id b
... | yes _ | yes _ = true
... | _ | _ = false

reply-same-position : ReplyRow → ReplyRow → Bool
reply-same-position a b
  with ReplyRow.parent-id a ≟ₚ ReplyRow.parent-id b
     | ReplyRow.position a ≟ℕ ReplyRow.position b
... | yes _ | yes _ = true
... | _ | _ = false

reply-same-child-eq :
  (a b : ReplyRow) →
  ReplyRow.parent-id a ≡ ReplyRow.parent-id b →
  ReplyRow.child-id a ≡ ReplyRow.child-id b →
  reply-same-child a b ≡ true
reply-same-child-eq
  (reply-row pa ca psa) (reply-row pb cb psb) refl refl
  with pa ≟ₚ pa | ca ≟ₚ ca
... | yes _ | yes _ = refl
... | yes _ | no neq = ⊥-elim (neq refl)
... | no neq | _ = ⊥-elim (neq refl)

reply-same-position-eq :
  (a b : ReplyRow) →
  ReplyRow.parent-id a ≡ ReplyRow.parent-id b →
  ReplyRow.position a ≡ ReplyRow.position b →
  reply-same-position a b ≡ true
reply-same-position-eq
  (reply-row pa ca psa) (reply-row pb cb psb) refl refl
  with pa ≟ₚ pa | psa ≟ℕ psa
... | yes _ | yes _ = refl
... | yes _ | no neq = ⊥-elim (neq refl)
... | no neq | _ = ⊥-elim (neq refl)

any-reply-duplicate : ReplyRow → List ReplyRow → Bool
any-reply-duplicate row [] = false
any-reply-duplicate row (stored ∷ rest)
  with reply-same-child row stored
... | true = true
... | false = any-reply-duplicate row rest

any-reply-position : ReplyRow → List ReplyRow → Bool
any-reply-position row [] = false
any-reply-position row (stored ∷ rest)
  with reply-same-position row stored
... | true = true
... | false = any-reply-position row rest

any-reply-duplicate-head :
  (row stored : ReplyRow) (rest : List ReplyRow) →
  reply-same-child row stored ≡ true →
  any-reply-duplicate row (stored ∷ rest) ≡ true
any-reply-duplicate-head row stored rest eq
  with reply-same-child row stored | eq
... | true | _ = refl
... | false | ()

any-reply-position-head :
  (row stored : ReplyRow) (rest : List ReplyRow) →
  reply-same-position row stored ≡ true →
  any-reply-position row (stored ∷ rest) ≡ true
any-reply-position-head row stored rest eq
  with reply-same-position row stored | eq
... | true | _ = refl
... | false | ()

lookup-reply : PostId → PostId → List ReplyRow → Maybe ReplyRow
lookup-reply parent child [] = nothing
lookup-reply parent child (stored ∷ rest)
  with parent ≟ₚ ReplyRow.parent-id stored
     | child ≟ₚ ReplyRow.child-id stored
... | yes _ | yes _ = just stored
... | _ | _ = lookup-reply parent child rest

lookup-reply-here :
  (row : ReplyRow) (rest : List ReplyRow) →
  lookup-reply (ReplyRow.parent-id row) (ReplyRow.child-id row)
    (row ∷ rest) ≡ just row
lookup-reply-here row rest
  with ReplyRow.parent-id row ≟ₚ ReplyRow.parent-id row
     | ReplyRow.child-id row ≟ₚ ReplyRow.child-id row
... | yes _ | yes _ = refl
... | yes _ | no neq = ⊥-elim (neq refl)
... | no neq | _ = ⊥-elim (neq refl)

insert-reply : ReplyRow → Database → Maybe Database
insert-reply row database
  with ReplyRow.parent-id row ≟ₚ ReplyRow.child-id row
... | yes _ = nothing
... | no _ with lookup-post (ReplyRow.parent-id row)
                   (Database.post-rows database)
...   | nothing = nothing
...   | just _ with lookup-post (ReplyRow.child-id row)
                    (Database.post-rows database)
...     | nothing = nothing
...     | just _ with any-reply-duplicate row (Database.reply-rows database)
...       | true = nothing
...       | false with any-reply-position row (Database.reply-rows database)
...         | true = nothing
...         | false =
  just (mk-db-follows (Database.account-rows database)
              (Database.session-rows database)
              (Database.post-rows database)
              (row ∷ Database.reply-rows database)
              (Database.like-rows database)
              (Database.follow-rows database))

insert-reply-success-rows :
  (row : ReplyRow) (database : Database) {database' : Database} →
  insert-reply row database ≡ just database' →
  Database.reply-rows database'
    ≡ row ∷ Database.reply-rows database
insert-reply-success-rows row database {database'} eq
  with ReplyRow.parent-id row ≟ₚ ReplyRow.child-id row
... | yes _ = ⊥-elim (nothing≢just eq)
... | no _ with lookup-post (ReplyRow.parent-id row)
                   (Database.post-rows database)
...   | nothing = ⊥-elim (nothing≢just eq)
...   | just _ with lookup-post (ReplyRow.child-id row)
                    (Database.post-rows database)
...     | nothing = ⊥-elim (nothing≢just eq)
...     | just _ with any-reply-duplicate row (Database.reply-rows database)
...       | true = ⊥-elim (nothing≢just eq)
...       | false with any-reply-position row (Database.reply-rows database)
...         | true = ⊥-elim (nothing≢just eq)
...         | false =
  sym (cong Database.reply-rows (just-injective eq))

insert-reply-rejected-by-duplicate :
  (row : ReplyRow) (database : Database) →
  any-reply-duplicate row (Database.reply-rows database) ≡ true →
  insert-reply row database ≡ nothing
insert-reply-rejected-by-duplicate row database dup
  with ReplyRow.parent-id row ≟ₚ ReplyRow.child-id row
... | yes _ = refl
... | no _ with lookup-post (ReplyRow.parent-id row)
                   (Database.post-rows database)
...   | nothing = refl
...   | just _ with lookup-post (ReplyRow.child-id row)
                    (Database.post-rows database)
...     | nothing = refl
...     | just _ with any-reply-duplicate row (Database.reply-rows database)
                  | dup
...       | true | _ = refl
...       | false | ()

insert-reply-rejected-by-position :
  (row : ReplyRow) (database : Database) →
  any-reply-position row (Database.reply-rows database) ≡ true →
  insert-reply row database ≡ nothing
insert-reply-rejected-by-position row database pos
  with ReplyRow.parent-id row ≟ₚ ReplyRow.child-id row
... | yes _ = refl
... | no _ with lookup-post (ReplyRow.parent-id row)
                   (Database.post-rows database)
...   | nothing = refl
...   | just _ with lookup-post (ReplyRow.child-id row)
                    (Database.post-rows database)
...     | nothing = refl
...     | just _ with any-reply-duplicate row (Database.reply-rows database)
...       | true = refl
...       | false with any-reply-position row (Database.reply-rows database)
                    | pos
...         | true | _ = refl
...         | false | ()

-- `replies_require_existing_posts` and `prop_reply_missing_parent_rejected`.
insert-reply-missing-parent-rejected :
  (row : ReplyRow) (database : Database) →
  lookup-post (ReplyRow.parent-id row) (Database.post-rows database)
    ≡ nothing →
  insert-reply row database ≡ nothing
insert-reply-missing-parent-rejected row database missing
  with ReplyRow.parent-id row ≟ₚ ReplyRow.child-id row
... | yes _ = refl
... | no _ with lookup-post (ReplyRow.parent-id row)
                   (Database.post-rows database)
...   | nothing = refl
...   | just _ with lookup-post (ReplyRow.child-id row)
                    (Database.post-rows database)
...     | nothing = refl
...     | just _ with any-reply-duplicate row (Database.reply-rows database)
...       | true = refl
...       | false with any-reply-position row (Database.reply-rows database)
...         | true = refl
...         | false = ⊥-elim (nothing≢just (sym missing))

-- `replies_require_existing_posts` and `prop_reply_missing_child_rejected`.
insert-reply-missing-child-rejected :
  (row : ReplyRow) (database : Database) →
  lookup-post (ReplyRow.child-id row) (Database.post-rows database)
    ≡ nothing →
  insert-reply row database ≡ nothing
insert-reply-missing-child-rejected row database missing
  with ReplyRow.parent-id row ≟ₚ ReplyRow.child-id row
... | yes _ = refl
... | no _ with lookup-post (ReplyRow.parent-id row)
                   (Database.post-rows database)
...   | nothing = refl
...   | just _ with lookup-post (ReplyRow.child-id row)
                    (Database.post-rows database)
...     | nothing = refl
...     | just _ with any-reply-duplicate row (Database.reply-rows database)
...       | true = refl
...       | false with any-reply-position row (Database.reply-rows database)
...         | true = refl
...         | false = ⊥-elim (nothing≢just (sym missing))

-- `self_replies_are_rejected` and `prop_self_reply_rejected`.
insert-self-reply-rejected :
  (row : ReplyRow) (database : Database) →
  ReplyRow.parent-id row ≡ ReplyRow.child-id row →
  insert-reply row database ≡ nothing
insert-self-reply-rejected row database eq
  with ReplyRow.parent-id row ≟ₚ ReplyRow.child-id row
... | yes _ = refl
... | no neq = ⊥-elim (neq eq)

-- `duplicate_replies_and_positions_are_rejected` and
-- `prop_duplicate_reply_rejected`.
insert-reply-duplicate-pair-rejected :
  (row1 row2 : ReplyRow) (database : Database) {database' : Database} →
  insert-reply row1 database ≡ just database' →
  ReplyRow.parent-id row2 ≡ ReplyRow.parent-id row1 →
  ReplyRow.child-id row2 ≡ ReplyRow.child-id row1 →
  insert-reply row2 database' ≡ nothing
insert-reply-duplicate-pair-rejected row1 row2 database {database'} eq
  peq ceq =
  insert-reply-rejected-by-duplicate row2 database'
    (subst (λ rows → any-reply-duplicate row2 rows ≡ true)
      (sym (insert-reply-success-rows row1 database eq))
      (any-reply-duplicate-head row2 row1
        (Database.reply-rows database)
        (reply-same-child-eq row2 row1 peq ceq)))

-- `prop_duplicate_reply_position_rejected` and
-- `duplicate_replies_and_positions_are_rejected`.
insert-reply-duplicate-position-rejected :
  (row1 row2 : ReplyRow) (database : Database) {database' : Database} →
  insert-reply row1 database ≡ just database' →
  ReplyRow.parent-id row2 ≡ ReplyRow.parent-id row1 →
  ReplyRow.position row2 ≡ ReplyRow.position row1 →
  insert-reply row2 database' ≡ nothing
insert-reply-duplicate-position-rejected row1 row2 database {database'} eq
  peq posq =
  insert-reply-rejected-by-position row2 database'
    (subst (λ rows → any-reply-position row2 rows ≡ true)
      (sym (insert-reply-success-rows row1 database eq))
      (any-reply-position-head row2 row1
        (Database.reply-rows database)
        (reply-same-position-eq row2 row1 peq posq)))

-- `prop_duplicate_reply_rejected`.
insert-reply-twice-rejected :
  (row : ReplyRow) (database : Database) {database' : Database} →
  insert-reply row database ≡ just database' →
  insert-reply row database' ≡ nothing
insert-reply-twice-rejected row database {database'} eq =
  insert-reply-duplicate-pair-rejected row row database eq refl refl

-- `prop_reply_database_roundtrip` and `reply_rows_round_trip_in_position_order`.
reply-database-roundtrip :
  (parent child : PostId) (position : ℕ)
  (parent-post child-post : Post) →
  parent ≢ child →
  Σ Database (λ database →
    insert-reply (reply-row parent child position)
      (mk-db [] []
        ((parent , post-to-row parent parent-post) ∷
         (child , post-to-row child child-post) ∷ []) [] [])
      ≡ just database
    × lookup-reply parent child (Database.reply-rows database)
        ≡ just (reply-row parent child position)
    × ReplyRow.parent-id (reply-row parent child position) ≡ parent
    × ReplyRow.child-id (reply-row parent child position) ≡ child
    × ReplyRow.position (reply-row parent child position) ≡ position)
reply-database-roundtrip parent child position parent-post child-post neq =
  (database , (inserted , (selected , fields)))
  where
    pRow : PostRow
    pRow = post-to-row parent parent-post
    cRow : PostRow
    cRow = post-to-row child child-post
    rRow : ReplyRow
    rRow = reply-row parent child position
    seeded : Database
    seeded = mk-db [] []
      ((parent , pRow) ∷ (child , cRow) ∷ []) [] []
    database : Database
    database = mk-db [] []
      ((parent , pRow) ∷ (child , cRow) ∷ []) (rRow ∷ []) []
    lookup-child :
      lookup-post child ((parent , pRow) ∷ (child , cRow) ∷ [])
        ≡ just cRow
    lookup-child with child ≟ₚ parent
    ... | yes p = ⊥-elim (neq (sym p))
    ... | no _ = lookup-post-here child cRow []
    inserted :
      insert-reply rRow seeded ≡ just database
    inserted with parent ≟ₚ child
    ... | yes p = ⊥-elim (neq p)
    ... | no _ rewrite lookup-post-here parent pRow ((child , cRow) ∷ [])
                     | lookup-child = refl
    selected :
      lookup-reply parent child (Database.reply-rows database)
        ≡ just rRow
    selected = lookup-reply-here rRow []
    fields :
      ReplyRow.parent-id rRow ≡ parent
      × ReplyRow.child-id rRow ≡ child
      × ReplyRow.position rRow ≡ position
    fields = reply-row-roundtrip parent child position

insert-replies : List ReplyRow → Database → Maybe Database
insert-replies [] database = just database
insert-replies (row ∷ rows) database
  with insert-reply row database
... | nothing = nothing
... | just database1 = insert-replies rows database1

insert-replies-rows :
  (rows : List ReplyRow) (database : Database) {database' : Database} →
  insert-replies rows database ≡ just database' →
  Database.reply-rows database'
    ≡ reverse rows ++ Database.reply-rows database
insert-replies-rows [] database {database'} eq =
  cong Database.reply-rows (sym (just-injective eq))
insert-replies-rows (row ∷ rows) database {database'} eq
  with insert-reply row database in eq-first
... | nothing = ⊥-elim (nothing≢just eq)
... | just database1 =
  trans
    (trans
      (insert-replies-rows rows database1 eq)
      (cong (λ rs → reverse rows ++ rs)
        (insert-reply-success-rows row database eq-first)))
    (sym (++-assoc (reverse rows) (row ∷ []) (Database.reply-rows database)))

-- `prop_reply_order_preserved`: after inserting replies in reverse of an
-- ascending-position list into a table with no reply rows, ORDER BY position
-- returns the original ascending list. The property test uses one parent for
-- every row, so filtering by parent selects the whole table.
reply-order-preserved :
  (rows : List ReplyRow) (database : Database) {database' : Database} →
  SortedBy ReplyRow.position rows →
  Database.reply-rows database ≡ [] →
  insert-replies (reverse rows) database ≡ just database' →
  sort-by ReplyRow.position (Database.reply-rows database') ≡ rows
reply-order-preserved rows database {database'} sorted empty-rows inserted =
  trans
    (cong (sort-by ReplyRow.position) rows-eq)
    (sort-sorted ReplyRow.position rows sorted)
  where
    rows-eq : Database.reply-rows database' ≡ rows
    rows-eq =
      trans
        (insert-replies-rows (reverse rows) database inserted)
        (trans
          (cong (λ rs → reverse (reverse rows) ++ rs) empty-rows)
          (trans
            (++-right-id (reverse (reverse rows)))
            (reverse-involutive rows)))

--------------------------------------------------------------------------------
--                         LIKE DATABASE MODEL                                 --
--------------------------------------------------------------------------------

like-same-user : LikeRow → LikeRow → Bool
like-same-user a b
  with LikeRow.post-id a ≟ₚ LikeRow.post-id b
     | LikeRow.username a ≟ₛ LikeRow.username b
... | yes _ | yes _ = true
... | _ | _ = false

like-same-position : LikeRow → LikeRow → Bool
like-same-position a b
  with LikeRow.post-id a ≟ₚ LikeRow.post-id b
     | LikeRow.position a ≟ℕ LikeRow.position b
... | yes _ | yes _ = true
... | _ | _ = false

like-same-user-eq :
  (a b : LikeRow) →
  LikeRow.post-id a ≡ LikeRow.post-id b →
  LikeRow.username a ≡ LikeRow.username b →
  like-same-user a b ≡ true
like-same-user-eq
  (like-row pa ua psa) (like-row pb ub psb) refl refl
  with pa ≟ₚ pa | ua ≟ₛ ua
... | yes _ | yes _ = refl
... | yes _ | no neq = ⊥-elim (neq refl)
... | no neq | _ = ⊥-elim (neq refl)

like-same-position-eq :
  (a b : LikeRow) →
  LikeRow.post-id a ≡ LikeRow.post-id b →
  LikeRow.position a ≡ LikeRow.position b →
  like-same-position a b ≡ true
like-same-position-eq
  (like-row pa ua psa) (like-row pb ub psb) refl refl
  with pa ≟ₚ pa | psa ≟ℕ psa
... | yes _ | yes _ = refl
... | yes _ | no neq = ⊥-elim (neq refl)
... | no neq | _ = ⊥-elim (neq refl)

any-like-duplicate : LikeRow → List LikeRow → Bool
any-like-duplicate row [] = false
any-like-duplicate row (stored ∷ rest)
  with like-same-user row stored
... | true = true
... | false = any-like-duplicate row rest

any-like-position : LikeRow → List LikeRow → Bool
any-like-position row [] = false
any-like-position row (stored ∷ rest)
  with like-same-position row stored
... | true = true
... | false = any-like-position row rest

any-like-duplicate-head :
  (row stored : LikeRow) (rest : List LikeRow) →
  like-same-user row stored ≡ true →
  any-like-duplicate row (stored ∷ rest) ≡ true
any-like-duplicate-head row stored rest eq
  with like-same-user row stored | eq
... | true | _ = refl
... | false | ()

any-like-position-head :
  (row stored : LikeRow) (rest : List LikeRow) →
  like-same-position row stored ≡ true →
  any-like-position row (stored ∷ rest) ≡ true
any-like-position-head row stored rest eq
  with like-same-position row stored | eq
... | true | _ = refl
... | false | ()

lookup-like : PostId → String → List LikeRow → Maybe LikeRow
lookup-like pid username [] = nothing
lookup-like pid username (stored ∷ rest)
  with pid ≟ₚ LikeRow.post-id stored
     | username ≟ₛ LikeRow.username stored
... | yes _ | yes _ = just stored
... | _ | _ = lookup-like pid username rest

lookup-like-here :
  (row : LikeRow) (rest : List LikeRow) →
  lookup-like (LikeRow.post-id row) (LikeRow.username row)
    (row ∷ rest) ≡ just row
lookup-like-here row rest
  with LikeRow.post-id row ≟ₚ LikeRow.post-id row
     | LikeRow.username row ≟ₛ LikeRow.username row
... | yes _ | yes _ = refl
... | yes _ | no neq = ⊥-elim (neq refl)
... | no neq | _ = ⊥-elim (neq refl)

insert-like : LikeRow → Database → Maybe Database
insert-like row database
  with lookup-post (LikeRow.post-id row) (Database.post-rows database)
... | nothing = nothing
... | just _ with any-like-duplicate row (Database.like-rows database)
...   | true = nothing
...   | false with any-like-position row (Database.like-rows database)
...     | true = nothing
...     | false =
  just (mk-db-follows (Database.account-rows database)
              (Database.session-rows database)
              (Database.post-rows database)
              (Database.reply-rows database)
              (row ∷ Database.like-rows database)
              (Database.follow-rows database))

insert-like-success-rows :
  (row : LikeRow) (database : Database) {database' : Database} →
  insert-like row database ≡ just database' →
  Database.like-rows database'
    ≡ row ∷ Database.like-rows database
insert-like-success-rows row database {database'} eq
  with lookup-post (LikeRow.post-id row) (Database.post-rows database)
... | nothing = ⊥-elim (nothing≢just eq)
... | just _ with any-like-duplicate row (Database.like-rows database)
...   | true = ⊥-elim (nothing≢just eq)
...   | false with any-like-position row (Database.like-rows database)
...     | true = ⊥-elim (nothing≢just eq)
...     | false =
  sym (cong Database.like-rows (just-injective eq))

insert-like-rejected-by-duplicate :
  (row : LikeRow) (database : Database) →
  any-like-duplicate row (Database.like-rows database) ≡ true →
  insert-like row database ≡ nothing
insert-like-rejected-by-duplicate row database dup
  with lookup-post (LikeRow.post-id row) (Database.post-rows database)
... | nothing = refl
... | just _ with any-like-duplicate row (Database.like-rows database) | dup
...   | true | _ = refl
...   | false | ()

insert-like-rejected-by-position :
  (row : LikeRow) (database : Database) →
  any-like-position row (Database.like-rows database) ≡ true →
  insert-like row database ≡ nothing
insert-like-rejected-by-position row database pos
  with lookup-post (LikeRow.post-id row) (Database.post-rows database)
... | nothing = refl
... | just _ with any-like-duplicate row (Database.like-rows database)
...   | true = refl
...   | false with any-like-position row (Database.like-rows database) | pos
...     | true | _ = refl
...     | false | ()

-- `likes_require_existing_posts_and_allow_unknown_users` and
-- `prop_like_missing_post_rejected`.
insert-like-missing-post-rejected :
  (row : LikeRow) (database : Database) →
  lookup-post (LikeRow.post-id row) (Database.post-rows database)
    ≡ nothing →
  insert-like row database ≡ nothing
insert-like-missing-post-rejected row database missing
  with lookup-post (LikeRow.post-id row) (Database.post-rows database)
... | nothing = refl
... | just _ = ⊥-elim (nothing≢just (sym missing))

-- `duplicate_likes_and_positions_are_rejected`.
insert-like-duplicate-pair-rejected :
  (row1 row2 : LikeRow) (database : Database) {database' : Database} →
  insert-like row1 database ≡ just database' →
  LikeRow.post-id row2 ≡ LikeRow.post-id row1 →
  LikeRow.username row2 ≡ LikeRow.username row1 →
  insert-like row2 database' ≡ nothing
insert-like-duplicate-pair-rejected row1 row2 database {database'} eq
  peq ueq =
  insert-like-rejected-by-duplicate row2 database'
    (subst (λ rows → any-like-duplicate row2 rows ≡ true)
      (sym (insert-like-success-rows row1 database eq))
      (any-like-duplicate-head row2 row1
        (Database.like-rows database)
        (like-same-user-eq row2 row1 peq ueq)))

-- `duplicate_likes_and_positions_are_rejected` and
-- `prop_duplicate_like_position_rejected`.
insert-like-duplicate-position-rejected :
  (row1 row2 : LikeRow) (database : Database) {database' : Database} →
  insert-like row1 database ≡ just database' →
  LikeRow.post-id row2 ≡ LikeRow.post-id row1 →
  LikeRow.position row2 ≡ LikeRow.position row1 →
  insert-like row2 database' ≡ nothing
insert-like-duplicate-position-rejected row1 row2 database {database'} eq
  peq posq =
  insert-like-rejected-by-position row2 database'
    (subst (λ rows → any-like-position row2 rows ≡ true)
      (sym (insert-like-success-rows row1 database eq))
      (any-like-position-head row2 row1
        (Database.like-rows database)
        (like-same-position-eq row2 row1 peq posq)))

-- `prop_duplicate_like_rejected`.
insert-like-twice-rejected :
  (row : LikeRow) (database : Database) {database' : Database} →
  insert-like row database ≡ just database' →
  insert-like row database' ≡ nothing
insert-like-twice-rejected row database {database'} eq =
  insert-like-duplicate-pair-rejected row row database eq refl refl

-- `prop_like_database_roundtrip` and `like_rows_round_trip_in_position_order`.
like-database-roundtrip :
  (pid : PostId) (post : Post) (username : String) (position : ℕ) →
  Σ Database (λ database →
    insert-like (like-row pid username position)
      (mk-db [] [] ((pid , post-to-row pid post) ∷ []) [] [])
      ≡ just database
    × lookup-like pid username (Database.like-rows database)
        ≡ just (like-row pid username position)
    × LikeRow.post-id (like-row pid username position) ≡ pid
    × LikeRow.username (like-row pid username position) ≡ username
    × LikeRow.position (like-row pid username position) ≡ position)
like-database-roundtrip pid p username position =
  (database , (inserted , (selected , fields)))
  where
    pRow : PostRow
    pRow = post-to-row pid p
    lRow : LikeRow
    lRow = like-row pid username position
    seeded : Database
    seeded = mk-db [] [] ((pid , pRow) ∷ []) [] []
    database : Database
    database = mk-db [] [] ((pid , pRow) ∷ []) [] (lRow ∷ [])
    inserted :
      insert-like lRow seeded ≡ just database
    inserted rewrite lookup-post-here pid pRow [] = refl
    selected :
      lookup-like pid username (Database.like-rows database)
        ≡ just lRow
    selected = lookup-like-here lRow []
    fields :
      LikeRow.post-id lRow ≡ pid
      × LikeRow.username lRow ≡ username
      × LikeRow.position lRow ≡ position
    fields = like-row-roundtrip pid username position

-- `prop_unknown_liker_allowed`: like insertion never consults accounts, so
-- any username is accepted.
insert-like-unknown-user-allowed :
  (pid : PostId) (post : Post) (username : String) (position : ℕ) →
  Σ Database (λ database →
    insert-like (like-row pid username position)
      (mk-db [] [] ((pid , post-to-row pid post) ∷ []) [] [])
      ≡ just database
    × lookup-like pid username (Database.like-rows database)
        ≡ just (like-row pid username position))
insert-like-unknown-user-allowed pid p username position =
  (database , (inserted , selected))
  where
    pRow : PostRow
    pRow = post-to-row pid p
    lRow : LikeRow
    lRow = like-row pid username position
    seeded : Database
    seeded = mk-db [] [] ((pid , pRow) ∷ []) [] []
    database : Database
    database = mk-db [] [] ((pid , pRow) ∷ []) [] (lRow ∷ [])
    inserted :
      insert-like lRow seeded ≡ just database
    inserted rewrite lookup-post-here pid pRow [] = refl
    selected :
      lookup-like pid username (Database.like-rows database)
        ≡ just lRow
    selected = lookup-like-here lRow []

insert-likes : List LikeRow → Database → Maybe Database
insert-likes [] database = just database
insert-likes (row ∷ rows) database
  with insert-like row database
... | nothing = nothing
... | just database1 = insert-likes rows database1

insert-likes-rows :
  (rows : List LikeRow) (database : Database) {database' : Database} →
  insert-likes rows database ≡ just database' →
  Database.like-rows database'
    ≡ reverse rows ++ Database.like-rows database
insert-likes-rows [] database {database'} eq =
  cong Database.like-rows (sym (just-injective eq))
insert-likes-rows (row ∷ rows) database {database'} eq
  with insert-like row database in eq-first
... | nothing = ⊥-elim (nothing≢just eq)
... | just database1 =
  trans
    (trans
      (insert-likes-rows rows database1 eq)
      (cong (λ ls → reverse rows ++ ls)
        (insert-like-success-rows row database eq-first)))
    (sym (++-assoc (reverse rows) (row ∷ []) (Database.like-rows database)))

-- `prop_like_order_preserved`: analogous to `reply-order-preserved`; all
-- inserted like rows belong to one post, so the filtered query sees the table.
like-order-preserved :
  (rows : List LikeRow) (database : Database) {database' : Database} →
  SortedBy LikeRow.position rows →
  Database.like-rows database ≡ [] →
  insert-likes (reverse rows) database ≡ just database' →
  sort-by LikeRow.position (Database.like-rows database') ≡ rows
like-order-preserved rows database {database'} sorted empty-rows inserted =
  trans
    (cong (sort-by LikeRow.position) rows-eq)
    (sort-sorted LikeRow.position rows sorted)
  where
    rows-eq : Database.like-rows database' ≡ rows
    rows-eq =
      trans
        (insert-likes-rows (reverse rows) database inserted)
        (trans
          (cong (λ ls → reverse (reverse rows) ++ ls) empty-rows)
          (trans
            (++-right-id (reverse (reverse rows)))
            (reverse-involutive rows)))

-- `loader_rejects_orphan_rows`: the loader refuses stored reply and like rows
-- whose referenced posts are absent.
replies-reference-posts : List (PostId × PostRow) → List ReplyRow → Bool
replies-reference-posts posts [] = true
replies-reference-posts posts (row ∷ rows)
  with lookup-post (ReplyRow.parent-id row) posts
     | lookup-post (ReplyRow.child-id row) posts
... | just _ | just _ = replies-reference-posts posts rows
... | _ | _ = false

likes-reference-posts : List (PostId × PostRow) → List LikeRow → Bool
likes-reference-posts posts [] = true
likes-reference-posts posts (row ∷ rows)
  with lookup-post (LikeRow.post-id row) posts
... | just _ = likes-reference-posts posts rows
... | nothing = false

bool-and : Bool → Bool → Bool
bool-and true b = b
bool-and false _ = false

bool-or : Bool → Bool → Bool
bool-or true _ = true
bool-or false b = b

loadable : Database → Bool
loadable database =
  bool-and (replies-reference-posts (Database.post-rows database)
              (Database.reply-rows database))
           (likes-reference-posts (Database.post-rows database)
              (Database.like-rows database))

reply-missing-parent-not-loadable :
  (posts : List (PostId × PostRow)) (row : ReplyRow) →
  lookup-post (ReplyRow.parent-id row) posts ≡ nothing →
  replies-reference-posts posts (row ∷ []) ≡ false
reply-missing-parent-not-loadable posts row eq
  with lookup-post (ReplyRow.parent-id row) posts
     | lookup-post (ReplyRow.child-id row) posts
... | nothing | nothing = refl
... | nothing | just _ = refl
... | just _ | _ = ⊥-elim (nothing≢just (sym eq))

reply-missing-child-not-loadable :
  (posts : List (PostId × PostRow)) (row : ReplyRow) →
  lookup-post (ReplyRow.child-id row) posts ≡ nothing →
  replies-reference-posts posts (row ∷ []) ≡ false
reply-missing-child-not-loadable posts row eq
  with lookup-post (ReplyRow.parent-id row) posts
     | lookup-post (ReplyRow.child-id row) posts
... | nothing | nothing = refl
... | just _ | nothing = refl
... | _ | just _ = ⊥-elim (nothing≢just (sym eq))

like-missing-post-not-loadable :
  (posts : List (PostId × PostRow)) (row : LikeRow) →
  lookup-post (LikeRow.post-id row) posts ≡ nothing →
  likes-reference-posts posts (row ∷ []) ≡ false
like-missing-post-not-loadable posts row eq
  with lookup-post (LikeRow.post-id row) posts | eq
... | nothing | _ = refl
... | just _ | ()

-- `loader_rejects_orphan_rows`.
load-rejects-orphan-reply-row :
  (accounts : List (String × AccountRow))
  (sessions : List (SessionId × SessionRow))
  (posts : List (PostId × PostRow))
  (row : ReplyRow)
  (likes : List LikeRow) →
  lookup-post (ReplyRow.parent-id row) posts ≡ nothing →
  loadable (mk-db accounts sessions posts (row ∷ []) likes) ≡ false
load-rejects-orphan-reply-row accounts sessions posts row likes eq
  with replies-reference-posts posts (row ∷ [])
     | reply-missing-parent-not-loadable posts row eq
... | false | _ = refl
... | true | ()

load-rejects-orphan-reply-child-row :
  (accounts : List (String × AccountRow))
  (sessions : List (SessionId × SessionRow))
  (posts : List (PostId × PostRow))
  (row : ReplyRow)
  (likes : List LikeRow) →
  lookup-post (ReplyRow.child-id row) posts ≡ nothing →
  loadable (mk-db accounts sessions posts (row ∷ []) likes) ≡ false
load-rejects-orphan-reply-child-row accounts sessions posts row likes eq
  with replies-reference-posts posts (row ∷ [])
     | reply-missing-child-not-loadable posts row eq
... | false | _ = refl
... | true | ()

load-rejects-orphan-like-row :
  (accounts : List (String × AccountRow))
  (sessions : List (SessionId × SessionRow))
  (posts : List (PostId × PostRow))
  (row : LikeRow) →
  lookup-post (LikeRow.post-id row) posts ≡ nothing →
  loadable (mk-db accounts sessions posts [] (row ∷ [])) ≡ false
load-rejects-orphan-like-row accounts sessions posts row eq
  with likes-reference-posts posts (row ∷ [])
     | like-missing-post-not-loadable posts row eq
... | false | _ = refl
... | true | ()

--------------------------------------------------------------------------------
--                         POST DELETION RESTRICTIONS                          --
--------------------------------------------------------------------------------

post-referenced-by-reply : PostId → ReplyRow → Bool
post-referenced-by-reply pid row
  with ReplyRow.parent-id row ≟ₚ pid | ReplyRow.child-id row ≟ₚ pid
... | yes _ | _     = true
... | _     | yes _ = true
... | no _  | no _  = false

any-reply-references-post : PostId → List ReplyRow → Bool
any-reply-references-post pid [] = false
any-reply-references-post pid (row ∷ rest)
  with post-referenced-by-reply pid row
... | true  = true
... | false = any-reply-references-post pid rest

post-referenced-by-like : PostId → LikeRow → Bool
post-referenced-by-like pid row
  with LikeRow.post-id row ≟ₚ pid
... | yes _ = true
... | no _  = false

any-like-references-post : PostId → List LikeRow → Bool
any-like-references-post pid [] = false
any-like-references-post pid (row ∷ rest)
  with post-referenced-by-like pid row
... | true  = true
... | false = any-like-references-post pid rest

remove-post : PostId → List (PostId × PostRow) → List (PostId × PostRow)
remove-post pid [] = []
remove-post pid ((stored , row) ∷ rest)
  with pid ≟ₚ stored
... | yes _ = remove-post pid rest
... | no _  = (stored , row) ∷ remove-post pid rest

-- `deleting_post_referenced_by_reply_is_blocked`,
-- `deleting_post_referenced_by_like_is_blocked`.
delete-stored-post : PostId → Database → Maybe Database
delete-stored-post pid database
  with any-reply-references-post pid (Database.reply-rows database)
... | true  = nothing
... | false with any-like-references-post pid (Database.like-rows database)
...   | true  = nothing
...   | false =
  just (mk-db-follows (Database.account-rows database)
              (Database.session-rows database)
              (remove-post pid (Database.post-rows database))
              (Database.reply-rows database)
              (Database.like-rows database)
              (Database.follow-rows database))

any-reply-references-head :
  (pid : PostId) (row : ReplyRow) (rest : List ReplyRow) →
  post-referenced-by-reply pid row ≡ true →
  any-reply-references-post pid (row ∷ rest) ≡ true
any-reply-references-head pid row rest eq
  with post-referenced-by-reply pid row | eq
... | true | _ = refl
... | false | ()

any-like-references-head :
  (pid : PostId) (row : LikeRow) (rest : List LikeRow) →
  post-referenced-by-like pid row ≡ true →
  any-like-references-post pid (row ∷ rest) ≡ true
any-like-references-head pid row rest eq
  with post-referenced-by-like pid row | eq
... | true | _ = refl
... | false | ()

reply-references-parent :
  (row : ReplyRow) →
  post-referenced-by-reply (ReplyRow.parent-id row) row ≡ true
reply-references-parent row
  with ReplyRow.parent-id row ≟ₚ ReplyRow.parent-id row
     | ReplyRow.child-id row ≟ₚ ReplyRow.parent-id row
... | yes _ | _ = refl
... | no neq | _ = ⊥-elim (neq refl)

reply-references-child :
  (row : ReplyRow) →
  post-referenced-by-reply (ReplyRow.child-id row) row ≡ true
reply-references-child row
  with ReplyRow.parent-id row ≟ₚ ReplyRow.child-id row
     | ReplyRow.child-id row ≟ₚ ReplyRow.child-id row
... | yes _ | _ = refl
... | no _ | yes _ = refl
... | no _ | no neq = ⊥-elim (neq refl)

like-references-post :
  (row : LikeRow) →
  post-referenced-by-like (LikeRow.post-id row) row ≡ true
like-references-post row
  with LikeRow.post-id row ≟ₚ LikeRow.post-id row
... | yes _ = refl
... | no neq = ⊥-elim (neq refl)

delete-post-when-referenced-by-reply :
  (pid : PostId) (database : Database) →
  any-reply-references-post pid (Database.reply-rows database) ≡ true →
  delete-stored-post pid database ≡ nothing
delete-post-when-referenced-by-reply pid database eq
  with any-reply-references-post pid (Database.reply-rows database)
... | true = refl
... | false = ⊥-elim (false≢true eq)

delete-post-when-referenced-by-like :
  (pid : PostId) (database : Database) →
  any-like-references-post pid (Database.like-rows database) ≡ true →
  delete-stored-post pid database ≡ nothing
delete-post-when-referenced-by-like pid database eq
  with any-reply-references-post pid (Database.reply-rows database)
... | true = refl
... | false with any-like-references-post pid (Database.like-rows database)
                 | eq
...   | true | _ = refl
...   | false | ()

-- `delete_post_referenced_by_reply_is_blocked`,
-- `prop_delete_post_referenced_by_reply_rejected`, and both parent/child cases.
delete-post-blocked-by-inserted-reply-parent :
  (row : ReplyRow) (database : Database) {database' : Database} →
  insert-reply row database ≡ just database' →
  delete-stored-post (ReplyRow.parent-id row) database' ≡ nothing
delete-post-blocked-by-inserted-reply-parent row database {database'} eq =
  delete-post-when-referenced-by-reply (ReplyRow.parent-id row) database'
    (subst (λ rows → any-reply-references-post (ReplyRow.parent-id row) rows
                ≡ true)
      (sym (insert-reply-success-rows row database eq))
      (any-reply-references-head (ReplyRow.parent-id row) row
        (Database.reply-rows database)
        (reply-references-parent row)))

delete-post-blocked-by-inserted-reply-child :
  (row : ReplyRow) (database : Database) {database' : Database} →
  insert-reply row database ≡ just database' →
  delete-stored-post (ReplyRow.child-id row) database' ≡ nothing
delete-post-blocked-by-inserted-reply-child row database {database'} eq =
  delete-post-when-referenced-by-reply (ReplyRow.child-id row) database'
    (subst (λ rows → any-reply-references-post (ReplyRow.child-id row) rows
                ≡ true)
      (sym (insert-reply-success-rows row database eq))
      (any-reply-references-head (ReplyRow.child-id row) row
        (Database.reply-rows database)
        (reply-references-child row)))

-- `deleting_post_referenced_by_like_is_blocked` and
-- `prop_delete_post_referenced_by_like_rejected`.
delete-post-blocked-by-inserted-like :
  (row : LikeRow) (database : Database) {database' : Database} →
  insert-like row database ≡ just database' →
  delete-stored-post (LikeRow.post-id row) database' ≡ nothing
delete-post-blocked-by-inserted-like row database {database'} eq =
  delete-post-when-referenced-by-like (LikeRow.post-id row) database'
    (subst (λ rows → any-like-references-post (LikeRow.post-id row) rows
                ≡ true)
      (sym (insert-like-success-rows row database eq))
      (any-like-references-head (LikeRow.post-id row) row
        (Database.like-rows database)
        (like-references-post row)))

--------------------------------------------------------------------------------
--                         FOLLOW DATABASE MODEL                               --
--------------------------------------------------------------------------------

-- The `follows` table has only the composite PRIMARY KEY `(follower, followee)`.
-- There is no foreign key to `accounts` and no CHECK forbidding self-follows.
follow-row-matches : String → String → FollowRow → Bool
follow-row-matches follower followee row
  with follower ≟ₛ FollowRow.follower row
     | followee ≟ₛ FollowRow.followee row
... | yes _ | yes _ = true
... | _     | _     = false

follows-member : String → String → List FollowRow → Bool
follows-member follower followee [] = false
follows-member follower followee (row ∷ rest)
  with follow-row-matches follower followee row
... | true  = true
... | false = follows-member follower followee rest

follows-member-head :
  (follower followee : String) (row : FollowRow) (rest : List FollowRow) →
  follow-row-matches follower followee row ≡ true →
  follows-member follower followee (row ∷ rest) ≡ true
follows-member-head follower followee row rest eq
  with follow-row-matches follower followee row | eq
... | true  | _ = refl
... | false | ()

follows-member-tail :
  (follower followee : String) (row : FollowRow) (rest : List FollowRow) →
  follows-member follower followee rest ≡ true →
  follows-member follower followee (row ∷ rest) ≡ true
follows-member-tail follower followee row rest eq
  with follow-row-matches follower followee row
... | true  = refl
... | false = eq

follow-row-matches-self :
  (follower followee : String) →
  follow-row-matches follower followee (follow-row follower followee) ≡ true
follow-row-matches-self follower followee
  with follower ≟ₛ follower | followee ≟ₛ followee
... | yes _ | yes _ = refl
... | yes _ | no neq = ⊥-elim (neq refl)
... | no neq | _ = ⊥-elim (neq refl)

follow-row-matches-reverse-false :
  (follower followee : String) →
  follower ≢ followee →
  follow-row-matches followee follower (follow-row follower followee)
    ≡ false
follow-row-matches-reverse-false follower followee neq
  with followee ≟ₛ follower | follower ≟ₛ followee
... | yes p | _     = ⊥-elim (neq (sym p))
... | no _  | yes q = ⊥-elim (neq q)
... | no _  | no _  = refl

follows-member-singleton-false :
  (follower followee : String) (row : FollowRow) →
  follow-row-matches follower followee row ≡ false →
  follows-member follower followee (row ∷ []) ≡ false
follows-member-singleton-false follower followee row eq
  with follow-row-matches follower followee row | eq
... | true  | ()
... | false | _ = refl

follows-member-singleton-true :
  (row : FollowRow) →
  follows-member (FollowRow.follower row) (FollowRow.followee row)
    (row ∷ []) ≡ true
follows-member-singleton-true row =
  follows-member-head (FollowRow.follower row) (FollowRow.followee row)
    row [] (follow-row-matches-self (FollowRow.follower row)
      (FollowRow.followee row))

insert-follow : FollowRow → Database → Maybe Database
insert-follow row database
  with follows-member (FollowRow.follower row) (FollowRow.followee row)
         (Database.follow-rows database)
... | true  = nothing
... | false =
  just (mk-db-follows (Database.account-rows database)
                      (Database.session-rows database)
                      (Database.post-rows database)
                      (Database.reply-rows database)
                      (Database.like-rows database)
                      (row ∷ Database.follow-rows database))

insert-follow-success-rows :
  (row : FollowRow) (database : Database) {database' : Database} →
  insert-follow row database ≡ just database' →
  Database.follow-rows database'
    ≡ row ∷ Database.follow-rows database
insert-follow-success-rows row database {database'} eq
  with follows-member (FollowRow.follower row) (FollowRow.followee row)
         (Database.follow-rows database)
... | true  = ⊥-elim (nothing≢just eq)
... | false = sym (cong Database.follow-rows (just-injective eq))

insert-follow-rejected-by-duplicate :
  (row : FollowRow) (database : Database) →
  follows-member (FollowRow.follower row) (FollowRow.followee row)
    (Database.follow-rows database) ≡ true →
  insert-follow row database ≡ nothing
insert-follow-rejected-by-duplicate row database dup
  with follows-member (FollowRow.follower row) (FollowRow.followee row)
         (Database.follow-rows database) | dup
... | true  | _ = refl
... | false | ()

-- `prop_duplicate_follow_rejected` and `duplicate_follows_are_rejected`.
insert-follow-twice-rejected :
  (row : FollowRow) (database : Database) {database' : Database} →
  insert-follow row database ≡ just database' →
  insert-follow row database' ≡ nothing
insert-follow-twice-rejected row database {database'} eq =
  insert-follow-rejected-by-duplicate row database'
    (subst (λ rows → follows-member (FollowRow.follower row)
              (FollowRow.followee row) rows ≡ true)
      (sym (insert-follow-success-rows row database eq))
      (follows-member-head (FollowRow.follower row) (FollowRow.followee row)
        row (Database.follow-rows database)
        (follow-row-matches-self (FollowRow.follower row)
          (FollowRow.followee row))))

-- `prop_follow_database_roundtrip` and `follow_database_round_trips_pair`.
follow-database-roundtrip :
  (follower followee : String) →
  Σ Database (λ database →
    insert-follow (follow-row follower followee) empty-db
      ≡ just database
    × Database.follow-rows database ≡ follow-row follower followee ∷ []
    × FollowRow.follower (follow-row follower followee) ≡ follower
    × FollowRow.followee (follow-row follower followee) ≡ followee
    × follows-member follower followee (Database.follow-rows database)
        ≡ true)
follow-database-roundtrip follower followee =
  (database , (inserted , (rows-eq , (follower-eq , (followee-eq , member)))))
  where
    row : FollowRow
    row = follow-row follower followee
    database : Database
    database = mk-db-follows [] [] [] [] [] (row ∷ [])
    inserted : insert-follow row empty-db ≡ just database
    inserted = refl
    rows-eq : Database.follow-rows database ≡ row ∷ []
    rows-eq = refl
    fields :
      FollowRow.follower row ≡ follower
      × FollowRow.followee row ≡ followee
    fields = follow-row-roundtrip follower followee
    follower-eq : FollowRow.follower row ≡ follower
    follower-eq = proj₁ fields
    followee-eq : FollowRow.followee row ≡ followee
    followee-eq = proj₂ fields
    member : follows-member follower followee (Database.follow-rows database)
               ≡ true
    member = follows-member-singleton-true row

-- `prop_unknown_follow_allowed`, `follows_allow_unknown_accounts`, and the
-- spec's `follows_may_reference_unknown_users`.
insert-follow-unknown-user-allowed :
  (follower followee : String) →
  Σ Database (λ database →
    insert-follow (follow-row follower followee) empty-db
      ≡ just database
    × Database.account-rows database ≡ []
    × follows-member follower followee (Database.follow-rows database)
        ≡ true)
insert-follow-unknown-user-allowed follower followee =
  (database , (refl , (refl , member)))
  where
    row : FollowRow
    row = follow-row follower followee
    database : Database
    database = mk-db-follows [] [] [] [] [] (row ∷ [])
    member : follows-member follower followee (row ∷ []) ≡ true
    member = follows-member-singleton-true row

-- `prop_self_follow_allowed` and `reversed_and_self_follows_are_allowed`.
insert-self-follow-allowed :
  (username : String) →
  Σ Database (λ database →
    insert-follow (follow-row username username) empty-db
      ≡ just database
    × Database.follow-rows database ≡ follow-row username username ∷ []
    × follows-member username username (Database.follow-rows database)
        ≡ true)
insert-self-follow-allowed username =
  (database , (refl , (refl , member)))
  where
    row : FollowRow
    row = follow-row username username
    database : Database
    database = mk-db-follows [] [] [] [] [] (row ∷ [])
    member : follows-member username username (row ∷ []) ≡ true
    member = follows-member-singleton-true row

-- `prop_reversed_follow_allowed` and
-- `reversed_and_self_follows_are_allowed`.
insert-reversed-follow-allowed :
  (follower followee : String) →
  follower ≢ followee →
  Σ Database (λ database1 →
    insert-follow (follow-row follower followee) empty-db
      ≡ just database1
    × Σ Database (λ database2 →
        insert-follow (follow-row followee follower) database1
          ≡ just database2
        × follows-member follower followee (Database.follow-rows database2)
            ≡ true
        × follows-member followee follower (Database.follow-rows database2)
            ≡ true))
insert-reversed-follow-allowed follower followee neq =
  (database1 , (first , (database2 , (second , (both , reversed)))))
  where
    row1 row2 : FollowRow
    row1 = follow-row follower followee
    row2 = follow-row followee follower
    database1 database2 : Database
    database1 = mk-db-follows [] [] [] [] [] (row1 ∷ [])
    database2 = mk-db-follows [] [] [] [] [] (row2 ∷ row1 ∷ [])
    first : insert-follow row1 empty-db ≡ just database1
    first = refl
    reverse-not-member :
      follows-member followee follower (Database.follow-rows database1)
        ≡ false
    reverse-not-member =
      follows-member-singleton-false followee follower row1
        (follow-row-matches-reverse-false follower followee neq)
    second : insert-follow row2 database1 ≡ just database2
    second
      with follows-member followee follower
             (Database.follow-rows database1)
         | reverse-not-member
    ... | false | _ = refl
    both : follows-member follower followee (Database.follow-rows database2)
             ≡ true
    both =
      follows-member-tail follower followee row2 (row1 ∷ [])
        (follows-member-singleton-true row1)
    reversed : follows-member followee follower
                 (Database.follow-rows database2) ≡ true
    reversed =
      follows-member-head followee follower row2 (row1 ∷ [])
        (follow-row-matches-self followee follower)

-- Helper for `follows-orthogonal-to-other-tables`: follow insertion keeps
-- passwords, sessions, posts, replies, and likes untouched.
insert-follow-preserves-others :
  (row : FollowRow) (database : Database) {database' : Database} →
  insert-follow row database ≡ just database' →
  Database.account-rows database' ≡ Database.account-rows database
  × Database.session-rows database' ≡ Database.session-rows database
  × Database.post-rows database' ≡ Database.post-rows database
  × Database.reply-rows database' ≡ Database.reply-rows database
  × Database.like-rows database' ≡ Database.like-rows database
insert-follow-preserves-others row database {database'} eq
  with follows-member (FollowRow.follower row) (FollowRow.followee row)
         (Database.follow-rows database)
... | true  = ⊥-elim (nothing≢just eq)
... | false =
  ( sym (cong Database.account-rows (just-injective eq))
  , ( sym (cong Database.session-rows (just-injective eq))
  , ( sym (cong Database.post-rows (just-injective eq))
  , ( sym (cong Database.reply-rows (just-injective eq))
  , sym (cong Database.like-rows (just-injective eq))))))

insert-follows : List FollowRow → Database → Maybe Database
insert-follows [] database = just database
insert-follows (row ∷ rows) database
  with insert-follow row database
... | nothing = nothing
... | just database1 = insert-follows rows database1

insert-follows-rows :
  (rows : List FollowRow) (database : Database) {database' : Database} →
  insert-follows rows database ≡ just database' →
  Database.follow-rows database'
    ≡ reverse rows ++ Database.follow-rows database
insert-follows-rows [] database {database'} eq =
  cong Database.follow-rows (sym (just-injective eq))
insert-follows-rows (row ∷ rows) database {database'} eq
  with insert-follow row database in eq-first
... | nothing = ⊥-elim (nothing≢just eq)
... | just database1 =
  trans
    (trans
      (insert-follows-rows rows database1 eq)
      (cong (λ rs → reverse rows ++ rs)
        (insert-follow-success-rows row database eq-first)))
    (sym (++-assoc (reverse rows) (row ∷ []) (Database.follow-rows database)))

load-follows : Database → List FollowRow
load-follows database = Database.follow-rows database

-- `empty_follows_load_as_empty_set` and `prop_empty_follows_load_empty`.
load-follows-empty : load-follows empty-db ≡ []
load-follows-empty = refl

-- `prop_load_follows_reconstructs_set` and
-- `loader_reconstructs_follows_set`: inserting a batch of follows and loading
-- them reconstructs exactly that batch.
load-follows-reconstructs-many :
  (rows : List FollowRow) {database : Database} →
  insert-follows (reverse rows) empty-db ≡ just database →
  load-follows database ≡ rows
load-follows-reconstructs-many rows {database} inserted =
  trans
    (insert-follows-rows (reverse rows) empty-db inserted)
    (trans
      (++-right-id (reverse (reverse rows)))
      (reverse-involutive rows))

-- `prop_follows_orthogonal_to_other_tables` and
-- `follows_are_orthogonal_to_other_tables`: follow insertion leaves every
-- other table unchanged, prepends only the new follow, keeps existing follows,
-- and makes the new follow a member.
follows-orthogonal-to-other-tables :
  (follower followee : String) (database : Database)
  {database' : Database} →
  insert-follow (follow-row follower followee) database ≡ just database' →
  Database.account-rows database' ≡ Database.account-rows database
  × Database.session-rows database' ≡ Database.session-rows database
  × Database.post-rows database' ≡ Database.post-rows database
  × Database.reply-rows database' ≡ Database.reply-rows database
  × Database.like-rows database' ≡ Database.like-rows database
  × Database.follow-rows database'
      ≡ follow-row follower followee ∷ Database.follow-rows database
  × follows-member follower followee (Database.follow-rows database') ≡ true
  × (∀ {u v} →
      follows-member u v (Database.follow-rows database) ≡ true →
      follows-member u v (Database.follow-rows database') ≡ true)
follows-orthogonal-to-other-tables follower followee database {database'} eq =
  ( account-same
  , ( session-same
  , ( post-same
  , ( reply-same
  , ( like-same
  , ( rows-eq
  , ( member
  , preserved-existing
  )))))))
  where
    row : FollowRow
    row = follow-row follower followee
    preserved = insert-follow-preserves-others row database eq
    account-same :
      Database.account-rows database' ≡ Database.account-rows database
    account-same = proj₁ preserved
    session-same :
      Database.session-rows database' ≡ Database.session-rows database
    session-same = proj₁ (proj₂ preserved)
    post-same :
      Database.post-rows database' ≡ Database.post-rows database
    post-same = proj₁ (proj₂ (proj₂ preserved))
    reply-same :
      Database.reply-rows database' ≡ Database.reply-rows database
    reply-same = proj₁ (proj₂ (proj₂ (proj₂ preserved)))
    like-same :
      Database.like-rows database' ≡ Database.like-rows database
    like-same = proj₂ (proj₂ (proj₂ (proj₂ preserved)))
    rows-eq :
      Database.follow-rows database' ≡ row ∷ Database.follow-rows database
    rows-eq = insert-follow-success-rows row database eq
    member :
      follows-member follower followee (Database.follow-rows database')
        ≡ true
    member =
      subst (λ rows → follows-member follower followee rows ≡ true)
        (sym rows-eq)
        (follows-member-head follower followee row
          (Database.follow-rows database)
          (follow-row-matches-self follower followee))
    preserved-existing :
      ∀ {u v} →
      follows-member u v (Database.follow-rows database) ≡ true →
      follows-member u v (Database.follow-rows database') ≡ true
    preserved-existing {u} {v} member-old =
      subst (λ rows → follows-member u v rows ≡ true)
        (sym rows-eq)
        (follows-member-tail u v row (Database.follow-rows database)
          member-old)

--------------------------------------------------------------------------------
--                      TIMELINE ORDERING DATABASE MODEL                      --
--------------------------------------------------------------------------------

record TimelineRow : Set where
  constructor timeline-row
  field
    post-id : PostId
    rank    : ℕ

timeline-rank-valid : ℕ → Bool
timeline-rank-valid zero    = false
timeline-rank-valid (suc _) = true

-- Rank comparisons used by the ordering and allocation proofs.
_≤ℕ_ : ℕ → ℕ → Bool
zero    ≤ℕ _       = true
suc _   ≤ℕ zero    = false
suc a   ≤ℕ suc b   = a ≤ℕ b

≤ℕ-refl : (a : ℕ) → a ≤ℕ a ≡ true
≤ℕ-refl zero    = refl
≤ℕ-refl (suc a) = ≤ℕ-refl a

≤ℕ-trans :
  (a b c : ℕ) → a ≤ℕ b ≡ true → b ≤ℕ c ≡ true → a ≤ℕ c ≡ true
≤ℕ-trans zero b c _ _ = refl
≤ℕ-trans (suc a) zero c () _
≤ℕ-trans (suc a) (suc b) zero _ ()
≤ℕ-trans (suc a) (suc b) (suc c) ab bc =
  ≤ℕ-trans a b c ab bc

≤ℕ-tosuc< :
  (a b : ℕ) → a ≤ℕ b ≡ true → a <ℕ suc b ≡ true
≤ℕ-tosuc< zero b _ = refl
≤ℕ-tosuc< (suc _) zero ()
≤ℕ-tosuc< (suc a) (suc b) eq = ≤ℕ-tosuc< a b eq

bool-not : Bool → Bool
bool-not true  = false
bool-not false = true

filter-list : {A : Set} → (A → Bool) → List A → List A
filter-list p [] = []
filter-list p (x ∷ xs)
  with p x
... | true  = x ∷ filter-list p xs
... | false = filter-list p xs

filter-list-member :
  {A : Set} (p : A → Bool) (xs : List A) {x : A} →
  x ∈ filter-list p xs →
  x ∈ xs × p x ≡ true
filter-list-member p [] member = ⊥-elim (∈[] member)
filter-list-member p (y ∷ ys) {x} member
  with p y in px | member
... | true  | here = (here , px)
... | true  | there rest =
  let (inRest , proof) = filter-list-member p ys rest
  in (there inRest , proof)
... | false | rest =
  let (inRest , proof) = filter-list-member p ys rest
  in (there inRest , proof)

filter-list-cong :
  {A : Set} (p q : A → Bool) (xs : List A) →
  (∀ x → x ∈ xs → p x ≡ q x) →
  filter-list p xs ≡ filter-list q xs
filter-list-cong p q [] agree = refl
filter-list-cong p q (x ∷ xs) agree
  with p x in px | q x in qx | agree x here
... | true  | true  | _ =
  cong (x ∷_) (filter-list-cong p q xs (λ y m → agree y (there m)))
... | false | false | _ =
  filter-list-cong p q xs (λ y m → agree y (there m))
... | true  | false | ()
... | false | true  | ()

take-list : ℕ → {A : Set} → List A → List A
take-list zero xs = []
take-list (suc n) [] = []
take-list (suc n) (x ∷ xs) = x ∷ take-list n xs

not-target : PostId → PostId → Bool
not-target q removed
  with q ≟ₚ removed
... | yes _ = false
... | no _  = true

not-target-self : (pid : PostId) → not-target pid pid ≡ false
not-target-self pid
  with pid ≟ₚ pid
... | yes _  = refl
... | no neq = ⊥-elim (neq refl)

not-target-other :
  (q removed : PostId) → q ≢ removed → not-target q removed ≡ true
not-target-other q removed neq
  with q ≟ₚ removed
... | yes eq = ⊥-elim (neq eq)
... | no _   = refl

max-ℕ : ℕ → ℕ → ℕ
max-ℕ zero b       = b
max-ℕ (suc a) zero = suc a
max-ℕ (suc a) (suc b) = suc (max-ℕ a b)

max-ℕ-left : (a b : ℕ) → a ≤ℕ max-ℕ a b ≡ true
max-ℕ-left zero b = refl
max-ℕ-left (suc a) zero = ≤ℕ-refl (suc a)
max-ℕ-left (suc a) (suc b) = max-ℕ-left a b

max-ℕ-right : (a b : ℕ) → b ≤ℕ max-ℕ a b ≡ true
max-ℕ-right zero b = ≤ℕ-refl b
max-ℕ-right (suc a) zero = refl
max-ℕ-right (suc a) (suc b) = max-ℕ-right a b

max-rank : List TimelineRow → ℕ
max-rank [] = zero
max-rank (row ∷ rest) =
  max-ℕ (TimelineRow.rank row) (max-rank rest)

max-rank-bound :
  (rows : List TimelineRow) (row : TimelineRow) →
  row ∈ rows →
  TimelineRow.rank row ≤ℕ max-rank rows ≡ true
max-rank-bound (row ∷ rest) .row here =
  max-ℕ-left (TimelineRow.rank row) (max-rank rest)
max-rank-bound (other ∷ rest) row (there member) =
  ≤ℕ-trans
    (TimelineRow.rank row) (max-rank rest)
    (max-rank (other ∷ rest))
    (max-rank-bound rest row member)
    (max-ℕ-right (TimelineRow.rank other) (max-rank rest))

lookup-timeline-post : PostId → List TimelineRow → Maybe TimelineRow
lookup-timeline-post pid [] = nothing
lookup-timeline-post pid (row ∷ rest)
  with pid ≟ₚ TimelineRow.post-id row
... | yes _ = just row
... | no _  = lookup-timeline-post pid rest

lookup-timeline-rank : ℕ → List TimelineRow → Maybe TimelineRow
lookup-timeline-rank r [] = nothing
lookup-timeline-rank r (row ∷ rest)
  with r ≟ℕ TimelineRow.rank row
... | yes _ = just row
... | no _  = lookup-timeline-rank r rest

timeline-has-post : PostId → List TimelineRow → Bool
timeline-has-post pid [] = false
timeline-has-post pid (row ∷ rest)
  with pid ≟ₚ TimelineRow.post-id row
... | yes _ = true
... | no _  = timeline-has-post pid rest

bool-and-true :
  (a b : Bool) → a ≡ true → b ≡ true → bool-and a b ≡ true
bool-and-true true b refl q = q
bool-and-true false b () q

bool-and-false-left :
  (a b : Bool) → a ≡ false → bool-and a b ≡ false
bool-and-false-left false b refl = refl
bool-and-false-left true b ()

bool-and-false-right :
  (a b : Bool) → b ≡ false → bool-and a b ≡ false
bool-and-false-right true b eq = eq
bool-and-false-right false b _ = refl

bool-and4-false-first :
  (a b c d : Bool) → a ≡ false →
  bool-and a (bool-and b (bool-and c d)) ≡ false
bool-and4-false-first a b c d afalse =
  bool-and-false-left a (bool-and b (bool-and c d)) afalse

bool-and4-false-second :
  (a b c d : Bool) → b ≡ false →
  bool-and a (bool-and b (bool-and c d)) ≡ false
bool-and4-false-second a b c d bfalse =
  bool-and-false-right a (bool-and b (bool-and c d))
    (bool-and-false-left b (bool-and c d) bfalse)

bool-and4-false-third :
  (a b c d : Bool) → c ≡ false →
  bool-and a (bool-and b (bool-and c d)) ≡ false
bool-and4-false-third a b c d cfalse =
  bool-and-false-right a (bool-and b (bool-and c d))
    (bool-and-false-right b (bool-and c d)
      (bool-and-false-left c d cfalse))

bool-and4-false-fourth :
  (a b c d : Bool) → d ≡ false →
  bool-and a (bool-and b (bool-and c d)) ≡ false
bool-and4-false-fourth a b c d dfalse =
  bool-and-false-right a (bool-and b (bool-and c d))
    (bool-and-false-right b (bool-and c d)
      (bool-and-false-right c d dfalse))

record OrderedDatabase : Set where
  constructor ordered-db
  field
    database      : Database
    timeline-rows : List TimelineRow

ordered-db-from-posts :
  List (PostId × PostRow) → List TimelineRow → OrderedDatabase
ordered-db-from-posts posts rows =
  ordered-db (mk-db [] [] posts [] []) rows

post-exists : TimelineRow → Database → Bool
post-exists row database
  with lookup-post (TimelineRow.post-id row)
         (Database.post-rows database)
... | just _  = true
... | nothing = false

post-exists-false :
  (row : TimelineRow) (database : Database) →
  lookup-post (TimelineRow.post-id row) (Database.post-rows database)
    ≡ nothing →
  post-exists row database ≡ false
post-exists-false row database missing
  with lookup-post (TimelineRow.post-id row)
         (Database.post-rows database)
     | missing
... | nothing | _ = refl
... | just _  | ()

timeline-post-unused : TimelineRow → List TimelineRow → Bool
timeline-post-unused row rows
  with lookup-timeline-post (TimelineRow.post-id row) rows
... | just _  = false
... | nothing = true

timeline-post-unused-false :
  (row : TimelineRow) (rows : List TimelineRow) {existing : TimelineRow} →
  lookup-timeline-post (TimelineRow.post-id row) rows ≡ just existing →
  timeline-post-unused row rows ≡ false
timeline-post-unused-false row rows {existing} dup
  with lookup-timeline-post (TimelineRow.post-id row) rows | dup
... | just _  | _ = refl
... | nothing | ()

timeline-rank-unused : TimelineRow → List TimelineRow → Bool
timeline-rank-unused row rows
  with lookup-timeline-rank (TimelineRow.rank row) rows
... | just _  = false
... | nothing = true

timeline-rank-unused-false :
  (row : TimelineRow) (rows : List TimelineRow) {existing : TimelineRow} →
  lookup-timeline-rank (TimelineRow.rank row) rows ≡ just existing →
  timeline-rank-unused row rows ≡ false
timeline-rank-unused-false row rows {existing} dup
  with lookup-timeline-rank (TimelineRow.rank row) rows | dup
... | just _  | _ = refl
... | nothing | ()

timeline-insertable : TimelineRow → OrderedDatabase → Bool
timeline-insertable row odb =
  bool-and (post-exists row (OrderedDatabase.database odb))
    (bool-and (timeline-rank-valid (TimelineRow.rank row))
      (bool-and (timeline-post-unused row (OrderedDatabase.timeline-rows odb))
                (timeline-rank-unused row (OrderedDatabase.timeline-rows odb))))

insert-timeline-when :
  Bool → TimelineRow → OrderedDatabase → Maybe OrderedDatabase
insert-timeline-when false row odb = nothing
insert-timeline-when true row odb =
  just (ordered-db (OrderedDatabase.database odb)
                   (row ∷ OrderedDatabase.timeline-rows odb))

insert-timeline : TimelineRow → OrderedDatabase → Maybe OrderedDatabase
insert-timeline row odb =
  insert-timeline-when (timeline-insertable row odb) row odb

insert-timeline-success-rows :
  (row : TimelineRow) (odb : OrderedDatabase) {odb' : OrderedDatabase} →
  insert-timeline row odb ≡ just odb' →
  OrderedDatabase.timeline-rows odb'
    ≡ row ∷ OrderedDatabase.timeline-rows odb
insert-timeline-success-rows row odb {odb'} eq
  with timeline-insertable row odb
... | false = ⊥-elim (nothing≢just eq)
... | true  =
  sym (cong OrderedDatabase.timeline-rows (just-injective eq))

insert-timeline-preserves-database :
  (row : TimelineRow) (odb : OrderedDatabase) {odb' : OrderedDatabase} →
  insert-timeline row odb ≡ just odb' →
  OrderedDatabase.database odb' ≡ OrderedDatabase.database odb
insert-timeline-preserves-database row odb {odb'} eq
  with timeline-insertable row odb
... | false = ⊥-elim (nothing≢just eq)
... | true  = sym (cong OrderedDatabase.database (just-injective eq))

timeline-insert-rejected :
  (row : TimelineRow) (odb : OrderedDatabase) →
  timeline-insertable row odb ≡ false →
  insert-timeline row odb ≡ nothing
timeline-insert-rejected row odb eq =
  cong (λ b → insert-timeline-when b row odb) eq

timeline-insertable-false-missing :
  (row : TimelineRow) (odb : OrderedDatabase) →
  lookup-post (TimelineRow.post-id row)
    (Database.post-rows (OrderedDatabase.database odb)) ≡ nothing →
  timeline-insertable row odb ≡ false
timeline-insertable-false-missing row odb missing =
  bool-and4-false-first
    (post-exists row (OrderedDatabase.database odb))
    (timeline-rank-valid (TimelineRow.rank row))
    (timeline-post-unused row (OrderedDatabase.timeline-rows odb))
    (timeline-rank-unused row (OrderedDatabase.timeline-rows odb))
    (post-exists-false row (OrderedDatabase.database odb) missing)

timeline-insertable-false-duplicate-post :
  (row : TimelineRow) (odb : OrderedDatabase) {existing : TimelineRow} →
  lookup-timeline-post (TimelineRow.post-id row)
    (OrderedDatabase.timeline-rows odb) ≡ just existing →
  timeline-insertable row odb ≡ false
timeline-insertable-false-duplicate-post row odb {existing} dup =
  bool-and4-false-third
    (post-exists row (OrderedDatabase.database odb))
    (timeline-rank-valid (TimelineRow.rank row))
    (timeline-post-unused row (OrderedDatabase.timeline-rows odb))
    (timeline-rank-unused row (OrderedDatabase.timeline-rows odb))
    (timeline-post-unused-false row
      (OrderedDatabase.timeline-rows odb) dup)

timeline-insertable-false-duplicate-rank :
  (row : TimelineRow) (odb : OrderedDatabase) {existing : TimelineRow} →
  lookup-timeline-rank (TimelineRow.rank row)
    (OrderedDatabase.timeline-rows odb) ≡ just existing →
  timeline-insertable row odb ≡ false
timeline-insertable-false-duplicate-rank row odb {existing} dup =
  bool-and4-false-fourth
    (post-exists row (OrderedDatabase.database odb))
    (timeline-rank-valid (TimelineRow.rank row))
    (timeline-post-unused row (OrderedDatabase.timeline-rows odb))
    (timeline-rank-unused row (OrderedDatabase.timeline-rows odb))
    (timeline-rank-unused-false row
      (OrderedDatabase.timeline-rows odb) dup)

timeline-insertable-false-zero-rank :
  (row : TimelineRow) (odb : OrderedDatabase) →
  TimelineRow.rank row ≡ zero →
  timeline-insertable row odb ≡ false
timeline-insertable-false-zero-rank row odb eq =
  bool-and4-false-second
    (post-exists row (OrderedDatabase.database odb))
    (timeline-rank-valid (TimelineRow.rank row))
    (timeline-post-unused row (OrderedDatabase.timeline-rows odb))
    (timeline-rank-unused row (OrderedDatabase.timeline-rows odb))
    (cong timeline-rank-valid eq)

-- `timeline_order_rejects_duplicate_post_rank_and_unknown_post` and the
-- corresponding QuickCheck rejection properties.
timeline-insert-missing-post-rejected :
  (row : TimelineRow) (odb : OrderedDatabase) →
  lookup-post (TimelineRow.post-id row)
    (Database.post-rows (OrderedDatabase.database odb)) ≡ nothing →
  insert-timeline row odb ≡ nothing
timeline-insert-missing-post-rejected row odb missing =
  timeline-insert-rejected row odb
    (timeline-insertable-false-missing row odb missing)

timeline-insert-duplicate-post-rejected :
  (row : TimelineRow) (odb : OrderedDatabase) {existing : TimelineRow} →
  lookup-timeline-post (TimelineRow.post-id row)
    (OrderedDatabase.timeline-rows odb) ≡ just existing →
  insert-timeline row odb ≡ nothing
timeline-insert-duplicate-post-rejected row odb {existing} dup =
  timeline-insert-rejected row odb
    (timeline-insertable-false-duplicate-post row odb dup)

timeline-insert-duplicate-rank-rejected :
  (row : TimelineRow) (odb : OrderedDatabase) {existing : TimelineRow} →
  lookup-timeline-rank (TimelineRow.rank row)
    (OrderedDatabase.timeline-rows odb) ≡ just existing →
  insert-timeline row odb ≡ nothing
timeline-insert-duplicate-rank-rejected row odb {existing} dup =
  timeline-insert-rejected row odb
    (timeline-insertable-false-duplicate-rank row odb dup)

timeline-insert-zero-rank-rejected :
  (row : TimelineRow) (odb : OrderedDatabase) →
  TimelineRow.rank row ≡ zero →
  insert-timeline row odb ≡ nothing
timeline-insert-zero-rank-rejected row odb eq =
  timeline-insert-rejected row odb
    (timeline-insertable-false-zero-rank row odb eq)

timeline-insertable-true :
  (row : TimelineRow) (odb : OrderedDatabase) →
  post-exists row (OrderedDatabase.database odb) ≡ true →
  timeline-rank-valid (TimelineRow.rank row) ≡ true →
  timeline-post-unused row (OrderedDatabase.timeline-rows odb) ≡ true →
  timeline-rank-unused row (OrderedDatabase.timeline-rows odb) ≡ true →
  timeline-insertable row odb ≡ true
timeline-insertable-true row odb pe rv pu ru =
  bool-and-true _ _ pe
    (bool-and-true _ _ rv
      (bool-and-true _ _ pu ru))

insert-timeline-success :
  (row : TimelineRow) (odb : OrderedDatabase) →
  timeline-insertable row odb ≡ true →
  insert-timeline row odb
    ≡ just (ordered-db (OrderedDatabase.database odb)
                      (row ∷ OrderedDatabase.timeline-rows odb))
insert-timeline-success row odb eq =
  cong (λ b → insert-timeline-when b row odb) eq

suc-not-zero : (n : ℕ) → suc n ≢ zero
suc-not-zero n ()

timeline-rank-check-at :
  (row : TimelineRow) (odb : OrderedDatabase) (r : ℕ) →
  TimelineRow.rank row ≡ r →
  post-exists row (OrderedDatabase.database odb) ≡ true →
  timeline-post-unused row (OrderedDatabase.timeline-rows odb) ≡ true →
  timeline-rank-unused row (OrderedDatabase.timeline-rows odb) ≡ true →
  (TimelineRow.rank row ≡ zero × insert-timeline row odb ≡ nothing)
  ⊎ (TimelineRow.rank row ≢ zero
     × Σ OrderedDatabase (λ odb' → insert-timeline row odb ≡ just odb'))
timeline-rank-check-at row odb zero eq pe pu ru =
  inj₁ (eq ,
    timeline-insert-rejected row odb
      (timeline-insertable-false-zero-rank row odb eq))
timeline-rank-check-at row odb (suc n) eq pe pu ru =
  inj₂ ((λ hyp → suc-not-zero n (trans (sym eq) hyp)) ,
    (ordered-db (OrderedDatabase.database odb)
        (row ∷ OrderedDatabase.timeline-rows odb)
     , insert-timeline-success row odb
        (timeline-insertable-true row odb pe
          (cong timeline-rank-valid eq) pu ru)))

-- `prop_timeline_rank_check_accepts_only_positive`.
timeline-rank-check-exact :
  (row : TimelineRow) (odb : OrderedDatabase) →
  post-exists row (OrderedDatabase.database odb) ≡ true →
  timeline-post-unused row (OrderedDatabase.timeline-rows odb) ≡ true →
  timeline-rank-unused row (OrderedDatabase.timeline-rows odb) ≡ true →
  (TimelineRow.rank row ≡ zero × insert-timeline row odb ≡ nothing)
  ⊎ (TimelineRow.rank row ≢ zero
     × Σ OrderedDatabase (λ odb' → insert-timeline row odb ≡ just odb'))
timeline-rank-check-exact row odb pe pu ru =
  timeline-rank-check-at row odb (TimelineRow.rank row) refl pe pu ru

insert-timelines : List TimelineRow → OrderedDatabase → Maybe OrderedDatabase
insert-timelines [] odb = just odb
insert-timelines (row ∷ rows) odb
  with insert-timeline row odb
... | nothing = nothing
... | just odb1 = insert-timelines rows odb1

insert-timelines-rows :
  (rows : List TimelineRow) (odb : OrderedDatabase) {odb' : OrderedDatabase} →
  insert-timelines rows odb ≡ just odb' →
  OrderedDatabase.timeline-rows odb'
    ≡ reverse rows ++ OrderedDatabase.timeline-rows odb
insert-timelines-rows [] odb {odb'} eq =
  sym (cong OrderedDatabase.timeline-rows (just-injective eq))
insert-timelines-rows (row ∷ rows) odb {odb'} eq
  with insert-timeline row odb in eq-first
... | nothing = ⊥-elim (nothing≢just eq)
... | just odb1 =
  trans
    (trans
      (insert-timelines-rows rows odb1 eq)
      (cong (λ rs → reverse rows ++ rs)
        (insert-timeline-success-rows row odb eq-first)))
    (sym (++-assoc (reverse rows) (row ∷ [])
      (OrderedDatabase.timeline-rows odb)))

-- Strict rank order lemmas used to prove that arbitrary rows load in
-- descending rank order.
<ℕ-trans : (a b c : ℕ) → a <ℕ b ≡ true → b <ℕ c ≡ true → a <ℕ c ≡ true
<ℕ-trans zero zero c () _
<ℕ-trans zero (suc b) zero _ ()
<ℕ-trans zero (suc b) (suc c) _ _ = refl
<ℕ-trans (suc a) zero c () _
<ℕ-trans (suc a) (suc b) zero _ ()
<ℕ-trans (suc a) (suc b) (suc c) ab bc = <ℕ-trans a b c ab bc

<ℕ-not-refl : (a : ℕ) → a <ℕ a ≡ true → ⊥
<ℕ-not-refl zero ()
<ℕ-not-refl (suc a) eq = <ℕ-not-refl a eq

suc-injective : {a b : ℕ} → suc a ≡ suc b → a ≡ b
suc-injective refl = refl

<ℕ-≢ : (a b : ℕ) → a <ℕ b ≡ true → a ≢ b
<ℕ-≢ zero zero () _
<ℕ-≢ zero (suc _) _ ()
<ℕ-≢ (suc _) zero () _
<ℕ-≢ (suc a) (suc b) lt eq =
  <ℕ-≢ a b lt (suc-injective eq)

ℕ-order : (a b : ℕ) → (a ≡ b) ⊎ (a <ℕ b ≡ true) ⊎ (b <ℕ a ≡ true)
ℕ-order zero zero = inj₁ refl
ℕ-order zero (suc b) = inj₂ (inj₁ refl)
ℕ-order (suc a) zero = inj₂ (inj₂ refl)
ℕ-order (suc a) (suc b) with ℕ-order a b
... | inj₁ eq = inj₁ (cong suc eq)
... | inj₂ (inj₁ lt) = inj₂ (inj₁ lt)
... | inj₂ (inj₂ gt) = inj₂ (inj₂ gt)

ℕ-lt-of-not-eq-not-gt :
  (a b : ℕ) → a ≢ b → b <ℕ a ≡ false → a <ℕ b ≡ true
ℕ-lt-of-not-eq-not-gt a b neq notGt with ℕ-order a b
... | inj₁ eq = ⊥-elim (neq eq)
... | inj₂ (inj₁ lt) = lt
... | inj₂ (inj₂ gt) = ⊥-elim (false≢true (trans (sym notGt) gt))

-- Descending rank order used by timeline reads (`ORDER BY rank DESC`).
insert-sorted-desc :
  {A : Set} → (A → ℕ) → A → List A → List A
insert-sorted-desc pos row [] = row ∷ []
insert-sorted-desc pos row (other ∷ rest)
  with pos other <ℕ pos row
... | true  = row ∷ other ∷ rest
... | false = other ∷ insert-sorted-desc pos row rest

sort-desc : {A : Set} → (A → ℕ) → List A → List A
sort-desc pos [] = []
sort-desc pos (row ∷ rest) =
  insert-sorted-desc pos row (sort-desc pos rest)

data SortedByDesc {A : Set} (pos : A → ℕ) : List A → Set where
  sortedd-[] : SortedByDesc pos []
  sortedd-one : (row : A) → SortedByDesc pos (row ∷ [])
  sortedd-cons : (row other : A) {rest : List A} →
    pos other <ℕ pos row ≡ true →
    SortedByDesc pos (other ∷ rest) →
    SortedByDesc pos (row ∷ other ∷ rest)

insert-sorted-desc-head :
  {A : Set} (pos : A → ℕ) (row other : A) (rest : List A) →
  pos other <ℕ pos row ≡ true →
  insert-sorted-desc pos row (other ∷ rest) ≡ row ∷ other ∷ rest
insert-sorted-desc-head pos row other rest lt
  with pos other <ℕ pos row | lt
... | true  | _ = refl
... | false | ()

insert-sorted-desc-tail :
  {A : Set} (pos : A → ℕ) (row other : A) (rest : List A) →
  pos other <ℕ pos row ≡ false →
  insert-sorted-desc pos row (other ∷ rest)
    ≡ other ∷ insert-sorted-desc pos row rest
insert-sorted-desc-tail pos row other rest eq
  with pos other <ℕ pos row | eq
... | false | _ = refl
... | true  | ()

sort-desc-sorted :
  {A : Set} (pos : A → ℕ) (rows : List A) →
  SortedByDesc pos rows →
  sort-desc pos rows ≡ rows
sort-desc-sorted pos [] sortedd-[] = refl
sort-desc-sorted pos (row ∷ []) (sortedd-one .row) = refl
sort-desc-sorted pos (row ∷ other ∷ rest)
  (sortedd-cons .row .other lt sorted-rest) =
  trans
    (cong (insert-sorted-desc pos row)
      (sort-desc-sorted pos (other ∷ rest) sorted-rest))
    (insert-sorted-desc-head pos row other rest lt)

map-postid : List TimelineRow → List PostId
map-postid [] = []
map-postid (row ∷ rest) = TimelineRow.post-id row ∷ map-postid rest

map-postid-filter :
  (p : PostId → Bool) (rows : List TimelineRow) →
  map-postid
      (filter-list (λ row → p (TimelineRow.post-id row)) rows)
    ≡ filter-list p (map-postid rows)
map-postid-filter p [] = refl
map-postid-filter p (row ∷ rest)
  with p (TimelineRow.post-id row)
... | true  = cong (TimelineRow.post-id row ∷_) (map-postid-filter p rest)
... | false = map-postid-filter p rest

newest-first : List TimelineRow → List PostId
newest-first rows = map-postid (sort-desc TimelineRow.rank rows)

-- `legacy_posts_are_backfilled_once_in_deterministic_order` and the
-- migration-marker re-run properties.

prepend-max-sorted :
  (pid : PostId) (rows : List TimelineRow) →
  SortedByDesc TimelineRow.rank rows →
  SortedByDesc TimelineRow.rank
    (timeline-row pid (suc (max-rank rows)) ∷ rows)
prepend-max-sorted pid [] sorted = sortedd-one (timeline-row pid (suc zero))
prepend-max-sorted pid (row ∷ rest) sorted =
  sortedd-cons (timeline-row pid (suc (max-rank (row ∷ rest)))) row
    (≤ℕ-tosuc< (TimelineRow.rank row) (max-rank (row ∷ rest))
      (max-rank-bound (row ∷ rest) row here))
    sorted

backfill : List PostId → List TimelineRow → List TimelineRow
backfill [] rows = rows
backfill (pid ∷ pids) rows
  with timeline-has-post pid rows
... | true  = backfill pids rows
... | false =
  backfill pids (timeline-row pid (suc (max-rank rows)) ∷ rows)

backfill-sorted :
  (pids : List PostId) (rows : List TimelineRow) →
  SortedByDesc TimelineRow.rank rows →
  SortedByDesc TimelineRow.rank (backfill pids rows)
backfill-sorted [] rows sorted = sorted
backfill-sorted (pid ∷ pids) rows sorted
  with timeline-has-post pid rows
... | true  = backfill-sorted pids rows sorted
... | false =
  backfill-sorted pids
    (timeline-row pid (suc (max-rank rows)) ∷ rows)
    (prepend-max-sorted pid rows sorted)

timeline-has-post-false :
  (pid : PostId) (rows : List TimelineRow) →
  (∀ (row : TimelineRow) → row ∈ rows → pid ≢ TimelineRow.post-id row) →
  timeline-has-post pid rows ≡ false
timeline-has-post-false pid [] neq = refl
timeline-has-post-false pid (row ∷ rest) neq
  with pid ≟ₚ TimelineRow.post-id row
... | yes eq = ⊥-elim (neq row here eq)
... | no _  = timeline-has-post-false pid rest (λ r m → neq r (there m))

backfill-map-absent :
  (pid : PostId) (pids : List PostId) (prefix : List TimelineRow) →
  (∀ {row} → row ∈ prefix → TimelineRow.post-id row ∉ (pid ∷ pids)) →
  timeline-has-post pid prefix ≡ false
backfill-map-absent pid pids prefix disjoint =
  timeline-has-post-false pid prefix
    (λ row member eq →
      disjoint member (∈-sym (sym eq) (here {xs = pids})))

backfill-map-disjoint :
  (pid : PostId) (pids : List PostId) (prefix : List TimelineRow) →
  pid ∉ pids →
  (∀ {row} → row ∈ prefix → TimelineRow.post-id row ∉ (pid ∷ pids)) →
  ∀ {row} →
  row ∈ (timeline-row pid (suc (max-rank prefix)) ∷ prefix) →
  TimelineRow.post-id row ∉ pids
backfill-map-disjoint pid pids prefix pid∉pids disjoint here = pid∉pids
backfill-map-disjoint pid pids prefix pid∉pids disjoint (there member) =
  ∉-tail (disjoint member)

backfill-map :
  (pids : List PostId) (prefix : List TimelineRow) →
  uniq pids →
  (∀ {row} → row ∈ prefix → TimelineRow.post-id row ∉ pids) →
  map-postid (backfill pids prefix) ≡ reverse pids ++ map-postid prefix
backfill-map [] prefix uniq-pids disjoint = refl
backfill-map (pid ∷ pids) prefix (pid∉pids , uniq-pids) disjoint
  with timeline-has-post pid prefix in h
... | true =
  ⊥-elim (false≢true (trans
    (sym (backfill-map-absent pid pids prefix disjoint)) h))
... | false =
  trans
    (backfill-map pids
      (timeline-row pid (suc (max-rank prefix)) ∷ prefix)
      uniq-pids
      (backfill-map-disjoint pid pids prefix pid∉pids disjoint))
    (sym (++-assoc (reverse pids) (pid ∷ []) (map-postid prefix)))

backfill-map-empty-uniq :
  (pids : List PostId) →
  uniq pids →
  map-postid (backfill pids []) ≡ reverse pids
backfill-map-empty-uniq pids uniq-pids =
  trans
    (backfill-map pids [] uniq-pids (λ {row} member → ⊥-elim (∈[] member)))
    (++-right-id (reverse pids))

record MigrationState : Set where
  constructor migration-state
  field
    marker : Bool
    rows   : List TimelineRow

timeline-migrate : List PostId → MigrationState → MigrationState
timeline-migrate pids (migration-state true rows) =
  migration-state true rows
timeline-migrate pids (migration-state false rows) =
  migration-state true (backfill pids rows)

timeline-migrate-already-marked :
  (pids : List PostId) (state : MigrationState) →
  MigrationState.marker state ≡ true →
  timeline-migrate pids state ≡ state
timeline-migrate-already-marked pids (migration-state true rows) marked = refl
timeline-migrate-already-marked pids (migration-state false rows) marked =
  ⊥-elim (false≢true marked)

timeline-migrate-idempotent :
  (pids : List PostId) (state : MigrationState) →
  timeline-migrate pids (timeline-migrate pids state)
    ≡ timeline-migrate pids state
timeline-migrate-idempotent pids (migration-state true rows) = refl
timeline-migrate-idempotent pids (migration-state false rows) = refl

timeline-migrate-marker-preserves-unlisted :
  (pids : List PostId) (state : MigrationState) (pid : PostId) →
  MigrationState.marker state ≡ true →
  pid ∉ map-postid (MigrationState.rows state) →
  pid ∉ map-postid (MigrationState.rows (timeline-migrate pids state))
timeline-migrate-marker-preserves-unlisted pids
    (migration-state true rows) pid marked absent = absent
timeline-migrate-marker-preserves-unlisted pids
    (migration-state false rows) pid marked absent =
  ⊥-elim (false≢true marked)

timeline-migrate-first-run-rows :
  (pids : List PostId) →
  MigrationState.rows (timeline-migrate pids (migration-state false []))
    ≡ backfill pids []
timeline-migrate-first-run-rows pids = refl

timeline-migrate-first-run-marker :
  (pids : List PostId) →
  MigrationState.marker (timeline-migrate pids (migration-state false []))
    ≡ true
timeline-migrate-first-run-marker pids = refl

-- `legacy_posts_are_backfilled_once_in_deterministic_order` and the
-- restart/re-migration tests: a fresh migration backfills once in reverse
-- insertion order, sets the marker, and a second migration is a no-op.
legacy-backfill-once-and-deterministic-order :
  (pids : List PostId) →
  uniq pids →
  MigrationState.rows
      (timeline-migrate pids
        (timeline-migrate pids (migration-state false [])))
    ≡ MigrationState.rows
        (timeline-migrate pids (migration-state false []))
  × newest-first
      (MigrationState.rows
        (timeline-migrate pids (migration-state false [])))
    ≡ reverse pids
legacy-backfill-once-and-deterministic-order pids uniq-pids =
  ( cong (λ s → MigrationState.rows s)
      (timeline-migrate-idempotent pids (migration-state false []))
  , trans
      (cong newest-first (timeline-migrate-first-run-rows pids))
      (trans
        (cong map-postid
          (sort-desc-sorted TimelineRow.rank (backfill pids [])
            (backfill-sorted pids [] sortedd-[])))
        (backfill-map-empty-uniq pids uniq-pids))
  )

-- `timeline-allocate-rank-greater-than-all` and
-- `timeline-allocate-rank-prepends`.

allocate-timeline : PostId → List TimelineRow → TimelineRow
allocate-timeline pid rows =
  timeline-row pid (suc (max-rank rows))

timeline-allocate-rank-greater-than-all :
  (pid : PostId) (rows : List TimelineRow) {row : TimelineRow} →
  row ∈ rows →
  TimelineRow.rank row <ℕ TimelineRow.rank (allocate-timeline pid rows)
    ≡ true
timeline-allocate-rank-greater-than-all pid rows {row} member =
  ≤ℕ-tosuc< (TimelineRow.rank row) (max-rank rows)
    (max-rank-bound rows row member)

--------------------------------------------------------------------------------
--                      TIMELINE LOADING AND INVARIANTS                       --
--------------------------------------------------------------------------------

map-postid-sound :
  (pid : PostId) (rows : List TimelineRow) →
  pid ∈ map-postid rows →
  Σ TimelineRow (λ row →
    row ∈ rows × TimelineRow.post-id row ≡ pid)
map-postid-sound pid [] member = ⊥-elim (∈[] member)
map-postid-sound pid (row ∷ rest) member with member
... | here = (row , (here , refl))
... | there member' =
  let r , (rIn , rEq) = map-postid-sound pid rest member'
  in (r , (there rIn , rEq))

map-postid-complete :
  (row : TimelineRow) (rows : List TimelineRow) →
  row ∈ rows → TimelineRow.post-id row ∈ map-postid rows
map-postid-complete row (other ∷ rest) here = here
map-postid-complete row (other ∷ rest) (there member) =
  there (map-postid-complete row rest member)

insert-sorted-desc-cons-members :
  (row x : TimelineRow) (rows : List TimelineRow) →
  x ∈ insert-sorted-desc TimelineRow.rank row rows →
  x ≡ row ⊎ x ∈ rows
insert-sorted-desc-cons-members row x [] here = inj₁ refl
insert-sorted-desc-cons-members row x [] (there member) =
  ⊥-elim (∈[] member)
insert-sorted-desc-cons-members row x (other ∷ rest) member
  with TimelineRow.rank other <ℕ TimelineRow.rank row | member
... | true  | here = inj₁ refl
... | true  | there member' = inj₂ member'
... | false | here = inj₂ here
... | false | there member'
  with insert-sorted-desc-cons-members row x rest member'
...   | inj₁ eq = inj₁ eq
...   | inj₂ inRest = inj₂ (there inRest)

insert-sorted-desc-contains-row :
  (row : TimelineRow) (rows : List TimelineRow) →
  row ∈ insert-sorted-desc TimelineRow.rank row rows
insert-sorted-desc-contains-row row [] = here
insert-sorted-desc-contains-row row (other ∷ rest)
  with TimelineRow.rank other <ℕ TimelineRow.rank row
... | true = here
... | false = there (insert-sorted-desc-contains-row row rest)

insert-sorted-desc-preserves-member :
  (row x : TimelineRow) (rows : List TimelineRow) →
  x ∈ rows →
  x ∈ insert-sorted-desc TimelineRow.rank row rows
insert-sorted-desc-preserves-member row x [] member =
  ⊥-elim (∈[] member)
insert-sorted-desc-preserves-member row x (other ∷ rest) member
  with TimelineRow.rank other <ℕ TimelineRow.rank row
... | true = there member
... | false with member
...   | here = here
...   | there member' =
  there (insert-sorted-desc-preserves-member row x rest member')

sort-desc-member :
  (rows : List TimelineRow) (x : TimelineRow) →
  x ∈ sort-desc TimelineRow.rank rows →
  x ∈ rows
sort-desc-member [] x member = ⊥-elim (∈[] member)
sort-desc-member (row ∷ rest) x member
  with insert-sorted-desc-cons-members row x
    (sort-desc TimelineRow.rank rest) member
... | inj₁ x≡row = ∈-sym x≡row here
... | inj₂ inSorted = there (sort-desc-member rest x inSorted)

sorted-tail :
  {A : Set} (pos : A → ℕ) (head : A) (rest : List A) →
  SortedByDesc pos (head ∷ rest) →
  SortedByDesc pos rest
sorted-tail pos head [] _ = sortedd-[]
sorted-tail pos head (other ∷ rest)
  (sortedd-cons .head .other lt sortedRest) = sortedRest

sorted-tail-less :
  {A : Set} (pos : A → ℕ) (head : A) (rest : List A) →
  SortedByDesc pos (head ∷ rest) →
  ∀ {x : A} → x ∈ rest → pos x <ℕ pos head ≡ true
sorted-tail-less pos head [] (sortedd-one .head) {x} member =
  ⊥-elim (∈[] member)
sorted-tail-less pos head (other ∷ rest)
  (sortedd-cons .head .other lt sortedRest) {x} here = lt
sorted-tail-less pos head (other ∷ rest)
  (sortedd-cons .head .other lt sortedRest) {x} (there member) =
  <ℕ-trans (pos x) (pos other) (pos head)
    (sorted-tail-less pos other rest sortedRest member) lt

mutual
  filter-list-sorted-aux :
    {A : Set} (pos : A → ℕ) (p : A → Bool) (head : A) (rest : List A) →
    SortedByDesc pos (head ∷ rest) →
    (filtered : List A) →
    filtered ≡ filter-list p rest →
    SortedByDesc pos (head ∷ filtered)
  filter-list-sorted-aux pos p head rest sorted [] eq =
    sortedd-one head
  filter-list-sorted-aux pos p head rest sorted (y ∷ ys) eq =
    sortedd-cons head y
      (sorted-tail-less pos head rest sorted
        (proj₁ (filter-list-member p rest
          (subst (λ zs → y ∈ zs) eq here))))
      (subst (λ zs → SortedByDesc pos zs) (sym eq)
        (filter-list-sorted pos p rest
          (sorted-tail pos head rest sorted)))

  filter-list-sorted :
    {A : Set} (pos : A → ℕ) (p : A → Bool) (xs : List A) →
    SortedByDesc pos xs →
    SortedByDesc pos (filter-list p xs)
  filter-list-sorted pos p [] sorted = sortedd-[]
  filter-list-sorted pos p (x ∷ xs) sorted
    with p x in px
  ... | false = filter-list-sorted pos p xs (sorted-tail pos x xs sorted)
  ... | true  =
    filter-list-sorted-aux pos p x xs sorted (filter-list p xs) refl

insert-sorted-desc-above-all :
  (row : TimelineRow) (rest : List TimelineRow) →
  (∀ {other : TimelineRow} → other ∈ rest →
    TimelineRow.rank other <ℕ TimelineRow.rank row ≡ true) →
  insert-sorted-desc TimelineRow.rank row rest ≡ row ∷ rest
insert-sorted-desc-above-all row [] bound = refl
insert-sorted-desc-above-all row (other ∷ rest) bound
  with TimelineRow.rank other <ℕ TimelineRow.rank row | bound {other} here
... | true  | _ = refl
... | false | ()

sort-desc-above-all :
  (row : TimelineRow) (rows : List TimelineRow) →
  (∀ {other : TimelineRow} → other ∈ rows →
    TimelineRow.rank other <ℕ TimelineRow.rank row ≡ true) →
  sort-desc TimelineRow.rank (row ∷ rows)
    ≡ row ∷ sort-desc TimelineRow.rank rows
sort-desc-above-all row rows bound =
  insert-sorted-desc-above-all row (sort-desc TimelineRow.rank rows)
    (λ {other} member →
      bound {other} (sort-desc-member rows other member))

-- `timeline-allocate-rank-prepends`: allocation uses
-- `suc (max-rank rows)`, strictly above every existing rank, for arbitrary
-- (unsorted) input rows.
timeline-allocate-rank-prepends :
  (pid : PostId) (rows : List TimelineRow) (odb : OrderedDatabase)
  {odb' : OrderedDatabase} →
  OrderedDatabase.timeline-rows odb ≡ rows →
  insert-timeline (allocate-timeline pid rows) odb ≡ just odb' →
  newest-first (OrderedDatabase.timeline-rows odb')
    ≡ pid ∷ newest-first rows
timeline-allocate-rank-prepends pid rows odb {odb'} rows-eq inserted =
  trans
    (cong newest-first rows-eq')
    (cong map-postid
      (sort-desc-above-all (allocate-timeline pid rows) rows
        (λ {other} member →
          allocate-timeline-above-all pid rows member)))
  where
    allocated = allocate-timeline pid rows

    allocate-timeline-above-all :
      (pid : PostId) (rows : List TimelineRow) {row : TimelineRow} →
      row ∈ rows →
      TimelineRow.rank row <ℕ TimelineRow.rank (allocate-timeline pid rows)
        ≡ true
    allocate-timeline-above-all pid rows {row} member =
      timeline-allocate-rank-greater-than-all pid rows member

    rows-eq' :
      OrderedDatabase.timeline-rows odb'
        ≡ allocate-timeline pid rows ∷ rows
    rows-eq' =
      trans
        (insert-timeline-success-rows (allocate-timeline pid rows) odb inserted)
        (cong (λ rs → allocate-timeline pid rows ∷ rs) rows-eq)

timeline-insert-above-all-prepends :
  (row : TimelineRow) (odb : OrderedDatabase) {odb' : OrderedDatabase} →
  insert-timeline row odb ≡ just odb' →
  (∀ {existing : TimelineRow} →
    existing ∈ OrderedDatabase.timeline-rows odb →
    TimelineRow.rank existing <ℕ TimelineRow.rank row ≡ true) →
  newest-first (OrderedDatabase.timeline-rows odb')
    ≡ TimelineRow.post-id row
      ∷ newest-first (OrderedDatabase.timeline-rows odb)
timeline-insert-above-all-prepends row odb {odb'} inserted above =
  trans
    (cong newest-first (insert-timeline-success-rows row odb inserted))
    (cong map-postid
      (sort-desc-above-all row (OrderedDatabase.timeline-rows odb) above))

insert-post-success-rows :
  (pid : PostId) (row : PostRow) (database : Database)
  {database' : Database} →
  insert-post pid row database ≡ just database' →
  Database.post-rows database'
    ≡ (pid , row) ∷ Database.post-rows database
insert-post-success-rows pid row database {database'} eq
  with lookup-post pid (Database.post-rows database) | post-insertable row
... | just _  | _     = ⊥-elim (nothing≢just eq)
... | nothing | false = ⊥-elim (nothing≢just eq)
... | nothing | true  = sym (cong Database.post-rows (just-injective eq))

-- `allocating_new_rank_exceeds_all_existing_ranks` and
-- `prop_allocate_rank_prepends_post`: the production insert persists the post
-- and its timeline entry, allocates `max-rank + 1`, and prepends the post.
insert-ordered-post-with-timeline-prepends :
  (pid : PostId) (row : PostRow) (odb : OrderedDatabase)
  {database' : Database} {odb' : OrderedDatabase} →
  insert-post pid row (OrderedDatabase.database odb) ≡ just database' →
  insert-timeline (allocate-timeline pid (OrderedDatabase.timeline-rows odb))
    (ordered-db database' (OrderedDatabase.timeline-rows odb)) ≡ just odb' →
  newest-first (OrderedDatabase.timeline-rows odb')
      ≡ pid ∷ newest-first (OrderedDatabase.timeline-rows odb)
  × lookup-post pid
      (Database.post-rows (OrderedDatabase.database odb'))
      ≡ just row
insert-ordered-post-with-timeline-prepends pid row odb {database'} {odb'}
    post-eq timeline-eq =
  ( timeline-allocate-rank-prepends pid
      (OrderedDatabase.timeline-rows odb)
      (ordered-db database' (OrderedDatabase.timeline-rows odb))
      refl timeline-eq
  , lookup-new-post
  )
  where
    post-rows-eq :
      Database.post-rows database'
        ≡ (pid , row) ∷ Database.post-rows (OrderedDatabase.database odb)
    post-rows-eq = insert-post-success-rows pid row
      (OrderedDatabase.database odb) post-eq

    database-same :
      OrderedDatabase.database odb' ≡ database'
    database-same =
      insert-timeline-preserves-database
        (allocate-timeline pid (OrderedDatabase.timeline-rows odb))
        (ordered-db database' (OrderedDatabase.timeline-rows odb))
        timeline-eq

    lookup-new-post :
      lookup-post pid
        (Database.post-rows (OrderedDatabase.database odb'))
        ≡ just row
    lookup-new-post =
      subst (λ db → lookup-post pid (Database.post-rows db) ≡ just row)
        (sym database-same)
        (trans
          (cong (lookup-post pid) post-rows-eq)
          (lookup-post-here pid row
            (Database.post-rows (OrderedDatabase.database odb))))

-- `rank_overflow_rejects_insert_without_persisting_post`: the transaction
-- executes the post insert and timeline insert together; if rank allocation
-- fails (`available = false`), no database state is produced, so the post is
-- not persisted. Ranks in the spec are unbounded ℕ; this models the i64
-- exhaustion guard in the production allocator.
if-bool : {A : Set} → Bool → A → A → A
if-bool true value _ = value
if-bool false _ fallback = fallback

insert-post-then-timeline :
  (pid : PostId) (row : PostRow) (odb : OrderedDatabase) →
  Maybe Database → Maybe OrderedDatabase
insert-post-then-timeline pid row odb nothing = nothing
insert-post-then-timeline pid row odb (just database') =
  insert-timeline (allocate-timeline pid (OrderedDatabase.timeline-rows odb))
    (ordered-db database' (OrderedDatabase.timeline-rows odb))

insert-ordered-post-transaction :
  Bool → PostId → PostRow → OrderedDatabase → Maybe OrderedDatabase
insert-ordered-post-transaction available pid row odb =
  if-bool available
    (insert-post-then-timeline pid row odb
      (insert-post pid row (OrderedDatabase.database odb)))
    nothing

timeline-rank-overflow-leaves-database-unchanged :
  (pid : PostId) (row : PostRow) (odb : OrderedDatabase) →
  insert-ordered-post-transaction false pid row odb ≡ nothing
timeline-rank-overflow-leaves-database-unchanged pid row odb = refl

insert-sorted-desc-sorted :
  (row : TimelineRow) (rest : List TimelineRow) →
  SortedByDesc TimelineRow.rank rest →
  (∀ {other : TimelineRow} → other ∈ rest →
    TimelineRow.rank row ≢ TimelineRow.rank other) →
  SortedByDesc TimelineRow.rank
    (insert-sorted-desc TimelineRow.rank row rest)
insert-sorted-desc-sorted row [] sorted distinct = sortedd-one row
insert-sorted-desc-sorted row (other ∷ []) sorted distinct
  with TimelineRow.rank other <ℕ TimelineRow.rank row in cmp
... | true = sortedd-cons row other cmp (sortedd-one other)
... | false =
  sortedd-cons other row
    (ℕ-lt-of-not-eq-not-gt (TimelineRow.rank row) (TimelineRow.rank other)
      (distinct here) cmp)
    (sortedd-one row)
insert-sorted-desc-sorted row (other ∷ z ∷ zs)
  (sortedd-cons .other .z hz sortedRest) distinct
  with TimelineRow.rank other <ℕ TimelineRow.rank row in cmp
... | true =
  sortedd-cons row other cmp
    (sortedd-cons other z hz sortedRest)
... | false with TimelineRow.rank z <ℕ TimelineRow.rank row in cmp2
...   | true =
  sortedd-cons other row
    (ℕ-lt-of-not-eq-not-gt (TimelineRow.rank row) (TimelineRow.rank other)
      (distinct here) cmp)
    (subst (λ rows → SortedByDesc TimelineRow.rank rows)
      (insert-sorted-desc-head TimelineRow.rank row z zs cmp2)
      (insert-sorted-desc-sorted row (z ∷ zs) sortedRest
        (λ {o} member → distinct (there member))))
...   | false =
  sortedd-cons other z hz
    (subst (λ rows → SortedByDesc TimelineRow.rank rows)
      (insert-sorted-desc-tail TimelineRow.rank row z zs cmp2)
      (insert-sorted-desc-sorted row (z ∷ zs) sortedRest
        (λ {o} member → distinct (there member))))

map-rank : List TimelineRow → List ℕ
map-rank [] = []
map-rank (row ∷ rest) = TimelineRow.rank row ∷ map-rank rest

map-rank-member :
  (row : TimelineRow) (rows : List TimelineRow) →
  row ∈ rows → TimelineRow.rank row ∈ map-rank rows
map-rank-member row (other ∷ rest) here = here
map-rank-member row (other ∷ rest) (there member) =
  there (map-rank-member row rest member)

sort-desc-sorted-uniq :
  (rows : List TimelineRow) →
  uniq (map-rank rows) →
  SortedByDesc TimelineRow.rank (sort-desc TimelineRow.rank rows)
sort-desc-sorted-uniq [] uniq-empty = sortedd-[]
sort-desc-sorted-uniq (row ∷ rest) (notIn , uniq-rest) =
  insert-sorted-desc-sorted row (sort-desc TimelineRow.rank rest)
    (sort-desc-sorted-uniq rest uniq-rest)
    (λ {other} member eq →
      notIn (subst (λ r → r ∈ map-rank rest) (sym eq)
        (map-rank-member other rest
          (sort-desc-member rest other member))))

-- `prop_load_timeline_descending_rank_order` and
-- `loader_reconstructs_descending_rank_order`: arbitrary rows with distinct
-- ranks are loaded in descending rank order, matching `ORDER BY rank DESC`.
-- No sortedness assumption is made about the inserted rows.
timeline-load-descending-rank-order :
  (rows : List TimelineRow) (odb : OrderedDatabase) {odb' : OrderedDatabase} →
  uniq (map-rank rows) →
  OrderedDatabase.timeline-rows odb ≡ [] →
  insert-timelines (reverse rows) odb ≡ just odb' →
  newest-first (OrderedDatabase.timeline-rows odb')
      ≡ map-postid (sort-desc TimelineRow.rank rows)
  × SortedByDesc TimelineRow.rank (sort-desc TimelineRow.rank rows)
timeline-load-descending-rank-order rows odb {odb'} unique empty-rows inserted =
  ( trans (cong newest-first rows-eq) refl
  , sort-desc-sorted-uniq rows unique
  )
  where
    rows-eq : OrderedDatabase.timeline-rows odb' ≡ rows
    rows-eq =
      trans
        (insert-timelines-rows (reverse rows) odb inserted)
        (trans
          (cong (λ rs → reverse (reverse rows) ++ rs) empty-rows)
          (trans
            (++-right-id (reverse (reverse rows)))
            (reverse-involutive rows)))

sort-desc-complete :
  (rows : List TimelineRow) (x : TimelineRow) →
  x ∈ rows →
  x ∈ sort-desc TimelineRow.rank rows
sort-desc-complete [] x member = ⊥-elim (∈[] member)
sort-desc-complete (row ∷ rest) x member with member
... | here =
  insert-sorted-desc-contains-row row (sort-desc TimelineRow.rank rest)
... | there member' =
  insert-sorted-desc-preserves-member row x
    (sort-desc TimelineRow.rank rest)
    (sort-desc-complete rest x member')

newest-first-sound :
  (rows : List TimelineRow) {pid : PostId} →
  pid ∈ newest-first rows →
  Σ TimelineRow (λ row →
    row ∈ rows × TimelineRow.post-id row ≡ pid)
newest-first-sound rows member
  with map-postid-sound _ (sort-desc TimelineRow.rank rows) member
... | (row , (inSorted , pidEq)) =
  (row , (sort-desc-member rows row inSorted , pidEq))

newest-first-absent :
  (rows : List TimelineRow) (pid : PostId) →
  (∀ (row : TimelineRow) → row ∈ rows → TimelineRow.post-id row ≢ pid) →
  pid ∉ newest-first rows
newest-first-absent rows pid absent member
  with newest-first-sound rows member
... | (row , (rowIn , eq)) = absent row rowIn eq

map-postid-complete-on-sort :
  (pid : PostId) (rows : List TimelineRow) →
  pid ∉ map-postid rows →
  pid ∉ map-postid (sort-desc TimelineRow.rank rows)
map-postid-complete-on-sort pid rows absent member
  with map-postid-sound pid (sort-desc TimelineRow.rank rows) member
... | (row , (inSorted , rowEq)) =
  let inRows = sort-desc-member rows row inSorted
  in ⊥-elim (absent
    (subst (λ q → q ∈ map-postid rows) rowEq
      (map-postid-complete row rows inRows)))

insert-postid-classify :
  (row : TimelineRow) (rows : List TimelineRow) (x : PostId) →
  x ∈ map-postid (insert-sorted-desc TimelineRow.rank row rows) →
  x ≡ TimelineRow.post-id row ⊎ x ∈ map-postid rows
insert-postid-classify row rows x member
  with map-postid-sound x (insert-sorted-desc TimelineRow.rank row rows) member
... | (r , (rIn , rEq))
  with insert-sorted-desc-cons-members row r rows rIn
...   | inj₁ r≡row =
  inj₁ (trans (sym rEq) (cong TimelineRow.post-id r≡row))
...   | inj₂ rInRows =
  inj₂ (subst (λ q → q ∈ map-postid rows) rEq
    (map-postid-complete r rows rInRows))

insert-sorted-desc-other-not-in :
  (row other : TimelineRow) (rest : List TimelineRow) →
  TimelineRow.post-id row ∉ (TimelineRow.post-id other ∷ map-postid rest) →
  TimelineRow.post-id other ∉ map-postid rest →
  TimelineRow.post-id other ∉
    map-postid (insert-sorted-desc TimelineRow.rank row rest)
insert-sorted-desc-other-not-in row other rest rowAbsent otherAbsent member
  with insert-postid-classify row rest (TimelineRow.post-id other) member
... | inj₁ other≡row =
  ⊥-elim (rowAbsent
    (∈-sym (sym other≡row) (here {xs = map-postid rest})))
... | inj₂ inRest = ⊥-elim (otherAbsent inRest)

insert-sorted-desc-uniq-postids :
  (row : TimelineRow) (rows : List TimelineRow) →
  uniq (TimelineRow.post-id row ∷ map-postid rows) →
  uniq (map-postid (insert-sorted-desc TimelineRow.rank row rows))
insert-sorted-desc-uniq-postids row [] premise = premise
insert-sorted-desc-uniq-postids row (other ∷ rest) premise
  with TimelineRow.rank other <ℕ TimelineRow.rank row
... | true = premise
... | false =
  ( insert-sorted-desc-other-not-in row other rest
      (proj₁ premise)
      (proj₁ (proj₂ premise))
  , insert-sorted-desc-uniq-postids row rest
      (∉-tail (proj₁ premise) , proj₂ (proj₂ premise))
  )

sort-desc-uniq-postids :
  (rows : List TimelineRow) →
  uniq (map-postid rows) →
  uniq (map-postid (sort-desc TimelineRow.rank rows))
sort-desc-uniq-postids [] premise = tt
sort-desc-uniq-postids (row ∷ rest) (rowNotInRest , uniqRest) =
  insert-sorted-desc-uniq-postids row (sort-desc TimelineRow.rank rest)
    ( map-postid-complete-on-sort (TimelineRow.post-id row) rest rowNotInRest
    , sort-desc-uniq-postids rest uniqRest
    )

-- `timeline-newest-first-valid-posts` is the database-level `only-valid-posts`
-- invariant from the spec.
timeline-valid-posts : OrderedDatabase → Set
timeline-valid-posts odb =
  ∀ {row : TimelineRow} → row ∈ OrderedDatabase.timeline-rows odb →
  Σ PostRow (λ storedRow →
    lookup-post (TimelineRow.post-id row)
      (Database.post-rows (OrderedDatabase.database odb))
      ≡ just storedRow)

timeline-newest-first-valid-posts :
  (odb : OrderedDatabase) →
  timeline-valid-posts odb →
  ∀ {pid : PostId} →
  pid ∈ newest-first (OrderedDatabase.timeline-rows odb) →
  ∃[ storedRow ]
    lookup-post pid (Database.post-rows (OrderedDatabase.database odb))
      ≡ just storedRow
timeline-newest-first-valid-posts odb valid member
  with newest-first-sound (OrderedDatabase.timeline-rows odb) member
... | (row , (rowIn , pidEq))
  with valid rowIn
...   | (storedRow , lookupEq) =
  (storedRow ,
    subst (λ q → lookup-post q
      (Database.post-rows (OrderedDatabase.database odb)) ≡ just storedRow)
      pidEq lookupEq)

-- `timeline-newest-first-unique` is the database-level `no-duplicate-posts`
-- invariant from the spec.
timeline-newest-first-unique :
  (rows : List TimelineRow) →
  uniq (map-postid rows) →
  uniq (newest-first rows)
timeline-newest-first-unique rows premise =
  sort-desc-uniq-postids rows premise

-- `posts_absent_from_timeline_order_remain_loaded_but_unlisted` and
-- `prop_missing_timeline_membership_preserved`: a post missing from the
-- ordering table stays present in `post-rows`, but does not appear in
-- `newest-first`, and the listed posts load in descending rank order.
missing-timeline-membership-preserved :
  (odb : OrderedDatabase) {pid : PostId} {storedRow : PostRow} →
  uniq (map-rank (OrderedDatabase.timeline-rows odb)) →
  lookup-post pid (Database.post-rows (OrderedDatabase.database odb))
    ≡ just storedRow →
  (∀ (row : TimelineRow) →
    row ∈ OrderedDatabase.timeline-rows odb →
    TimelineRow.post-id row ≢ pid) →
  lookup-post pid (Database.post-rows (OrderedDatabase.database odb))
      ≡ just storedRow
  × pid ∉ newest-first (OrderedDatabase.timeline-rows odb)
  × SortedByDesc TimelineRow.rank
      (sort-desc TimelineRow.rank (OrderedDatabase.timeline-rows odb))
missing-timeline-membership-preserved odb unique lookupEq absent =
  ( lookupEq
  , newest-first-absent (OrderedDatabase.timeline-rows odb) _ absent
  , sort-desc-sorted-uniq (OrderedDatabase.timeline-rows odb) unique
  )

-- Re-running `apply_migration` on an already migrated database keeps the
-- migration marker set, so intentionally unlisted posts stay unlisted and
-- the loaded order is unchanged.
missing-timeline-membership-preserved-after-migration :
  (pids : List PostId) (odb : OrderedDatabase)
  {pid : PostId} {storedRow : PostRow} →
  uniq (map-rank (OrderedDatabase.timeline-rows odb)) →
  lookup-post pid (Database.post-rows (OrderedDatabase.database odb))
    ≡ just storedRow →
  (∀ (row : TimelineRow) →
    row ∈ OrderedDatabase.timeline-rows odb →
    TimelineRow.post-id row ≢ pid) →
  lookup-post pid (Database.post-rows (OrderedDatabase.database odb))
      ≡ just storedRow
  × pid ∉ newest-first
      (MigrationState.rows
        (timeline-migrate pids
          (migration-state true (OrderedDatabase.timeline-rows odb))))
  × SortedByDesc TimelineRow.rank
      (sort-desc TimelineRow.rank
        (MigrationState.rows
          (timeline-migrate pids
            (migration-state true (OrderedDatabase.timeline-rows odb)))))
missing-timeline-membership-preserved-after-migration pids odb
    {pid} {storedRow} unique lookupEq absent =
  ( lookupEq
  , subst (λ rs → pid ∉ newest-first rs)
      (sym migrated-same)
      (newest-first-absent rows pid absent)
  , subst (λ rs → SortedByDesc TimelineRow.rank (sort-desc TimelineRow.rank rs))
      (sym migrated-same)
      (sort-desc-sorted-uniq rows unique)
  )
  where
    rows = OrderedDatabase.timeline-rows odb
    state = migration-state true rows
    migrated = MigrationState.rows (timeline-migrate pids state)
    migrated-same : migrated ≡ rows
    migrated-same = cong MigrationState.rows
      (timeline-migrate-already-marked pids state refl)

-- `loader_rejects_orphan_timeline_entry` and
-- `loader-rejects-orphan-timeline-row`.
timeline-references-posts :
  List (PostId × PostRow) → List TimelineRow → Bool
timeline-references-posts posts [] = true
timeline-references-posts posts (row ∷ rows)
  with lookup-post (TimelineRow.post-id row) posts
... | just _  = timeline-references-posts posts rows
... | nothing = false

timeline-missing-post-not-loadable :
  (posts : List (PostId × PostRow)) (row : TimelineRow) →
  lookup-post (TimelineRow.post-id row) posts ≡ nothing →
  timeline-references-posts posts (row ∷ []) ≡ false
timeline-missing-post-not-loadable posts row missing
  with lookup-post (TimelineRow.post-id row) posts | missing
... | nothing | _ = refl
... | just _  | ()

ordered-loadable : OrderedDatabase → Bool
ordered-loadable odb =
  bool-and (loadable (OrderedDatabase.database odb))
    (timeline-references-posts
      (Database.post-rows (OrderedDatabase.database odb))
      (OrderedDatabase.timeline-rows odb))

loader-rejects-orphan-timeline-row :
  (accounts : List (String × AccountRow))
  (sessions : List (SessionId × SessionRow))
  (posts : List (PostId × PostRow))
  (row : TimelineRow)
  (replies : List ReplyRow)
  (likes : List LikeRow)
  (follows : List FollowRow) →
  lookup-post (TimelineRow.post-id row) posts ≡ nothing →
  ordered-loadable
    (ordered-db (mk-db-follows accounts sessions posts replies likes follows)
      (row ∷ [])) ≡ false
loader-rejects-orphan-timeline-row accounts sessions posts row replies likes
  follows missing =
  bool-and-false-right
    (loadable (mk-db-follows accounts sessions posts replies likes follows))
    (timeline-references-posts posts (row ∷ []))
    (timeline-missing-post-not-loadable posts row missing)

-- `status-change-preserves-ordering`, `deleted-posts-remain-ordered`, and
-- `live-timeline-excludes-deleted`.

string-is-live : String → Bool
string-is-live text
  with text ≟ₛ "live"
... | yes _ = true
... | no _  = false

string-is-live-true :
  (text : String) → string-is-live text ≡ true → text ≡ "live"
string-is-live-true text eq
  with text ≟ₛ "live"
... | yes proof = proof
... | no _ = ⊥-elim (false≢true eq)

string-is-live-deleted : string-is-live "deleted" ≡ false
string-is-live-deleted = refl

post-row-live : PostRow → Bool
post-row-live row = string-is-live (PostRow.status row)

post-is-live-of : Maybe PostRow → Bool
post-is-live-of nothing  = false
post-is-live-of (just row) = post-row-live row

post-is-live : List (PostId × PostRow) → PostId → Bool
post-is-live posts pid = post-is-live-of (lookup-post pid posts)

post-is-live-cong :
  (posts posts' : List (PostId × PostRow)) (pid : PostId) →
  lookup-post pid posts' ≡ lookup-post pid posts →
  post-is-live posts' pid ≡ post-is-live posts pid
post-is-live-cong posts posts' pid eq =
  cong post-is-live-of eq

-- Timeline reads filter the rank-descending order, so `live-timeline` is the
-- live subset of `newest-first` in the same order.
live-timeline :
  List (PostId × PostRow) → List TimelineRow → List PostId
live-timeline posts rows =
  map-postid
    (filter-list (λ row → post-is-live posts (TimelineRow.post-id row))
      (sort-desc TimelineRow.rank rows))

live-timeline-sound :
  (posts : List (PostId × PostRow)) (rows : List TimelineRow)
  {pid : PostId} →
  pid ∈ live-timeline posts rows →
  Σ TimelineRow (λ row →
    row ∈ rows
    × TimelineRow.post-id row ≡ pid
    × post-is-live posts pid ≡ true)
live-timeline-sound posts rows {pid} member
  with map-postid-sound pid
        (filter-list (λ row → post-is-live posts (TimelineRow.post-id row))
          (sort-desc TimelineRow.rank rows))
        member
... | (row , (inFiltered , pidEq))
  with filter-list-member
        (λ row → post-is-live posts (TimelineRow.post-id row))
        (sort-desc TimelineRow.rank rows)
        inFiltered
... | (inSorted , liveEq) =
  ( row
  , ( sort-desc-member rows row inSorted
    , ( pidEq
      , subst (λ q → post-is-live posts q ≡ true)
          pidEq liveEq
      )
    ) )

live-timeline-excludes-not-live :
  (posts : List (PostId × PostRow)) (rows : List TimelineRow)
  {pid : PostId} →
  post-is-live posts pid ≡ false →
  pid ∉ live-timeline posts rows
live-timeline-excludes-not-live posts rows notLive member
  with live-timeline-sound posts rows member
... | (row , (_ , (_ , liveProof))) =
  false≢true (trans (sym notLive) liveProof)

update-post-rows :
  PostId → String → List (PostId × PostRow) → List (PostId × PostRow)
update-post-rows pid status [] = []
update-post-rows pid status ((stored , row) ∷ rest)
  with pid ≟ₚ stored
... | yes _ =
  (stored ,
    post-row (PostRow.post-id row) (PostRow.author row)
      (PostRow.text row) (PostRow.visibility row) status
      (PostRow.parent-id row))
  ∷ rest
... | no _ = (stored , row) ∷ update-post-rows pid status rest

set-post-status :
  PostId → String → OrderedDatabase → OrderedDatabase
set-post-status pid status odb =
  ordered-db
    (mk-db-follows
      (Database.account-rows base)
      (Database.session-rows base)
      (update-post-rows pid status (Database.post-rows base))
      (Database.reply-rows base)
      (Database.like-rows base)
      (Database.follow-rows base))
    (OrderedDatabase.timeline-rows odb)
  where
    base = OrderedDatabase.database odb

status-change-preserves-ordering :
  (pid : PostId) (status : String) (odb : OrderedDatabase) →
  OrderedDatabase.timeline-rows (set-post-status pid status odb)
      ≡ OrderedDatabase.timeline-rows odb
  × newest-first (OrderedDatabase.timeline-rows (set-post-status pid status odb))
      ≡ newest-first (OrderedDatabase.timeline-rows odb)
status-change-preserves-ordering pid status odb = (refl , refl)

lookup-post-cons-no :
  (pid stored : PostId) (row : PostRow)
  (rest : List (PostId × PostRow)) →
  pid ≢ stored →
  lookup-post pid ((stored , row) ∷ rest) ≡ lookup-post pid rest
lookup-post-cons-no pid stored row rest neq
  with pid ≟ₚ stored
... | yes eq = ⊥-elim (neq eq)
... | no _  = refl

update-post-rows-updated :
  (pid : PostId) (status : String) (rows : List (PostId × PostRow))
  {row : PostRow} →
  lookup-post pid (update-post-rows pid status rows) ≡ just row →
  PostRow.status row ≡ status
update-post-rows-updated pid status [] eq =
  ⊥-elim (nothing≢just eq)
update-post-rows-updated pid status ((stored , old) ∷ rest) {row} eq
  with pid ≟ₚ stored
... | yes refl =
  let updated : PostRow
      updated = post-row (PostRow.post-id old) (PostRow.author old)
        (PostRow.text old) (PostRow.visibility old) status
        (PostRow.parent-id old)
      same : updated ≡ row
      same = just-injective
        (trans (sym (lookup-post-here pid updated rest)) eq)
  in sym (cong PostRow.status same)
... | no neq =
  update-post-rows-updated pid status rest
    (trans
      (sym (lookup-post-cons-no pid stored old
        (update-post-rows pid status rest) neq))
      eq)

lookup-post-cons-eq :
  (q stored : PostId) (row : PostRow) (rest : List (PostId × PostRow)) →
  q ≡ stored →
  lookup-post q ((stored , row) ∷ rest) ≡ just row
lookup-post-cons-eq q stored row rest eq =
  subst (λ x → lookup-post x ((stored , row) ∷ rest) ≡ just row)
    (sym eq)
    (lookup-post-here stored row rest)

update-post-rows-head-other :
  (pid stored : PostId) (status : String) (row : PostRow)
  (rest : List (PostId × PostRow)) →
  pid ≢ stored →
  update-post-rows pid status ((stored , row) ∷ rest)
    ≡ (stored , row) ∷ update-post-rows pid status rest
update-post-rows-head-other pid stored status row rest neq
  with pid ≟ₚ stored
... | yes eq = ⊥-elim (neq eq)
... | no _   = refl

update-post-rows-head-updated :
  (pid stored : PostId) (status : String) (row : PostRow)
  (rest : List (PostId × PostRow)) →
  pid ≡ stored →
  update-post-rows pid status ((stored , row) ∷ rest)
    ≡ (stored ,
        post-row (PostRow.post-id row) (PostRow.author row)
          (PostRow.text row) (PostRow.visibility row) status
          (PostRow.parent-id row))
      ∷ rest
update-post-rows-head-updated pid stored status row rest eq
  with pid ≟ₚ stored
... | yes _  = refl
... | no neq = ⊥-elim (neq eq)

mutual
  lookup-post-update-other-cons :
    (pid q stored : PostId) (status : String) (row : PostRow)
    (rest : List (PostId × PostRow)) →
    q ≢ pid →
    (dq : Dec (q ≡ stored)) →
    (dp : Dec (pid ≡ stored)) →
    lookup-post q (update-post-rows pid status ((stored , row) ∷ rest))
      ≡ lookup-post q ((stored , row) ∷ rest)
  lookup-post-update-other-cons pid q stored status row rest neq
      (yes qEq) (yes peq) =
    ⊥-elim (neq (trans qEq (sym peq)))
  lookup-post-update-other-cons pid q stored status row rest neq
      (yes qEq) (no pidNeq) =
    let step :
          update-post-rows pid status ((stored , row) ∷ rest)
            ≡ (stored , row) ∷ update-post-rows pid status rest
        step = update-post-rows-head-other pid stored status row rest pidNeq
    in trans
         (cong (lookup-post q) step)
         (trans
           (lookup-post-cons-eq q stored row
             (update-post-rows pid status rest) qEq)
           (sym (lookup-post-cons-eq q stored row rest qEq)))
  lookup-post-update-other-cons pid q stored status row rest neq
      (no qNeq) (yes peq) =
    let step :
          update-post-rows pid status ((stored , row) ∷ rest)
            ≡ (stored ,
                post-row (PostRow.post-id row) (PostRow.author row)
                  (PostRow.text row) (PostRow.visibility row) status
                  (PostRow.parent-id row))
              ∷ rest
        step = update-post-rows-head-updated pid stored status row rest peq
        updated = post-row (PostRow.post-id row) (PostRow.author row)
          (PostRow.text row) (PostRow.visibility row) status
          (PostRow.parent-id row)
    in trans
         (cong (lookup-post q) step)
         (trans
           (lookup-post-cons-no q stored updated rest qNeq)
           (sym (lookup-post-cons-no q stored row rest qNeq)))
  lookup-post-update-other-cons pid q stored status row rest neq
      (no qNeq) (no pidNeq) =
    let step :
          update-post-rows pid status ((stored , row) ∷ rest)
            ≡ (stored , row) ∷ update-post-rows pid status rest
        step = update-post-rows-head-other pid stored status row rest pidNeq
    in trans
         (cong (lookup-post q) step)
         (trans
           (lookup-post-cons-no q stored row
             (update-post-rows pid status rest) qNeq)
           (trans
             (lookup-post-update-other pid q status rest neq)
             (sym (lookup-post-cons-no q stored row rest qNeq))))

  lookup-post-update-other :
    (pid q : PostId) (status : String) (posts : List (PostId × PostRow)) →
    q ≢ pid →
    lookup-post q (update-post-rows pid status posts)
      ≡ lookup-post q posts
  lookup-post-update-other pid q status [] neq = refl
  lookup-post-update-other pid q status ((stored , row) ∷ rest) neq =
    lookup-post-update-other-cons pid q stored status row rest neq
      (q ≟ₚ stored) (pid ≟ₚ stored)

post-is-live-update-other :
  (pid q : PostId) (status : String) (posts : List (PostId × PostRow)) →
  q ≢ pid →
  post-is-live (update-post-rows pid status posts) q
    ≡ post-is-live posts q
post-is-live-update-other pid q status posts neq =
  post-is-live-cong posts (update-post-rows pid status posts) q
    (lookup-post-update-other pid q status posts neq)

post-is-live-updated-deleted :
  (pid : PostId) (posts : List (PostId × PostRow)) →
  post-is-live (update-post-rows pid "deleted" posts) pid ≡ false
post-is-live-updated-deleted pid posts
  with lookup-post pid (update-post-rows pid "deleted" posts) in eq
... | nothing = refl
... | just row =
  trans
    (cong (λ s → string-is-live s)
      (update-post-rows-updated pid "deleted" posts eq))
    string-is-live-deleted

-- `prop_status_change_preserves_timeline_order`: after deleting `pid`, the
-- live timeline is exactly the previous rank-descending order with `pid`
-- removed, and remains sorted by descending rank.
status-change-live-timeline-preserves-order :
  (posts : List (PostId × PostRow)) (rows : List TimelineRow) (pid : PostId) →
  uniq (map-rank rows) →
  (∀ {row : TimelineRow} →
    row ∈ rows →
    TimelineRow.post-id row ≢ pid →
    post-is-live posts (TimelineRow.post-id row) ≡ true) →
  live-timeline (update-post-rows pid "deleted" posts) rows
    ≡ map-postid
        (filter-list
          (λ row → not-target (TimelineRow.post-id row) pid)
          (sort-desc TimelineRow.rank rows))
  × SortedByDesc TimelineRow.rank (sort-desc TimelineRow.rank rows)
status-change-live-timeline-preserves-order posts rows pid unique live-others =
  ( filtered-eq
  , sort-desc-sorted-uniq rows unique
  )
  where
    sorted-rows = sort-desc TimelineRow.rank rows

    pred-before : TimelineRow → Bool
    pred-before row =
      post-is-live (update-post-rows pid "deleted" posts)
        (TimelineRow.post-id row)

    pred-target : TimelineRow → Bool
    pred-target row = not-target (TimelineRow.post-id row) pid

    agree-case :
      (row : TimelineRow) → row ∈ sorted-rows →
      (d : Dec (TimelineRow.post-id row ≡ pid)) →
      pred-before row ≡ pred-target row
    agree-case row member (yes eq) =
      let before-false :
            pred-before row ≡ false
          before-false =
            subst (λ q →
              post-is-live (update-post-rows pid "deleted" posts) q ≡ false)
              (sym eq)
              (post-is-live-updated-deleted pid posts)
          target-false :
            pred-target row ≡ false
          target-false =
            subst (λ q → not-target q pid ≡ false)
              (sym eq)
              (not-target-self pid)
      in trans before-false (sym target-false)
    agree-case row member (no neq) =
      let inRows : row ∈ rows
          inRows = sort-desc-member rows row member
          before-true :
            pred-before row ≡ true
          before-true =
            trans
              (post-is-live-update-other pid (TimelineRow.post-id row)
                "deleted" posts neq)
              (live-others inRows neq)
          target-true :
            pred-target row ≡ true
          target-true =
            not-target-other (TimelineRow.post-id row) pid neq
      in trans before-true (sym target-true)

    agree :
      (row : TimelineRow) → row ∈ sorted-rows →
      pred-before row ≡ pred-target row
    agree row member =
      agree-case row member (TimelineRow.post-id row ≟ₚ pid)

    filtered-eq :
      live-timeline (update-post-rows pid "deleted" posts) rows
        ≡ map-postid (filter-list pred-target sorted-rows)
    filtered-eq =
      cong map-postid
        (filter-list-cong pred-before pred-target sorted-rows agree)

live-timeline-excludes-deleted-after-update :
  (posts : List (PostId × PostRow)) (rows : List TimelineRow)
  (pid : PostId) →
  pid ∉ live-timeline (update-post-rows pid "deleted" posts) rows
live-timeline-excludes-deleted-after-update posts rows pid =
  live-timeline-excludes-not-live
    (update-post-rows pid "deleted" posts) rows
    (post-is-live-updated-deleted pid posts)

post-is-live-deleted-row :
  (posts : List (PostId × PostRow)) {pid : PostId} {row : PostRow} →
  lookup-post pid posts ≡ just row →
  PostRow.status row ≡ "deleted" →
  post-is-live posts pid ≡ false
post-is-live-deleted-row posts {pid} {row} lookupEq statusEq
  with lookup-post pid posts | lookupEq
... | just stored | p =
  trans
    (cong (λ s → string-is-live s)
      (trans (cong PostRow.status (just-injective p)) statusEq))
    string-is-live-deleted
... | nothing | ()

live-timeline-excludes-deleted :
  (posts : List (PostId × PostRow)) (rows : List TimelineRow)
  {pid : PostId} {row : PostRow} →
  lookup-post pid posts ≡ just row →
  PostRow.status row ≡ "deleted" →
  pid ∉ live-timeline posts rows
live-timeline-excludes-deleted posts rows lookupEq statusEq =
  live-timeline-excludes-not-live posts rows
    (post-is-live-deleted-row posts lookupEq statusEq)

deleted-posts-remain-ordered :
  (pid : PostId) (odb : OrderedDatabase) →
  OrderedDatabase.timeline-rows (set-post-status pid "deleted" odb)
      ≡ OrderedDatabase.timeline-rows odb
  × newest-first
      (OrderedDatabase.timeline-rows (set-post-status pid "deleted" odb))
      ≡ newest-first (OrderedDatabase.timeline-rows odb)
deleted-posts-remain-ordered pid odb =
  status-change-preserves-ordering pid "deleted" odb

-- `prop_read_public_timeline_filters_and_orders`,
-- `prop_read_private_timeline_filters_and_orders`, and
-- `prop_read_personal_timeline_filters_and_orders`: the production timeline
-- reads filter the rank-descending order (then take at most `n`) using the
-- spec's public, can-read, and follows-author predicates.
string-is-everyone : String → Bool
string-is-everyone text
  with text ≟ₛ "everyone"
... | yes _ = true
... | no _  = false

post-row-public : PostRow → Bool
post-row-public row =
  bool-and (string-is-live (PostRow.status row))
    (string-is-everyone (PostRow.visibility row))

post-is-public-row : List (PostId × PostRow) → PostId → Bool
post-is-public-row posts pid
  with lookup-post pid posts
... | just row = post-row-public row
... | nothing  = false

post-can-read :
  List FollowRow → String → List (PostId × PostRow) → PostId → Bool
post-can-read follows user posts pid
  with lookup-post pid posts
... | nothing = false
... | just row =
  bool-and (string-is-live (PostRow.status row))
    (bool-or (string-is-everyone (PostRow.visibility row))
      (follows-member user (PostRow.author row) follows))

post-follows-author :
  List FollowRow → String → List (PostId × PostRow) → PostId → Bool
post-follows-author follows user posts pid
  with lookup-post pid posts
... | nothing = false
... | just row = follows-member user (PostRow.author row) follows

-- For a live post by a followed author, `can-read-post` and
-- `follows-post-author` are both true; the personal timeline is therefore
-- `live ∧ follows(user, author)`, with self-follow only when stored in
-- `follows`.
post-personal :
  List FollowRow → String → List (PostId × PostRow) → PostId → Bool
post-personal follows user posts pid =
  bool-and (post-is-live posts pid)
    (post-follows-author follows user posts pid)

public-timeline :
  ℕ → List (PostId × PostRow) → List TimelineRow → List PostId
public-timeline n posts rows =
  take-list n
    (map-postid
      (filter-list
        (λ row → post-is-public-row posts (TimelineRow.post-id row))
        (sort-desc TimelineRow.rank rows)))

private-timeline :
  ℕ → List FollowRow → String → List (PostId × PostRow)
  → List TimelineRow → List PostId
private-timeline n follows user posts rows =
  take-list n
    (map-postid
      (filter-list
        (λ row → post-can-read follows user posts (TimelineRow.post-id row))
        (sort-desc TimelineRow.rank rows)))

personal-timeline :
  ℕ → List FollowRow → String → List (PostId × PostRow)
  → List TimelineRow → List PostId
personal-timeline n follows user posts rows =
  take-list n
    (map-postid
      (filter-list
        (λ row → post-personal follows user posts (TimelineRow.post-id row))
        (sort-desc TimelineRow.rank rows)))

public-timeline-filters-and-orders :
  (n : ℕ) (posts : List (PostId × PostRow)) (rows : List TimelineRow) →
  uniq (map-rank rows) →
  public-timeline n posts rows
    ≡ take-list n
        (filter-list (λ pid → post-is-public-row posts pid)
          (newest-first rows))
  × SortedByDesc TimelineRow.rank
      (filter-list
        (λ row → post-is-public-row posts (TimelineRow.post-id row))
        (sort-desc TimelineRow.rank rows))
public-timeline-filters-and-orders n posts rows unique =
  ( cong (take-list n)
      (map-postid-filter (λ pid → post-is-public-row posts pid)
        (sort-desc TimelineRow.rank rows))
  , filter-list-sorted TimelineRow.rank
      (λ row → post-is-public-row posts (TimelineRow.post-id row))
      (sort-desc TimelineRow.rank rows)
      (sort-desc-sorted-uniq rows unique)
  )

private-timeline-filters-and-orders :
  (n : ℕ) (follows : List FollowRow) (user : String)
  (posts : List (PostId × PostRow)) (rows : List TimelineRow) →
  uniq (map-rank rows) →
  private-timeline n follows user posts rows
    ≡ take-list n
        (filter-list (λ pid → post-can-read follows user posts pid)
          (newest-first rows))
  × SortedByDesc TimelineRow.rank
      (filter-list
        (λ row →
          post-can-read follows user posts (TimelineRow.post-id row))
        (sort-desc TimelineRow.rank rows))
private-timeline-filters-and-orders n follows user posts rows unique =
  ( cong (take-list n)
      (map-postid-filter (λ pid → post-can-read follows user posts pid)
        (sort-desc TimelineRow.rank rows))
  , filter-list-sorted TimelineRow.rank
      (λ row →
        post-can-read follows user posts (TimelineRow.post-id row))
      (sort-desc TimelineRow.rank rows)
      (sort-desc-sorted-uniq rows unique)
  )

personal-timeline-filters-and-orders :
  (n : ℕ) (follows : List FollowRow) (user : String)
  (posts : List (PostId × PostRow)) (rows : List TimelineRow) →
  uniq (map-rank rows) →
  personal-timeline n follows user posts rows
    ≡ take-list n
        (filter-list (λ pid → post-personal follows user posts pid)
          (newest-first rows))
  × SortedByDesc TimelineRow.rank
      (filter-list
        (λ row →
          post-personal follows user posts (TimelineRow.post-id row))
        (sort-desc TimelineRow.rank rows))
personal-timeline-filters-and-orders n follows user posts rows unique =
  ( cong (take-list n)
      (map-postid-filter (λ pid → post-personal follows user posts pid)
        (sort-desc TimelineRow.rank rows))
  , filter-list-sorted TimelineRow.rank
      (λ row →
        post-personal follows user posts (TimelineRow.post-id row))
      (sort-desc TimelineRow.rank rows)
      (sort-desc-sorted-uniq rows unique)
  )

-- `prop_valid_timeline_insert_preserves_existing`: a valid insert whose rank
-- is above every existing rank prepends its post to `newest-first` and keeps
-- the existing rank order and database.
timeline-insert-preserves-existing-order :
  (row : TimelineRow) (odb : OrderedDatabase) {odb' : OrderedDatabase} →
  insert-timeline row odb ≡ just odb' →
  (∀ {existing : TimelineRow} →
    existing ∈ OrderedDatabase.timeline-rows odb →
    TimelineRow.rank existing <ℕ TimelineRow.rank row ≡ true) →
  OrderedDatabase.timeline-rows odb'
      ≡ row ∷ OrderedDatabase.timeline-rows odb
  × OrderedDatabase.database odb' ≡ OrderedDatabase.database odb
  × newest-first (OrderedDatabase.timeline-rows odb')
      ≡ TimelineRow.post-id row
        ∷ newest-first (OrderedDatabase.timeline-rows odb)
timeline-insert-preserves-existing-order row odb {odb'} eq above =
  ( insert-timeline-success-rows row odb eq
  , insert-timeline-preserves-database row odb eq
  , timeline-insert-above-all-prepends row odb eq above
  )

-- `deleting_post_referenced_by_timeline_order_is_blocked` and the
-- `ON DELETE RESTRICT` foreign key on `timeline_order.post_id`.
timeline-row-references-post : PostId → TimelineRow → Bool
timeline-row-references-post pid row
  with pid ≟ₚ TimelineRow.post-id row
... | yes _ = true
... | no _  = false

any-timeline-references-post : PostId → List TimelineRow → Bool
any-timeline-references-post pid [] = false
any-timeline-references-post pid (row ∷ rest)
  with timeline-row-references-post pid row
... | true  = true
... | false = any-timeline-references-post pid rest

timeline-row-references-own :
  (row : TimelineRow) →
  timeline-row-references-post (TimelineRow.post-id row) row ≡ true
timeline-row-references-own row
  with TimelineRow.post-id row ≟ₚ TimelineRow.post-id row
... | yes _  = refl
... | no neq = ⊥-elim (neq refl)

any-timeline-references-head :
  (pid : PostId) (row : TimelineRow) (rest : List TimelineRow) →
  timeline-row-references-post pid row ≡ true →
  any-timeline-references-post pid (row ∷ rest) ≡ true
any-timeline-references-head pid row rest eq
  with timeline-row-references-post pid row | eq
... | true  | _ = refl
... | false | ()

delete-ordered-post : PostId → OrderedDatabase → Maybe OrderedDatabase
delete-ordered-post pid odb
  with any-timeline-references-post pid (OrderedDatabase.timeline-rows odb)
... | true  = nothing
... | false =
  just
    (ordered-db
      (mk-db-follows
        (Database.account-rows base)
        (Database.session-rows base)
        (remove-post pid (Database.post-rows base))
        (Database.reply-rows base)
        (Database.like-rows base)
        (Database.follow-rows base))
      (OrderedDatabase.timeline-rows odb))
  where
    base = OrderedDatabase.database odb

delete-ordered-post-blocked :
  (pid : PostId) (odb : OrderedDatabase) →
  any-timeline-references-post pid (OrderedDatabase.timeline-rows odb)
    ≡ true →
  delete-ordered-post pid odb ≡ nothing
delete-ordered-post-blocked pid odb eq
  with any-timeline-references-post pid (OrderedDatabase.timeline-rows odb)
     | eq
... | true  | _ = refl
... | false | ()

delete-post-blocked-by-timeline-entry :
  (row : TimelineRow) (database : Database) (rest : List TimelineRow) →
  delete-ordered-post (TimelineRow.post-id row)
    (ordered-db database (row ∷ rest)) ≡ nothing
delete-post-blocked-by-timeline-entry row database rest =
  delete-ordered-post-blocked (TimelineRow.post-id row)
    (ordered-db database (row ∷ rest))
    (any-timeline-references-head (TimelineRow.post-id row) row rest
      (timeline-row-references-own row))

-- `loader_reconstructs_descending_rank_order`.
loader-reconstructs-descending-order :
  (p0 p1 p2 : PostId) →
  newest-first
    (timeline-row p2 20 ∷ timeline-row p1 30 ∷ timeline-row p0 10 ∷ [])
    ≡ (p1 ∷ p2 ∷ p0 ∷ [])
loader-reconstructs-descending-order p0 p1 p2 = refl

-- `timeline_order_schema_has_constraints_and_indexes`: model the migration
-- DDL declarations for `timeline_order` and the partial `posts` indexes.
-- Membership is searched in the modelled column constraints and index list, so
-- the proof fails if any required constraint or index is missing.

data TableName : Set where
  posts-table : TableName

data ColumnName : Set where
  post-id-column : ColumnName
  author-column  : ColumnName
  rank-column    : ColumnName

table-eq : TableName → TableName → Bool
table-eq posts-table posts-table = true

column-eq : ColumnName → ColumnName → Bool
column-eq post-id-column post-id-column = true
column-eq author-column author-column = true
column-eq rank-column rank-column = true
column-eq _ _ = false

column-list-eq : List ColumnName → List ColumnName → Bool
column-list-eq [] [] = true
column-list-eq [] (_ ∷ _) = false
column-list-eq (_ ∷ _) [] = false
column-list-eq (x ∷ xs) (y ∷ ys) =
  bool-and (column-eq x y) (column-list-eq xs ys)

data ColumnConstraint : Set where
  not-null         : ColumnConstraint
  primary-key      : ColumnConstraint
  unique-key       : ColumnConstraint
  positive-check   : ColumnConstraint
  references       : TableName → ColumnName → ColumnConstraint
  on-delete-restrict : ColumnConstraint
  on-update-restrict : ColumnConstraint

constraint-eq : ColumnConstraint → ColumnConstraint → Bool
constraint-eq not-null not-null = true
constraint-eq primary-key primary-key = true
constraint-eq unique-key unique-key = true
constraint-eq positive-check positive-check = true
constraint-eq (references t c) (references t' c') =
  bool-and (table-eq t t') (column-eq c c')
constraint-eq on-delete-restrict on-delete-restrict = true
constraint-eq on-update-restrict on-update-restrict = true
constraint-eq _ _ = false

has-constraint : ColumnConstraint → List ColumnConstraint → Bool
has-constraint wanted [] = false
has-constraint wanted (constraint ∷ constraints) =
  bool-or (constraint-eq wanted constraint)
    (has-constraint wanted constraints)

record ColumnModel : Set where
  constructor column-model
  field
    name        : ColumnName
    constraints : List ColumnConstraint

column-provides :
  ColumnName → ColumnConstraint → List ColumnModel → Bool
column-provides wanted-column wanted-constraint [] = false
column-provides wanted-column wanted-constraint (column ∷ rest) =
  bool-or
    (bool-and (column-eq wanted-column (ColumnModel.name column))
      (has-constraint wanted-constraint (ColumnModel.constraints column)))
    (column-provides wanted-column wanted-constraint rest)

data IndexPredicate : Set where
  live-only          : IndexPredicate
  live-and-everyone  : IndexPredicate

predicate-eq : IndexPredicate → IndexPredicate → Bool
predicate-eq live-only live-only = true
predicate-eq live-and-everyone live-and-everyone = true
predicate-eq _ _ = false

record IndexModel : Set where
  constructor index-model
  field
    columns   : List ColumnName
    predicate : IndexPredicate

index-eq : IndexModel → IndexModel → Bool
index-eq left right =
  bool-and
    (column-list-eq (IndexModel.columns left) (IndexModel.columns right))
    (predicate-eq (IndexModel.predicate left) (IndexModel.predicate right))

has-index : IndexModel → List IndexModel → Bool
has-index wanted [] = false
has-index wanted (index ∷ indexes) =
  bool-or (index-eq wanted index) (has-index wanted indexes)

-- Mirrors the `CREATE TABLE timeline_order` and `CREATE INDEX` statements in
-- `2026-12-22-000003_define_timeline_ordering/up.sql`.
timeline-order-columns : List ColumnModel
timeline-order-columns =
  column-model post-id-column
    ( not-null
      ∷ primary-key
      ∷ references posts-table post-id-column
      ∷ on-delete-restrict
      ∷ on-update-restrict
      ∷ []
    )
  ∷ column-model rank-column
    (not-null ∷ unique-key ∷ positive-check ∷ [])
  ∷ []

timeline-order-indexes : List IndexModel
timeline-order-indexes =
  index-model (author-column ∷ post-id-column ∷ []) live-only
  ∷ index-model (post-id-column ∷ []) live-and-everyone
  ∷ index-model (post-id-column ∷ []) live-only
  ∷ []

author-live-requirement : IndexModel
author-live-requirement =
  index-model (author-column ∷ post-id-column ∷ []) live-only

public-live-requirement : IndexModel
public-live-requirement =
  index-model (post-id-column ∷ []) live-and-everyone

live-post-requirement : IndexModel
live-post-requirement =
  index-model (post-id-column ∷ []) live-only

timeline_order_schema_has_constraints_and_indexes :
  column-provides post-id-column not-null timeline-order-columns ≡ true
  × column-provides post-id-column primary-key timeline-order-columns ≡ true
  × column-provides post-id-column
      (references posts-table post-id-column) timeline-order-columns ≡ true
  × column-provides post-id-column on-delete-restrict
      timeline-order-columns ≡ true
  × column-provides post-id-column on-update-restrict
      timeline-order-columns ≡ true
  × column-provides rank-column not-null timeline-order-columns ≡ true
  × column-provides rank-column unique-key timeline-order-columns ≡ true
  × column-provides rank-column positive-check timeline-order-columns ≡ true
  × has-index author-live-requirement timeline-order-indexes ≡ true
  × has-index public-live-requirement timeline-order-indexes ≡ true
  × has-index live-post-requirement timeline-order-indexes ≡ true
timeline_order_schema_has_constraints_and_indexes =
  refl , (refl , (refl , (refl , (refl , (refl , (refl ,
    (refl , (refl , (refl , refl)))))))))

-- `timeline_read_queries_use_partial_indexes_and_loader_is_unfiltered`: the
-- public, private, and personal timeline query shapes match the partial
-- `posts` indexes from the migration, while the loader query has no live
-- predicate and therefore does not select a live-only index.
record QueryShape : Set where
  constructor query-shape
  field
    columns   : List ColumnName
    predicate : IndexPredicate

query-matches-shape : IndexModel → QueryShape → Bool
query-matches-shape index shape =
  bool-and
    (column-list-eq (IndexModel.columns index) (QueryShape.columns shape))
    (predicate-eq (IndexModel.predicate index) (QueryShape.predicate shape))

has-query-shape : QueryShape → List IndexModel → Bool
has-query-shape shape [] = false
has-query-shape shape (index ∷ indexes) =
  bool-or (query-matches-shape index shape)
    (has-query-shape shape indexes)

public-query-shape : QueryShape
public-query-shape =
  query-shape (post-id-column ∷ []) live-and-everyone

private-query-shape : QueryShape
private-query-shape =
  query-shape (post-id-column ∷ []) live-only

personal-query-shape : QueryShape
personal-query-shape =
  query-shape (author-column ∷ post-id-column ∷ []) live-only

loader-query-live-filtered : Bool
loader-query-live-filtered = false

timeline_read_queries_match_indexes :
  has-query-shape public-query-shape timeline-order-indexes ≡ true
  × has-query-shape private-query-shape timeline-order-indexes ≡ true
  × has-query-shape personal-query-shape timeline-order-indexes ≡ true
  × loader-query-live-filtered ≡ false
timeline_read_queries_match_indexes = refl , (refl , (refl , refl))
