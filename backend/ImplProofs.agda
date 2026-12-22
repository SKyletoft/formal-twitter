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
--                         DATABASE CONSTRAINT MODEL                          --
--------------------------------------------------------------------------------

-- A small association-list model of the `accounts` and `sessions` tables.
-- It models the SQLite PRIMARY KEY, CHECK, and FOREIGN KEY constraints so the
-- database-level QuickCheck properties have matching proofs.
record Database : Set where
  constructor db
  field
    account-rows : List (String × AccountRow)
    session-rows : List (SessionId × SessionRow)

empty-db : Database
empty-db = db [] []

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
  just (db ((username , row) ∷ Database.account-rows database)
           (Database.session-rows database))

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
  just (db (Database.account-rows database)
           ((sid , row) ∷ Database.session-rows database))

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
    ≡ just (db (Database.account-rows database)
               ((sid , session-row sid (just username))
                ∷ Database.session-rows database))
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
  just (db (remove-account username (Database.account-rows database))
           (Database.session-rows database))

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
