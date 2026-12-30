open import Agda.Builtin.Bool
open import Agda.Builtin.List
open import Agda.Builtin.Maybe
open import Agda.Builtin.Nat
open import Agda.Builtin.Sigma
open import Data.Empty                            using (⊥; ⊥-elim)
open import Data.List                             using (take; filter; filterᵇ; length)
open import Data.Nat                              using (_≤_; ≤-pred; _⊓_)
open import Data.Product                          using (∃-syntax; proj₁; proj₂)
open import Data.String                           using (String)
open import Data.Unit                             using (tt)
open import Data.Sum                              using (_⊎_; inj₁; inj₂)
open import Level                                 using (Level)
open import Relation.Binary.Definitions           using (DecidableEquality)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; cong; refl;
                                                         sym; trans; subst)
open import Relation.Nullary.Decidable.Core       using (Dec; yes; no; does)
open import Relation.Nullary.Negation.Core        using (¬_)
open import Relation.Unary                        using (Pred; Decidable)

open import Helpers
open import Lemmas                                using (nothing≢just;
                                                         ∈-decidable; uniq-cons;
                                                         ∉-prepend)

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

-- World.only-valid-posts (spec/Twitter.agda:86-89): every id listed in
-- `newest-first` resolves to a stored post. At the World level this is the
-- record field itself; on raw stored data the same statement together with
-- its contrapositive (an id with no stored post is absent from
-- `newest-first`, the storage-level counterpart of
-- fresh-pid-not-in-newest-first) follows from the hypothesis.
--
-- Property test: only_valid_posts_holds_for_generated_worlds.
newest-first-ids-are-stored :
  ∀ {w : World} {pid : PostId} →
  pid ∈ World.newest-first w →
  ∃[ post ] World.post-at w pid ≡ just post
newest-first-ids-are-stored {w} {pid} pid∈nf =
  World.only-valid-posts w pid∈nf

stored-newest-first-resolves :
  ∀ {sp : StoredPosts} →
  sp-only-valid-posts sp →
  (∀ {pid} →
     pid ∈ StoredPosts.sp-newest-first sp →
     ∃[ post ] StoredPosts.sp-post-at sp pid ≡ just post)
  ∧ (∀ {pid} →
       StoredPosts.sp-post-at sp pid ≡ nothing →
       pid ∉ StoredPosts.sp-newest-first sp)
stored-newest-first-resolves {sp} ov = ov , resolves
  where
    resolves :
      ∀ {pid} →
      StoredPosts.sp-post-at sp pid ≡ nothing →
      pid ∉ StoredPosts.sp-newest-first sp
    resolves {pid} absent pid∈ =
      ⊥-elim (nothing≢just (trans (sym absent) (proj₂ (ov {pid} pid∈))))

-- The migration's DDL stores no data (on an existing `posts` table,
-- `CREATE TABLE IF NOT EXISTS` is a no-op), so it cannot change `sp-post-at`
-- or `sp-newest-first`. Any stored-data transformation that leaves those two
-- components unchanged therefore preserves the three post invariants. This
-- is the Agda counterpart of the upgrade-path property test
-- `posts_migration_upgrade_preserves_spec_world`, which checks exactly these
-- hypotheses (post-at and newest-first unchanged by the migration) and
-- conclusions (only-valid-posts, no-duplicate-posts, only-valid-replies).
--
-- The same lemma covers the Rocket bootstrap's reentrancy for the *whole*
-- stored world (`bootstrap_restart_preserves_stored_world` in
-- `tests/properties.rs`): a reentrant startup runs no pending migrations, so
-- it too leaves `sp-post-at` and `sp-newest-first` unchanged and therefore
-- preserves the three invariants. The bootstrap adds no new spec invariant;
-- `published-post-survives-restart` below is its consequence for the single
-- post a `publish` wrote before the server started serving.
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

-- World.only-valid-replies (spec/Twitter.agda:90-97): a child id derived as
-- a reply of a stored parent (`child-pid ∈ Post.replies parent-post`, the
-- stored lists being `posts.parent_id` filtered by parent) resolves to a
-- stored child post whose stored `Post.parent` is exactly `just parent-pid`,
-- and `child-pid ≢ parent-pid`. The schema enforces this: the foreign key
-- on `posts.parent_id` makes the parent resolve, the row CHECK
-- `parent_id <> id` keeps a post from being its own reply, and the unique
-- primary key `posts.id` makes the derived reply lists injective.
--
-- Property test: only_valid_replies_holds_for_generated_worlds.
derived-reply-parents-are-valid :
  ∀ {w : World} {parent-pid child-pid : PostId} {parent-post : Post} →
  child-pid ∈ Post.replies parent-post →
  World.post-at w parent-pid ≡ just parent-post →
  ∃[ child-post ]
    World.post-at w child-pid        ≡ just child-post
    ∧ Post.parent child-post ≡ just parent-pid
    ∧ child-pid              ≢ parent-pid
derived-reply-parents-are-valid {w} = World.only-valid-replies w

-- World.no-duplicate-replies (spec/Twitter.agda:98-101): every stored
-- post's derived reply list is duplicate-free. The stored reply lists
-- filter the unique primary key `posts.id` by `parent_id`, so a child id
-- occurs in each list at most once.
--
-- Property test: no_duplicate_replies_holds_for_generated_worlds.
derived-replies-are-duplicate-free :
  ∀ {w : World} {pid : PostId} {post : Post} →
  World.post-at w pid ≡ just post →
  uniq (Post.replies post)
derived-replies-are-duplicate-free {w} = World.no-duplicate-replies w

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

--------------------------------------------------------------------------------
--  Session validation: the resolver of `World.session-at`
--
--  The sessions module implements `resolve_session`, the validation step the
--  HTTP layer (a later task) runs for every command carrying a session
--  token. It maps a sid to the `ValidSession` witness (`World.session-at
--  sid ≡ active user` ∧ `World.account-at user ≡ just acc`) or to `Expired`,
--  the outcome `spec/Interface.agda` reports as HTTP 401 `{"error":
--  "session_expired"}` (`expired` → `outdated-login-token`).
--
--  The four case-analysis lemmas below are exactly the case analysis of
--  `can-have-valid-session` (spec/Twitter.agda), so the resolver's single
--  failure outcome is exactly the negation of
--  `∃[ acc ] ∃[ user ] ValidSession w sid acc user`: validation failures are
--  always `expired` (`Step.failed-access`), never `denied` — every `denied`
--  rule in the spec presupposes `ValidSession` (authorization, a later task).
--------------------------------------------------------------------------------

-- The forward direction of `World.only-used-sids` (`spec/Twitter.agda:78-81`):
-- a session id that is used has a `session-at` status that is not `unused`.
-- The proof is the first projection of the record field — the invariant is
-- packaged in every `World`, so nothing needs to be computed. In the Rust
-- backend `used-session-ids sid` is row-existence in the `sessions` table and
-- `unused` is row-absence (`src/sessions.rs`), so the lemma says every issued
-- sid carries a stored `active`/`revoked` row; the `unused` branch below is
-- its counterpart for unissued ids.
--
-- Property test: used_session_is_not_unused.
used-session-is-not-unused :
  ∀ {w : World} {sid : SessionId} →
  World.used-session-ids w sid →
  World.session-at w sid ≢ unused
used-session-is-not-unused {w} {sid} used =
  proj₁ (World.only-used-sids w {sid}) used

-- `can-have-valid-session`'s `unused` branch: a sid that was never used —
-- an absent row in the `sessions` table (`World.only-used-sids`:
-- `¬ used-session-ids sid → session-at sid ≡ unused`) — has no
-- valid-session witness. The resolver maps an absent or unissued sid to
-- `Expired`.
--
-- Property test: resolve_session_matches_can_have_valid_session.
unused-session-has-no-witness :
  ∀ {w : World} {sid : SessionId} →
  World.session-at w sid ≡ unused →
  ¬ (∃[ acc ] ∃[ user ] ValidSession w sid acc user)
unused-session-has-no-witness {w} {sid} p (acc , user , vs)
  with trans (sym p) (ValidSession.session-unchanged vs)
... | ()

-- `can-have-valid-session`'s `revoked` branch: a revoked session (after
-- `Step.logout` or the `Step.session-timeout` sweep) has no witness, so the
-- resolver maps it to `Expired`. There are no expiry timestamps in the spec
-- (`session-timeout` revokes in one sweep), so "expired" means
-- revoked/unknown, not time-based.
--
-- Property test: resolve_session_matches_can_have_valid_session.
revoked-session-has-no-witness :
  ∀ {w : World} {sid : SessionId} →
  World.session-at w sid ≡ revoked →
  ¬ (∃[ acc ] ∃[ user ] ValidSession w sid acc user)
revoked-session-has-no-witness {w} {sid} p (acc , user , vs)
  with trans (sym p) (ValidSession.session-unchanged vs)
... | ()

-- `can-have-valid-session`'s `yes` branch: an `active user` session whose
-- username has an account is a valid session, with the stored user and
-- account as the witness (`valid-session p q`). This is exactly the
-- `ValidSession` witness `resolve_session` returns as `SessionOutcome::Active`.
--
-- Property test: resolve_session_matches_can_have_valid_session.
active-session-with-account-is-valid :
  ∀ {w : World} {sid : SessionId} {user : String} {acc : Account} →
  World.session-at w sid ≡ active user →
  World.account-at w user ≡ just acc →
  ValidSession w sid acc user
active-session-with-account-is-valid p q = valid-session p q

-- The `World.only-valid-sessions` invariant itself
-- (`spec/Twitter.agda:82-85`): a session that is `active username` has an
-- account for `username`. The invariant is packaged in every `World`, so the
-- proof is the record-field projection — no computation, no postulates. The
-- schema deliberately has no FK on `sessions.username` (see the note below),
-- so the guarantee is behavioral: `resolve_session` (`src/sessions.rs`)
-- relies on it for its `Active` outcome — the `account-at` witness it returns
-- is exactly the `∃ acc` here — and maps the degenerate account-absent branch
-- to `Expired` rather than failing. Contrapositive:
-- `active-session-without-account-is-illegal` below; `can-have-valid-session`
-- (`spec/Twitter.agda:279-281`) derives its `no` branch from exactly this
-- field.
--
-- Property test: resolve_session_matches_can_have_valid_session — the
-- `SessionCase` generator draws session usernames from the same alphabet as
-- account usernames, so both the account-present and the degenerate
-- account-absent branch are exercised.
active-session-implies-account-exists :
  ∀ {w : World} {sid : SessionId} {username : String} →
  World.session-at w sid ≡ active username →
  ∃[ acc ] World.account-at w username ≡ just acc
active-session-implies-account-exists {w} p = World.only-valid-sessions w p

-- `can-have-valid-session`'s fourth branch: an `active` session whose
-- username has no account is illegal — `World.only-valid-sessions` demands
-- an account for every active session, and `can-have-valid-session` derives
-- `no` there from exactly that. The schema deliberately has no FK on
-- `sessions.username` (the spec's guarantee is behavioral), so the database
-- can represent the state; `resolve_session` maps it to `Expired` instead of
-- failing, consistent with the spec: no valid session exists.
--
-- Property test: resolve_session_matches_can_have_valid_session (the
-- degenerate account-absent branch).
active-session-without-account-is-illegal :
  ∀ {w : World} {sid : SessionId} {user : String} →
  World.session-at w sid ≡ active user →
  World.account-at w user ≡ nothing →
  ⊥
active-session-without-account-is-illegal {w} {user = user} p q
  with World.only-valid-sessions w p
... | acc , eq = nothing≢just (trans (sym q) eq)

-- `Step.failed-access`: a command whose extracted sid has no valid session
-- steps `before → before` with result `expired` — the world is unchanged.
-- `failed-access` is the only `Step` constructor concluding with `expired`,
-- so this is an inversion of the rule. The resolver is the validation the
-- HTTP layer runs before any command, so it must be a pure read: resolving a
-- session token writes nothing (its totality mirrors the totality of
-- `can-have-valid-session`, a total decision procedure).
--
-- Property test: resolve_session_is_read_only_and_total.
failed-access-preserves-world :
  ∀ {before after : World} {cmd : Command} →
  Step before cmd after expired →
  after ≡ before
failed-access-preserves-world (failed-access _) = refl
--------------------------------------------------------------------------------
--  Post publishing: publish sid txt nothing (Step.successful-post / failed-access)
--
--  The posts module implements the tweet path of `publish`: `Step.successful-post`
--  (with a `ValidSession` witness and no parent) maps to `PublishOutcome.Created`
--  with the `AUTOINCREMENT`-allocated pid, and `Step.failed-access` maps to
--  `PublishOutcome.Expired` (which `spec/Interface.agda` later reports as HTTP
--  401 `session_expired`). The lemmas below are the spec content of the unit
--  tests in `src/posts.rs` and the QuickCheck property tests in
--  `tests/properties.rs`; the uniqueness side condition is the existing
--  `publish-preserves-no-duplicate-posts` / `fresh-pid-not-in-newest-first`.
--------------------------------------------------------------------------------

-- Inversion of `Step.successful-post` + `new-post`: a successful parentless
-- publish stores `new-post username txt user` at the fresh pid — author = the
-- session's username, text as given, visibility =
-- `Account.default-visibility user`, status `live`, likes `[]`, replies `[]`,
-- parent `nothing` — and prepends the pid to `newest-first`. The field
-- equalities hold definitionally (`new-post` is the `post` constructor
-- applied to those components). This is exactly what the created row must
-- contain.
--
-- Property tests: published_tweet_has_spec_fields, and
-- bootstrap_persists_published_post (the same fields, checked across a
-- reentrant restart of the managed persistent database).
published-tweet-fields :
  ∀ {before after : World} {sid : SessionId} {txt : String} {pid : PostId} →
  Step before (publish sid txt nothing) after (created-post pid) →
  ∃[ username ] ∃[ user ] ∃[ acc ]
    ( ValidSession before sid acc username
    ∧ World.post-at after pid ≡ just (new-post username txt user)
    ∧ Post.author (new-post username txt user) ≡ username
    ∧ Post.text (new-post username txt user) ≡ txt
    ∧ Post.visibility (new-post username txt user) ≡ Account.default-visibility user
    ∧ Post.status (new-post username txt user) ≡ live
    ∧ Post.likes (new-post username txt user) ≡ []
    ∧ Post.replies (new-post username txt user) ≡ []
    ∧ Post.parent (new-post username txt user) ≡ nothing
    ∧ World.newest-first after ≡ pid ∷ World.newest-first before )
published-tweet-fields {before} {after} {sid} {txt} {pid}
  (successful-post {username = username} {user = user} {acc = acc} vs pin prepend _) =
  username , user , acc ,
  ( vs ,
    ( PostIsNew.is-present pin ,
      ( refl ,
        ( refl ,
          ( refl ,
            ( refl ,
              ( refl ,
                ( refl ,
                  ( refl , sym prepend )))))))))

-- The visibility default, isolated: `new-post` (spec/Twitter.agda:207-209) is
-- `post username txt (Account.default-visibility user) live [] [] nothing`, so
-- the created post's `Post.visibility` *is* the publishing account's
-- `Account.default-visibility` — and `Step.successful-post`
-- (spec/Twitter.agda:385-397) passes exactly that account, the one
-- `ValidSession.account-unchanged` witnesses for the session's username
-- (`World.account-at before username ≡ just acc`), as `new-post`'s account
-- argument. So the visibility is neither a client-supplied field (the command
-- carries only a session id and a text) nor another account's default: it is
-- inherited from the session's `World.account-at`. Both equalities hold
-- definitionally (`Post.visibility` is the visibility field of the `post`
-- constructor), so this is pure inversion of `Step.successful-post`.
--
-- Property test: publish_inherits_account_default_visibility (arbitrary
-- accounts with random `everyone` / `followers-only` defaults, arbitrary
-- session, arbitrary text) and the unit test
-- `default_visibility_is_inherited` in `src/posts.rs`.
published-tweet-inherits-default-visibility :
  ∀ {before after : World} {sid : SessionId} {txt : String} {pid : PostId} →
  Step before (publish sid txt nothing) after (created-post pid) →
  ∃[ username ] ∃[ user ] ∃[ acc ]
    ( ValidSession before sid acc username
    ∧ World.account-at before username ≡ just acc
    ∧ World.post-at after pid ≡ just (new-post username txt user)
    ∧ Post.visibility (new-post username txt user)
      ≡ Account.default-visibility user )
published-tweet-inherits-default-visibility
  {before} {after} {sid} {txt} {pid}
  (successful-post {username = username} {user = user} {acc = acc} vs pin _ _) =
  username , user , acc ,
  ( vs ,
    ( ValidSession.account-unchanged vs ,
      ( PostIsNew.is-present pin , refl ) ) )

-- The visibility is a *function of the publishing account*, not a constant: two
-- parentless publishes, each under its own valid session (the second session is
-- still valid in the world the first publish produced — `Step.successful-post`
-- changes no `session-at` and no `account-at`), yield posts whose visibilities
-- are their own accounts' defaults, so the two defaults are equal exactly when
-- the two posts' visibilities are. Both directions are the identity: each
-- `Post.visibility` reduces to its account's `Account.default-visibility`, so
-- the two sides are convertible (again `new-post`, spec/Twitter.agda:207-209).
--
-- Property test: publish_visibility_tracks_each_accounts_default (accounts with
-- independently generated defaults, compared both when they coincide and when
-- they differ), and the unit test
-- `default_visibility_follows_the_publishing_session` in `src/posts.rs`.
published-tweet-visibility-determined-by-account :
  ∀ {before after₁ after₂ : World} {sid₁ sid₂ : SessionId}
    {txt₁ txt₂ : String} {pid₁ pid₂ : PostId} →
  Step before (publish sid₁ txt₁ nothing) after₁ (created-post pid₁) →
  Step after₁ (publish sid₂ txt₂ nothing) after₂ (created-post pid₂) →
  ∃[ username₁ ] ∃[ user₁ ] ∃[ username₂ ] ∃[ user₂ ]
    ( Post.visibility (new-post username₁ txt₁ user₁)
      ≡ Account.default-visibility user₁
    ∧ Post.visibility (new-post username₂ txt₂ user₂)
      ≡ Account.default-visibility user₂
    ∧ ( Account.default-visibility user₁ ≡ Account.default-visibility user₂
        → Post.visibility (new-post username₁ txt₁ user₁)
          ≡ Post.visibility (new-post username₂ txt₂ user₂) )
    ∧ ( Post.visibility (new-post username₁ txt₁ user₁)
        ≡ Post.visibility (new-post username₂ txt₂ user₂)
        → Account.default-visibility user₁ ≡ Account.default-visibility user₂ ) )
published-tweet-visibility-determined-by-account
  {before} {after₁} {after₂} {sid₁} {sid₂} {txt₁} {txt₂} {pid₁} {pid₂}
  (successful-post {username = username₁} {user = user₁} {acc = acc₁} _ _ _ _)
  (successful-post {username = username₂} {user = user₂} {acc = acc₂} _ _ _ _) =
  username₁ , user₁ , username₂ , user₂ ,
  ( refl ,
    ( refl ,
      ( ( λ p → p ) , ( λ p → p ) ) ) )

-- Freshness of the created pid, the `PostIsNew` side of
-- `Step.successful-post`: the pid was absent before
-- (`World.post-at before pid ≡ nothing`), is present after, and — via the
-- existing `fresh-pid-not-in-newest-first` (contrapositive of
-- `World.only-valid-posts`) — never appears in `newest-first before`. The
-- `AUTOINCREMENT` allocator is what makes this hold for the implementation.
--
-- Property tests: successive_publishes_allocate_fresh_pids,
-- fresh_pid_allocation_survives_restart (the latter also across a reentrant
-- restart, where the allocator state is persisted).
published-tweet-has-fresh-pid :
  ∀ {before after : World} {sid : SessionId} {txt : String} {pid : PostId} →
  Step before (publish sid txt nothing) after (created-post pid) →
  World.post-at before pid ≡ nothing
  ∧ World.post-at after pid ≢ nothing
  ∧ pid ∉ World.newest-first before
published-tweet-has-fresh-pid {before} {after} {sid} {txt} {pid}
  (successful-post _ pin _ _) =
  PostIsNew.was-absent pin ,
  ( (λ eq → nothing≢just (trans (sym eq) (PostIsNew.is-present pin))) ,
    fresh-pid-not-in-newest-first {before} {pid} (PostIsNew.was-absent pin) )

-- Two successive parentless publishes allocate distinct pids: the second pid
-- is fresh with respect to the world after the first publish
-- (`PostIsNew.was-absent`), which already stores the first post
-- (`PostIsNew.is-present`). The property test checks this for every pair of a
-- generated publish sequence (and its iterated generalizations).
--
-- Property tests: successive_publishes_allocate_fresh_pids,
-- fresh_pid_allocation_survives_restart (the latter also across a reentrant
-- restart, where the allocator state is persisted).
successive-publishes-allocate-distinct-pids :
  ∀ {before after₁ after₂ : World} {sid : SessionId} {txt : String}
    {pid₁ pid₂ : PostId} →
  Step before (publish sid txt nothing) after₁ (created-post pid₁) →
  Step after₁ (publish sid txt nothing) after₂ (created-post pid₂) →
  pid₁ ≢ pid₂
successive-publishes-allocate-distinct-pids
  {before} {after₁} {after₂} {sid} {txt} {pid₁} {pid₂}
  (successful-post _ pin₁ _ _)
  (successful-post _ pin₂ _ _) eq =
  nothing≢just
    (trans (sym (subst (λ p → World.post-at after₁ p ≡ nothing) (sym eq)
                         (PostIsNew.was-absent pin₂)))
      (PostIsNew.is-present pin₁))

--------------------------------------------------------------------------------
--  Persistence: a post written before serving survives the restart
--
--  "Posts written before serving survive database re-establishment" is not a
--  new spec rule: `Step.successful-post` puts the post into the `after` world
--  (`World.post-at after pid ≡ just (new-post username txt user)` and
--  `pid ∷ World.newest-first before ≡ World.newest-first after`), and a
--  reentrant startup leaves the stored world untouched. The two hypotheses of
--  the lemma below are exactly that untouched-ness, phrased on the two
--  components the post lives in (`World.post-at` and the derived
--  `World.newest-first`); they are what `migration-preserves-post-invariants`
--  assumes for the whole world, and the implementation discharges them because
--  the embedded migrations are idempotent (`CREATE TABLE IF NOT EXISTS` /
--  `CREATE INDEX IF NOT EXISTS`), so bootstrapping an existing database is the
--  identity on stored data and commits the write before the response is
--  emitted (persist-before-serving).
--------------------------------------------------------------------------------

-- A published post survives a reentrant restart: the post is still stored at
-- its fresh pid with the `new-post` fields `Step.successful-post` gave it, and
-- its pid is still in the derived `World.newest-first` (the spec's prepend
-- clause puts it at the head). This is the "posts written before serving
-- survive the restart" statement; `published-tweet-fields` is the part that
-- fixes the stored fields, `published-tweet-has-fresh-pid` the freshness of
-- the pid, and `migration-preserves-post-invariants` the invariants of the
-- whole stored world — none of which mentions the created post *after* a
-- restart, which is what this lemma adds.
--
-- Property test: bootstrap_persists_published_post (which publishes on top of
-- a generated `WorldFragment`, restarts, and checks the conclusion on the
-- created post; the unit-level counterparts are
-- `posts::tests::published_post_survives_reentrant_startup` and
-- `web::tests::published_post_is_served_after_reentrant_bootstrap`).
published-post-survives-restart :
  ∀ {before after after' : World} {sid : SessionId} {txt : String} {pid : PostId} →
  Step before (publish sid txt nothing) after (created-post pid) →
  World.post-at after pid  ≡ World.post-at after' pid →
  World.newest-first after ≡ World.newest-first after' →
  ∃[ username ] ∃[ user ] ∃[ acc ]
    ( ValidSession before sid acc username
    ∧ World.post-at after' pid ≡ just (new-post username txt user)
    ∧ pid ∈ World.newest-first after' )
published-post-survives-restart
  {before} {after} {after'} {sid} {txt} {pid}
  (successful-post {username = username} {user = user} {acc = acc} vs pin prepend _)
  pat nf =
  username , user , acc ,
  ( vs ,
    ( trans (sym pat) (PostIsNew.is-present pin) ,
      subst (λ l → pid ∈ l) nf
            (subst (λ l → pid ∈ l) prepend here) ) )

--------------------------------------------------------------------------------
--  Post ordering: an arbitrary sequence of parentless publishes
--
--  `Step.successful-post` (spec/Twitter.agda:385-397) prepends the fresh pid to
--  `World.newest-first` (`pid ∷ World.newest-first before ≡ World.newest-first
--  after`), so n successive parentless publishes by any sessions fold to
--  `newest-first afterₙ ≡ pidₙ₋₁ ∷ … ∷ pid₀ ∷ newest-first before`.
--  `World.no-duplicate-posts` must survive that whole fold.
--
--  The implementation derives `World.newest-first` as
--  `SELECT id FROM posts ORDER BY id DESC` (`src/posts.rs`), which reproduces
--  exactly that fold because the `AUTOINCREMENT` allocator hands out ids that
--  are never reused and are handed out in increasing order.
--
--  Strict monotonicity is the *allocator's* guarantee, not a spec property:
--  `CreateNew` (spec/Helpers.agda) demands only freshness (`¬ used sid`), and
--  `PostIsNew` only `World.post-at before pid ≡ nothing` — the spec never
--  relates two pids by an order. So the lemmas below state the spec content of
--  the ordering: over an arbitrary publish chain every pid is fresh
--  (`chain-pids-distinct`), the final `newest-first` is the fold of the
--  prepend clause (`chain-newest-first`), and it stays duplicate-free
--  (`chain-newest-first-unique`). The strictly-ascending side (`pidᵢ₊₁ > pidᵢ`)
--  is asserted by the property tests, which is where the SQLite
--  `AUTOINCREMENT` behaviour can be checked.
--------------------------------------------------------------------------------

-- Helper for `chain-newest-first`: the fold of the prepend clause over a list
-- of pids in creation order (`prepend-all (pid ∷ pids) nf = prepend-all pids
-- (pid ∷ nf)`), i.e. `pidₙ₋₁ ∷ … ∷ pid₀ ∷ nf`.
prepend-all : List PostId → List PostId → List PostId
prepend-all []       nf   = nf
prepend-all (pid ∷ pids) nf = prepend-all pids (pid ∷ nf)

-- A chain of n parentless publishes: each step is a `Step.successful-post`
-- (`publish sid txt nothing`, result `created-post pid`) from the world the
-- previous step produced, with the pids and texts in creation order.
data PublishChain : World → List PostId → List String → World → Set₁ where
  chain-done :
    ∀ {before : World} →
    PublishChain before [] [] before
  chain-step :
    ∀ {before mid after : World} {sid : SessionId} {txt : String} {pid : PostId}
      {tail-pids : List PostId} {tail-txts : List String} →
    Step before (publish sid txt nothing) mid (created-post pid) →
    PublishChain mid tail-pids tail-txts after →
    PublishChain before (pid ∷ tail-pids) (txt ∷ tail-txts) after

-- A pid a publish allocates (`PostIsNew.was-absent`: the pid has no post in the
-- world the publish starts from) is never a pid that already has a post in that
-- same world. (Stated against a stored post instead of a used set.)
post-is-new-≢-absent :
  ∀ {before after : World} {pid pid' : PostId} {p p' : Post} →
  PostIsNew before after pid p →
  World.post-at before pid' ≡ just p' →
  pid ≢ pid'
post-is-new-≢-absent {before = before} pin present eq =
  nothing≢just
    (trans (sym (subst (λ q → World.post-at before q ≡ nothing) eq
                         (PostIsNew.was-absent pin)))
      present)

-- The "everything else unchanged" clause of `Step.successful-post`, projected
-- to one `post-at` entry (`World.post-at` of every other pid is preserved).
publish-preserves-post-at :
  ∀ {before after : World} {sid : SessionId} {txt : String} {pid pid' : PostId} →
  Step before (publish sid txt nothing) after (created-post pid) →
  pid ≢ pid' →
  World.post-at before pid' ≡ World.post-at after pid'
publish-preserves-post-at {before} {after} {sid} {txt} {pid} {pid'}
  (successful-post {username = username} _ _ _ unchanged) ne =
  proj₁ (unchanged {other-pids = pid'} {u1 = username} {u2 = username} {s = sid} ne)

-- Every pid of a publish chain differs from every pid that already has a post
-- in the chain's starting world: the head step's `PostIsNew.was-absent` rules
-- out the stored pid (`post-is-new-≢-absent`), and the tail chain rules out the
-- rest inductively (`publish-preserves-post-at` carries the stored post across
-- the step).
--
-- Property test: successive_publishes_allocate_fresh_pids (a pid of the
-- generated sequence is never one of the pre-existing world's ids, and is
-- absent from the derived `newest-first` before every publish).
chain-pids-fresh-after :
  ∀ {before after : World} {pids : List PostId} {txts : List String}
    {pid₀ : PostId} {post₀ : Post} →
  PublishChain before pids txts after →
  World.post-at before pid₀ ≡ just post₀ →
  pid₀ ∉ pids
chain-pids-fresh-after {pid₀ = pid₀} {post₀ = post₀}
  (chain-step step@(successful-post _ pin _ _) rest) present m∈ =
  let ne = post-is-new-≢-absent pin present
      preserved = publish-preserves-post-at step ne
  in ∉-prepend (λ neq → ne (sym neq))
               (chain-pids-fresh-after rest (trans (sym preserved) present))
               m∈
chain-pids-fresh-after chain-done _ ()

-- Sequence-level freshness: every pid of an arbitrary publish chain is
-- distinct (`World.no-duplicate-posts` on the allocated ids). This is the
-- generalization of `successive-publishes-allocate-distinct-pids` from two
-- publishes to n, by
-- induction over `PublishChain`: the head step stores its post in the world the
-- tail chain starts from, so `chain-pids-fresh-after` puts the head pid outside
-- the tail pids.
--
-- Property test: successive_publishes_allocate_fresh_pids (`unique_i64(&pids)`
-- over generated sequences of arbitrary length, on a pre-populated world).
chain-pids-distinct :
  ∀ {before after : World} {pids : List PostId} {txts : List String} →
  PublishChain before pids txts after →
  uniq pids
chain-pids-distinct chain-done = tt
chain-pids-distinct (chain-step (successful-post _ pin _ _) rest) =
  uniq-cons _ _ (chain-pids-fresh-after rest (PostIsNew.is-present pin))
                (chain-pids-distinct rest)

-- The fold of the spec's prepend clause over a whole chain:
-- `newest-first after ≡ pidₙ₋₁ ∷ … ∷ pid₀ ∷ newest-first before`. This is the
-- statement that the derived `ORDER BY id DESC` list (which sorts the strictly
-- ascending, never-reused `AUTOINCREMENT` ids, so it lists them newest-first)
-- is exactly the spec's prepend order — by induction over the chain, using each
-- `Step.successful-post`'s `pid ∷ newest-first before ≡ newest-first after`.
--
-- Property test: successive_publishes_allocate_fresh_pids and
-- posts::tests::successive_publishes_prepend_onto_existing_world (the final
-- `ORDER BY id DESC` list equals the pre-existing ids, descending, followed by
-- the reversed publish pids — i.e. `prepend-all pids (newest-first before)`).
chain-newest-first :
  ∀ {before after : World} {pids : List PostId} {txts : List String} →
  PublishChain before pids txts after →
  World.newest-first after ≡ prepend-all pids (World.newest-first before)
chain-newest-first chain-done = refl
chain-newest-first {before = before} {after} {pid ∷ tail-pids} {txt ∷ tail-txts}
  (chain-step (successful-post _ _ prepend _) rest) =
  trans (chain-newest-first rest)
        (cong (prepend-all tail-pids) (sym prepend))

-- `World.no-duplicate-posts` survives the whole sequence, not just one publish
-- (contrast `publish-preserves-no-duplicate-posts`, which does one prepend):
-- each chain step's pid is absent from `newest-first` of the world it starts
-- from (`fresh-pid-not-in-newest-first`, contrapositive of
-- `World.only-valid-posts`), so every prepend keeps the list duplicate-free.
--
-- Property test: successive_publishes_allocate_fresh_pids and
-- posts::tests::successive_publishes_prepend_onto_existing_world
-- (`unique_i64(&newest_first(&mut conn))` on the final derived list).
chain-newest-first-unique :
  ∀ {before after : World} {pids : List PostId} {txts : List String} →
  PublishChain before pids txts after →
  uniq (World.newest-first before) →
  uniq (World.newest-first after)
chain-newest-first-unique chain-done uq = uq
chain-newest-first-unique {before = before} {after} {pid ∷ _} {txt ∷ _}
  (chain-step (successful-post _ pin prepend _) rest) uq =
  chain-newest-first-unique rest
    (subst uniq prepend
       (uniq-cons pid (World.newest-first before)
          (fresh-pid-not-in-newest-first {before} {pid} (PostIsNew.was-absent pin))
          uq))

-- Helper for `chain-newest-first-reversed-creation-order`: `rev-go acc pids`
-- prepends `pids` (in creation order) onto `acc`, newest first.
rev-go : List PostId → List PostId → List PostId
rev-go acc []       = acc
rev-go acc (x ∷ xs) = rev-go (x ∷ acc) xs

-- The fold of the prepend clause equals the reversal: prepending a
-- creation-order list onto any accumulator yields that list reversed.
prepend-all-rev :
  ∀ (pids acc : List PostId) →
  prepend-all pids acc ≡ rev-go acc pids
prepend-all-rev []           acc = refl
prepend-all-rev (pid ∷ pids) acc = prepend-all-rev pids (pid ∷ acc)

-- The spec content of `model_newest_first` (tests/properties.rs): publishing a
-- fixture's posts in creation order onto an empty `newest-first` — the
-- `Step.successful-post` prepend fold (`pid ∷ World.newest-first before ≡
-- World.newest-first after`, spec/Twitter.agda:385-397) over the whole chain —
-- leaves `newest-first` equal to the creation-order ids reversed, i.e. newest
-- first. Since creation order is the ascending, never-reused `AUTOINCREMENT` id
-- (the allocator's guarantee above), that reversal is exactly the descending-id
-- list the helper sorts the fixture into.
--
-- Unit tests: model_newest_first_sorts_hand_built_fixture_newest_first (the
-- prepend-fold agreement over the hand-built fixture, plus the strictly
-- decreasing and duplicate-free shape),
-- model_newest_first_boundaries_are_empty_and_single (the empty and singleton
-- chains).
chain-newest-first-reversed-creation-order :
  ∀ {before after : World} {pids : List PostId} {txts : List String} →
  PublishChain before pids txts after →
  World.newest-first before ≡ [] →
  World.newest-first after ≡ rev-go [] pids
chain-newest-first-reversed-creation-order {before} {after} {pids} {txts} chain empty =
  trans (chain-newest-first chain)
        (trans (cong (prepend-all pids) empty) (prepend-all-rev pids []))

-- `Step.failed-access` applied to `publish`: a publish whose sid has no
-- valid session steps `before → before` with result `expired`, so the
-- `Expired` path writes nothing — the property test checks the `posts` table
-- byte-identical before/after. `failed-access` is the only `Step` constructor
-- concluding with `expired`, so this is an inversion (the publish-specific
-- instance of `failed-access-preserves-world`).
--
-- Property test: expired_publish_preserves_world.
expired-publish-preserves-world :
  ∀ {before after : World} {sid : SessionId} {txt : String} →
  Step before (publish sid txt nothing) after expired →
  after ≡ before
expired-publish-preserves-world (failed-access _) = refl

-- The "everything else unchanged" clause of `Step.successful-post`
-- (spec/Twitter.agda:390-396), projected out: besides storing `new-post` at
-- the fresh pid (`published-tweet-fields`) and prepending it to
-- `newest-first`, a parentless publish touches nothing else — every other
-- `post-at`, every `account-at`, every `session-at`, and every `follows`
-- entry are equal before and after. Pure inversion of the constructor's last
-- argument.
--
-- Property test: publish_without_parent_preserves_rest_of_world.
publish-without-parent-preserves-rest-of-world :
  ∀ {before after : World} {sid : SessionId} {txt : String} {pid : PostId} →
  Step before (publish sid txt nothing) after (created-post pid) →
  (∀ {other-pids u1 u2 s} →
    pid ≢ other-pids →
    World.post-at before other-pids ≡ World.post-at after other-pids
    ∧ World.account-at before u1    ≡ World.account-at after u1
    ∧ World.session-at before s     ≡ World.session-at after s
    ∧ World.follows before u1 u2    ≡ World.follows after u1 u2)
publish-without-parent-preserves-rest-of-world (successful-post _ _ _ unchanged) = unchanged

-- Helper used by `publish-without-parent-adds-no-replies` below: the derived
-- `Post.replies` of a `World.post-at` lookup (the `replies` component of the
-- stored post; `nothing` when the id has no post).
replies-at : Maybe Post → Maybe (List PostId)
replies-at (just p) = just (Post.replies p)
replies-at nothing  = nothing

-- Reply-side consequence of the unchanged clause: a parentless publish never
-- links into an existing reply list. `Post.replies` is a stored field of
-- `Post`, so the unchanged `post-at` of every other id (via congruence on
-- `replies-at`) means no other post's reply list — and, since the created
-- post has `Post.parent ≡ nothing` (`published-tweet-fields`), no derived
-- reply list — changes. Contrast `Step.successful-reply`, which is exactly
-- the rule that prepends to a parent's `replies`. The `sid` / `username`
-- witnesses are carried into the proof only to instantiate the `u1`, `u2`, `s`
-- of the unchanged clause, which the conclusion does not mention.
--
-- Property test: publish_without_parent_preserves_rest_of_world (the
-- per-post `Post.replies` of the before/after `WorldView`s, over a generated
-- world that already contains replies, plus the check that no derived reply
-- list gains the fresh pid).
publish-without-parent-adds-no-replies :
  ∀ {before after : World} {sid : SessionId} {txt : String} {pid : PostId} →
  Step before (publish sid txt nothing) after (created-post pid) →
  ∀ {pid' : PostId} →
  pid ≢ pid' →
  replies-at (World.post-at before pid') ≡ replies-at (World.post-at after pid')
publish-without-parent-adds-no-replies {sid = sid}
  (successful-post {username = username} _ _ _ unchanged) neq =
  cong replies-at (proj₁ (unchanged {u1 = username} {u2 = username} {s = sid} neq))

--------------------------------------------------------------------------------
--  Replies: `publish sid txt (just ppid)` (Step.successful-reply)
--
--  `Step.successful-reply` (spec/Twitter.agda:399-420) stores the fresh reply
--  `new-reply username txt user ppid ppost` at `pid`, prepends `pid` to
--  `World.newest-first`, replaces the parent post `ppost` by `ppost'` whose
--  `Post.replies` is `pid ∷ preplies` (all other parent fields unchanged), and
--  leaves every other `post-at`, every `account-at`, every `session-at`, and
--  every `World.follows` entry unchanged. The schema derives `Post.replies`
--  from `posts.parent_id` (`posts.rs::replies_of`), so `ORDER BY id DESC`
--  lists the new reply at the head of the parent's derived reply list.
--
--  These lemmas are the spec content of the QuickCheck property
--  `reply_prepends_fresh_pid_to_parent_replies_and_preserves_rest_of_world`
--  and the unit test
--  `posts::tests::reply_prepends_pid_to_parent_replies_and_preserves_other_posts`
--  in `tests/properties.rs` / `src/posts.rs`.
--------------------------------------------------------------------------------

-- Parent-field preservation of `Step.successful-reply`: the parent post before
-- is `post pauthor ptxt pvisibility live plikes preplies pparent` and after is
-- the same post with `pid` prepended to `replies`. Both equalities hold
-- definitionally from the constructor's two post-shape hypotheses.
reply-parent-update :
  ∀ {ppost ppost' : Post} {pid : PostId}
    {pauthor ptxt : String} {pvisibility : Visibility}
    {plikes : List String} {preplies : List PostId} {pparent : Maybe PostId} →
  ppost  ≡ post pauthor ptxt pvisibility live plikes preplies pparent →
  ppost' ≡ post pauthor ptxt pvisibility live plikes (pid ∷ preplies) pparent →
  ppost' ≡ record ppost { replies = pid ∷ Post.replies ppost }
reply-parent-update refl refl = refl

-- `Step.successful-reply`'s parent-update conclusion: the parent resolves to
-- `ppost` before and `ppost'` after, and `ppost'` is exactly `ppost` with the
-- fresh `pid` prepended to `Post.replies` (the derived reply list; all other
-- parent fields unchanged).
--
-- Property test:
-- reply_prepends_fresh_pid_to_parent_replies_and_preserves_rest_of_world
-- (the `parent_updated` conjunct); unit test:
-- posts::tests::reply_prepends_pid_to_parent_replies_and_preserves_other_posts.
reply-prepends-to-parent-replies :
  ∀ {before after : World} {sid : SessionId} {txt : String}
    {pid ppid : PostId} →
  Step before (publish sid txt (just ppid)) after (created-post pid) →
  ∃[ ppost ] ∃[ ppost' ]
    ( World.post-at before ppid ≡ just ppost
    ∧ World.post-at after  ppid ≡ just ppost'
    ∧ ppost' ≡ record ppost { replies = pid ∷ Post.replies ppost } )
reply-prepends-to-parent-replies
  (successful-reply _ _ _ _ e1 e2 pb pa _ _) =
  _ , _ , ( pb , ( pa , reply-parent-update e1 e2 ) )

-- `Step.successful-reply`'s "everything else unchanged" clause
-- (spec/Twitter.agda:411-419), projected out: besides the new reply at `pid`
-- and the updated parent at `ppid`, every other `post-at`, every `account-at`,
-- every `session-at`, and every `World.follows` entry are equal before and
-- after. Unlike `Step.successful-post`, the spec's clause requires both
-- `pid ≢ other-pids` and `ppid ≢ other-pids`.
--
-- Property test:
-- reply_prepends_fresh_pid_to_parent_replies_and_preserves_rest_of_world
-- (the `rest_unchanged` conjunct).
reply-preserves-rest-of-world :
  ∀ {before after : World} {sid : SessionId} {txt : String}
    {pid ppid : PostId} →
  Step before (publish sid txt (just ppid)) after (created-post pid) →
  (∀ {other-pids u1 u2 s} →
    pid  ≢ other-pids →
    ppid ≢ other-pids →
    World.post-at before other-pids ≡ World.post-at after other-pids
    ∧ World.account-at before u1    ≡ World.account-at after u1
    ∧ World.session-at before s     ≡ World.session-at after s
    ∧ World.follows before u1 u2    ≡ World.follows after u1 u2)
reply-preserves-rest-of-world (successful-reply _ _ _ _ _ _ _ _ _ unchanged) =
  unchanged

-- `Step.successful-reply` also prepends the fresh `pid` to
-- `World.newest-first` (spec/Twitter.agda:403), which the derived
-- `ORDER BY id DESC` list reproduces.
--
-- Property test:
-- reply_prepends_fresh_pid_to_parent_replies_and_preserves_rest_of_world
-- (the `newest_first_prepended` conjunct).
reply-prepends-newest-first :
  ∀ {before after : World} {sid : SessionId} {txt : String}
    {pid ppid : PostId} →
  Step before (publish sid txt (just ppid)) after (created-post pid) →
  pid ∷ World.newest-first before ≡ World.newest-first after
reply-prepends-newest-first (successful-reply _ _ prepend _ _ _ _ _ _ _) =
  prepend

-- The reply's pid is fresh: absent from `World.post-at` before the step
-- (`PostIsNew.was-absent`) and present after (`PostIsNew.is-present`).
--
-- Property test:
-- reply_prepends_fresh_pid_to_parent_replies_and_preserves_rest_of_world
-- (the `pid_was_absent` / `pid_is_present` conjuncts).
reply-has-fresh-pid :
  ∀ {before after : World} {sid : SessionId} {txt : String}
    {pid ppid : PostId} →
  Step before (publish sid txt (just ppid)) after (created-post pid) →
  World.post-at before pid ≡ nothing
  ∧ World.post-at after  pid ≢ nothing
reply-has-fresh-pid {pid = pid} (successful-reply _ pin _ _ _ _ _ _ _ _) =
  PostIsNew.was-absent pin ,
  (λ eq → nothing≢just (trans (sym eq) (PostIsNew.is-present pin)))

-- `Step.failed-reply` (`spec/Twitter.agda:422-426`) is the only `Step`
-- constructor concluding a `publish … (just ppid)` with `denied`, so this is an
-- inversion of the rule: a denied reply steps `before → before`, leaving the
-- world — and hence every stored reply — unchanged.
--
-- Property test: failed_reply_denies_preserves_world_and_stores_no_reply.
failed-reply-preserves-world :
  ∀ {before after : World} {sid : SessionId} {txt : String} {ppid : PostId} →
  Step before (publish sid txt (just ppid)) after denied →
  after ≡ before
failed-reply-preserves-world (failed-reply _ _) = refl

-- With a valid session and an unreadable parent (`¬ CanReadPost before sid
-- ppid`) the reply command concludes `denied` with the world unchanged. This is
-- the hypothesis pair the property test sets up: an absent, `deleted`, or
-- unfollowed `followers-only` parent is exactly `¬ CanReadPost`, by
-- `not-can-read-post-missing` / `not-can-read-post-deleted` /
-- `not-can-read-post-unfollowed-followers-only`.
--
-- Property test: failed_reply_denies_preserves_world_and_stores_no_reply.
failed-reply-denies-unreadable-parent :
  ∀ {before : World} {sid : SessionId} {txt : String} {ppid : PostId}
    {acc : Account} {user : String} →
  ValidSession before sid acc user →
  ¬ CanReadPost before sid ppid →
  Step before (publish sid txt (just ppid)) before denied
failed-reply-denies-unreadable-parent vs ncpr = failed-reply vs ncpr

--------------------------------------------------------------------------------
--  `World.only-valid-replies` (spec/Twitter.agda:90-97) over arbitrary
--  publish/reply sequences
--
--  A `ReplyChain` is an arbitrary sequence of successful steps —
--  `Step.successful-post` (parentless publishes) and `Step.successful-reply` —
--  starting from any world, recording the reply links (`child-pid`,
--  `parent-pid`) each successful reply creates. The denied rules
--  (`Step.failed-reply`, `Step.failed-access`) step `before → before`
--  (`failed-reply-preserves-world`, `expired-publish-preserves-world`), so a
--  sequence with denied commands preserves every link vacuously and is
--  modelled by skipping them.
--
--  `World.only-valid-replies` says: for every derived reply
--  `child-pid ∈ Post.replies parent-post` of a resolved parent, the child
--  resolves to a stored post whose `Post.parent` is exactly `just
--  parent-pid`, and `child-pid ≢ parent-pid`. `valid-link-in` states that
--  conjunction for one link (plus the parent resolving, which the spec's
--  premise supplies), and `reply-chain-links-are-valid` proves every link of
--  every chain is valid in the chain's final world:
--
--  - `reply-step-creates-valid-link`: a successful reply's own link is valid
--    in the world the step produces — the child is the fresh
--    `new-reply username txt user ppid ppost`, whose `Post.parent` field is
--    `just parent-id` in both visibility clauses
--    (`new-reply-parent-is-just`), and `pid ≢ ppid` is the rule's own premise;
--  - `post-step-preserves-link` / `reply-step-preserves-link`: every link
--    valid before a step stays valid after it — a parentless publish changes
--    no `post-at` but its own fresh pid (`publish-preserves-post-at`), and a
--    reply updates only the parent's `replies` field, keeping its `parent`
--    field (`reply-preserves-rest-of-world`, `reply-parent-update`);
--  - `chain-preserves-link-valid` carries a valid link across the whole chain.
--
--  Property test: only_valid_replies_holds_over_publish_reply_sequences —
--  every link a random publish/reply sequence creates is valid in the final
--  world, and every derived reply list of the final world satisfies
--  `World.only-valid-replies`.
--------------------------------------------------------------------------------

-- A derived reply link: the child `pid` that the derived `Post.replies` list
-- of its parent `ppid` contains (the spec's `child-pid ∈ Post.replies
-- parent-post` pair).
record ReplyLink : Set where
  constructor reply-link
  field
    link-child  : PostId
    link-parent : PostId

-- One link is valid in a world exactly per `World.only-valid-replies`
-- (spec/Twitter.agda:90-97): the child resolves to a stored post, the parent
-- resolves to a stored post, the child's `Post.parent` is exactly `just
-- link-parent`, and the child's id differs from the parent's.
valid-link-in : World → ReplyLink → Set
valid-link-in w (reply-link child parent) =
  ∃[ child-post ] ∃[ parent-post ]
    ( World.post-at w child   ≡ just child-post
    ∧ World.post-at w parent  ≡ just parent-post
    ∧ Post.parent child-post  ≡ just parent
    ∧ child                   ≢ parent )

-- A chain of successful steps from `before` to `after`, recording the reply
-- links in creation order. `Step.failed-reply` / `Step.failed-access` leave
-- the world unchanged, so they contribute no step and no link.
data ReplyChain : World → List ReplyLink → World → Set₁ where
  reply-chain-done :
    ∀ {before : World} →
    ReplyChain before [] before
  reply-chain-post :
    ∀ {before mid after : World} {sid : SessionId} {txt : String}
      {pid : PostId} {links : List ReplyLink} →
    Step before (publish sid txt nothing) mid (created-post pid) →
    ReplyChain mid links after →
    ReplyChain before links after
  reply-chain-reply :
    ∀ {before mid after : World} {sid : SessionId} {txt : String}
      {pid ppid : PostId} {links : List ReplyLink} →
    Step before (publish sid txt (just ppid)) mid (created-post pid) →
    ReplyChain mid links after →
    ReplyChain before (reply-link pid ppid ∷ links) after

-- `new-reply` (spec/Twitter.agda:211-215) stores `just parent-id` in the
-- reply's `Post.parent` field in both visibility clauses: the child side of
-- every successful reply's link.
new-reply-parent-is-just :
  ∀ {username txt : String} {user : Account} {ppid : PostId} {ppost : Post} →
  Post.parent (new-reply username txt user ppid ppost) ≡ just ppid
new-reply-parent-is-just {ppost = post _ _ everyone _ _ _ _} = refl
new-reply-parent-is-just {ppost = post _ _ followers-only _ _ _ _} = refl

-- A successful reply's own link is valid in the world the step produces: the
-- child is the fresh post `new-reply username txt user ppid ppost`
-- (`PostIsNew.is-present`), the parent resolves (`pa`), the child's
-- `Post.parent` field is `just ppid` (`new-reply-parent-is-just`), and
-- `pid ≢ ppid` is the rule's own premise.
reply-step-creates-valid-link :
  ∀ {before after : World} {sid : SessionId} {txt : String}
    {pid ppid : PostId} →
  Step before (publish sid txt (just ppid)) after (created-post pid) →
  valid-link-in after (reply-link pid ppid)
reply-step-creates-valid-link
  (successful-reply {txt = txt} {username = username} {user = user}
                    {ppid = ppid} {ppost = ppost}
                    _ pin _ _ _ _ _ pa ne _) =
  _ , _ ,
    ( PostIsNew.is-present pin
    , pa
    , new-reply-parent-is-just {username = username} {txt = txt} {user = user}
                               {ppid = ppid} {ppost = ppost}
    , ne )

-- For a pid that is neither the fresh reply pid nor the parent pid, a
-- successful reply step leaves `World.post-at` unchanged (the first component
-- of `reply-preserves-rest-of-world`'s "everything else unchanged" clause).
reply-preserves-other-post-at :
  ∀ {before after : World} {sid : SessionId} {txt : String}
    {pid ppid other : PostId} →
  Step before (publish sid txt (just ppid)) after (created-post pid) →
  pid ≢ other → ppid ≢ other →
  World.post-at before other ≡ World.post-at after other
reply-preserves-other-post-at {sid = sid} {other = other}
  (successful-reply {username = username} _ _ _ _ _ _ _ _ _ unchanged)
  ne-pid ne-ppid =
  proj₁ (unchanged {other-pids = other} {u1 = username} {u2 = username} {s = sid}
        ne-pid ne-ppid)

-- `¬ (x ≡ y)` as `y ≢ x` (the `no` branches of `≟ₚ` give the negation in the
-- decision's argument order, while `reply-preserves-other-post-at` wants the
-- parent id first).
¬→≢-sym : ∀ {x y : PostId} → ¬ (x ≡ y) → y ≢ x
¬→≢-sym neq eq = neq (sym eq)

-- The fresh reply pid is never a pid that already has a post before the step
-- (`PostIsNew.was-absent` via `post-is-new-≢-absent`): a link whose child or
-- parent has a post before the step is never the fresh pid, so its entry is
-- untouched by the unchanged clause.
reply-step-preserves-link :
  ∀ {before after : World} {sid : SessionId} {txt : String}
    {pid ppid child parent : PostId} →
  Step before (publish sid txt (just ppid)) after (created-post pid) →
  valid-link-in before (reply-link child parent) →
  valid-link-in after (reply-link child parent)
reply-step-preserves-link {before = before} {after = after}
  {pid = pid} {ppid = ppid} {child = child} {parent = parent}
  step@(successful-reply _ pin _ _ e1 e2 pb pa ne _)
  (child-post , parent-post , echild , eparent , epar , ne-link)
  with child ≟ₚ ppid | parent ≟ₚ ppid
-- The child *is* the parent: impossible — `ne-link` says the ids differ.
... | yes c-eq | yes p-eq = ⊥-elim (ne-link (trans c-eq (sym p-eq)))
-- The child *is* the parent (and the parent is not the parent post): the rule
-- updates exactly that entry (to `ppost'`), and every field but `replies` of
-- the post survives the update (`reply-parent-update`), so the child's
-- `parent` field — and hence the link — is preserved. `child-post ≡ ppost`
-- (`pb` + `c-eq` via `just-injective`) carries `epar` across the
-- identification.
... | yes c-eq | no ¬p-eq =
  _ , _ ,
    ( trans (cong (World.post-at after) c-eq) pa
    , trans (sym (reply-preserves-other-post-at step
                                       (post-is-new-≢-absent pin eparent)
                                       (¬→≢-sym ¬p-eq)))
            eparent
    , trans (cong Post.parent e2)
            (trans (sym (cong Post.parent e1))
                   (subst (λ z → Post.parent z ≡ just parent)
                          (just-injective
                             (trans (sym echild)
                                    (trans (cong (World.post-at before) c-eq) pb)))
                          epar))
    , ne-link )
-- The child is not the parent post: its entry is unchanged (the fresh pid
-- rules out `child ≡ pid`, and `¬c-eq`/`¬p-eq` rule out the parent entry),
-- so `epar` is preserved as it stands.
... | no ¬c-eq | yes p-eq =
  _ , _ ,
    ( trans (sym (reply-preserves-other-post-at step
                                       (post-is-new-≢-absent pin echild)
                                       (¬→≢-sym ¬c-eq)))
            echild
    , trans (cong (World.post-at after) p-eq) pa
    , epar
    , ne-link )
... | no ¬c-eq | no ¬p-eq =
  _ , _ ,
    ( trans (sym (reply-preserves-other-post-at step
                                       (post-is-new-≢-absent pin echild)
                                       (¬→≢-sym ¬c-eq)))
            echild
    , trans (sym (reply-preserves-other-post-at step
                                       (post-is-new-≢-absent pin eparent)
                                       (¬→≢-sym ¬p-eq)))
            eparent
    , epar
    , ne-link )

-- A parentless publish preserves every valid link: its only change is the
-- fresh post at `pid` (`Step.successful-post`), and the link's child and
-- parent both have posts before the step, so neither is the fresh pid
-- (`post-is-new-≢-absent`); `publish-preserves-post-at` carries both entries
-- across the step, and the `parent` field of the child post is untouched.
post-step-preserves-link :
  ∀ {before after : World} {sid : SessionId} {txt : String}
    {pid child parent : PostId} →
  Step before (publish sid txt nothing) after (created-post pid) →
  valid-link-in before (reply-link child parent) →
  valid-link-in after (reply-link child parent)
post-step-preserves-link
  step@(successful-post _ pin _ _)
  (child-post , parent-post , echild , eparent , epar , ne-link) =
  _ , _ ,
    ( trans (sym (publish-preserves-post-at step (post-is-new-≢-absent pin echild)))
            echild
    , trans (sym (publish-preserves-post-at step (post-is-new-≢-absent pin eparent)))
            eparent
    , epar
    , ne-link )

-- A link valid in a chain's starting world stays valid in its final world:
-- every step preserves valid links (`post-step-preserves-link`,
-- `reply-step-preserves-link`).
chain-preserves-link-valid :
  ∀ {before after : World} {links : List ReplyLink} {link : ReplyLink} →
  ReplyChain before links after →
  valid-link-in before link →
  valid-link-in after link
chain-preserves-link-valid reply-chain-done valid = valid
chain-preserves-link-valid (reply-chain-post step rest) valid =
  chain-preserves-link-valid rest (post-step-preserves-link step valid)
chain-preserves-link-valid (reply-chain-reply step rest) valid =
  chain-preserves-link-valid rest (reply-step-preserves-link step valid)

-- The sequence-level content of `World.only-valid-replies`
-- (spec/Twitter.agda:90-97): over an arbitrary sequence of successful steps —
-- the links a publish/reply sequence creates — every recorded link is valid
-- in the chain's final world: the child resolves, the child's `Post.parent`
-- is exactly `just` the recorded parent, and the ids differ. Denied commands
-- (`Step.failed-reply`, `Step.failed-access`) store no reply and leave the
-- world unchanged, so they add no link.
--
-- Property test: only_valid_replies_holds_over_publish_reply_sequences (every
-- link a random publish/reply sequence creates is valid in the final world,
-- and every derived reply list of the final world satisfies
-- `World.only-valid-replies`).
reply-chain-links-are-valid :
  ∀ {before after : World} {links : List ReplyLink} →
  ReplyChain before links after →
  ∀ {link : ReplyLink} →
  link ∈ links →
  valid-link-in after link
reply-chain-links-are-valid reply-chain-done ()
reply-chain-links-are-valid (reply-chain-post _ rest) link∈ =
  reply-chain-links-are-valid rest link∈
reply-chain-links-are-valid (reply-chain-reply step rest) here =
  chain-preserves-link-valid rest (reply-step-creates-valid-link step)
reply-chain-links-are-valid (reply-chain-reply _ rest) (there link∈) =
  reply-chain-links-are-valid rest link∈

--------------------------------------------------------------------------------
--  Wire layer of `POST /api/post-tweet` (spec/Interface.agda)
--
--  `spec/Interface.agda` postulates its wire-format helpers (`unlines-crlf`,
--  `show`, `_++_` — lines 13-20), so it cannot be imported under
--  `agda --safe`. The definitions below are the local model of the route's
--  response mapping (`to-output`, lines 328-338, rendered by `to-response`,
--  lines 224-306); they are helpers for the lemmas that follow, and every
--  lemma states something about spec entities (`Result`, `created-post`,
--  `expired`, `PostId`). The Rust counterpart is `src/api.rs`
--  (`post_tweet_response`, `post_tweet`) and the QuickCheck properties in
--  `tests/properties.rs`.
--
--  Request parsing is deliberately not modeled: the API is "entirely
--  unvalidated on purpose" (Interface.agda:33), so the parser has no spec
--  function to state a theorem about. The string-level parse contract (the
--  `show tk ∷ txt ∷ []` body, Interface.agda:58-62, framed by CRLF or LF)
--  is pinned by the unit tests in `src/api.rs` instead.
--------------------------------------------------------------------------------

-- The routes' response shapes, mirroring `to-output`'s clauses reachable
-- from the two implemented routes — `created-post pid` → `tweet-id pid`
-- (Interface.agda:337), `returned-timeline xs` → `timeline xs`
-- (Interface.agda:335), and `expired` → `outdated-login-token`
-- (Interface.agda:332) — as rendered by `to-response`: HTTP 200,
-- `application/json`, `{"tweet_id": "<id>"}` (lines 249-257),
-- `{"timeline": [...]}` with `show-tweets`'s bare ids (lines 219-222,
-- 258-267), and HTTP 401, `{"error": "session_expired"}` (lines 240-248).
data RouteResponse : Set where
  route-tweet-id        : PostId → RouteResponse
  route-timeline        : List PostId → RouteResponse
  route-session-expired : RouteResponse
  route-session-token   : SessionId → RouteResponse
  route-login-failed    : RouteResponse
  route-unreachable     : RouteResponse

-- `to-output` restricted to the routes modelled here: a parentless
-- `publish` concludes only with `created-post` (`Step.successful-post`,
-- `published-tweet-fields`) or `expired` (`Step.failed-access`,
-- `expired-publish-preserves-world`), `read-personal-timeline` only
-- with `returned-timeline` (`Step.get-personal-timeline`,
-- `private-timeline-valid-session-result-is-pipeline`) or `expired`
-- (`private-timeline-never-denied`), and `authenticate` only with
-- `issued-session` or `login-failed`
-- (`authenticate-issued-session-comes-from-login` / 
-- `authenticate-login-failed-comes-from-failed-login`); the other `Result`
-- constructors are other endpoints' outcomes (`to-output`,
-- Interface.agda:328-338) and are unreachable here, hence the catch-all.
route-response : Result → RouteResponse
route-response (created-post pid)      = route-tweet-id pid
route-response (returned-timeline xs) = route-timeline xs
route-response expired                = route-session-expired
route-response (issued-session sid)   = route-session-token sid
route-response login-failed           = route-login-failed
route-response _                      = route-unreachable

-- `to-output (created-post x) = tweet-id x` (Interface.agda:337): the route's
-- created response is exactly the tweet-id response — the fresh pid allocated
-- by `Step.successful-post` is what the client sees, quoted as a string in
-- the 200 JSON body (Interface.agda:249-257). The persisted post's fields
-- are `published-tweet-fields`; this pins the response mapping.
--
-- Property tests: post_tweet_created_maps_to_tweet_id,
-- created_response_is_tweet_id_json.
post-tweet-created-maps-to-tweet-id :
  ∀ {pid : PostId} →
  route-response (created-post pid) ≡ route-tweet-id pid
post-tweet-created-maps-to-tweet-id = refl

-- `to-output expired = outdated-login-token` (Interface.agda:332): the route's
-- expired response is exactly the session-expired response — the 401 JSON
-- body of `Step.failed-access` (Interface.agda:240-248), the outcome that
-- writes nothing (`expired-publish-preserves-world`) — and it is distinct
-- from the created response (the route never reports an expired session as a
-- successful post).
--
-- Property tests: post_tweet_expired_maps_to_session_expired,
-- expired_response_is_session_expired_json.
post-tweet-expired-maps-to-session-expired :
  route-response expired ≡ route-session-expired
post-tweet-expired-maps-to-session-expired = refl

--------------------------------------------------------------------------------
--  Wire layer of `POST /api/private-timeline` (spec/Interface.agda)
--
--  The route parses the `show tk ∷ show len ∷ []` body (Interface.agda:162-
--  171), runs `read-personal-timeline` (`from-input`, line 347), and maps
--  the outcome via the shared `route-response` above: `returned-timeline xs`
--  → `route-timeline xs` (200 `{"timeline": [...]}`, `to-response`, lines
--  258-267, with `show-tweets`'s bare-id rendering, lines 219-222) and
--  `expired` → `route-session-expired` (401 `{"error": "session_expired"}`,
--  lines 240-248). The Rust counterpart is `src/api.rs`
--  (`private_timeline_response`, `private_timeline`) and
--  `src/posts.rs` (`read_personal_timeline`); the QuickCheck properties are
--  in `tests/properties.rs`.
--
--  Request parsing is deliberately not modeled: the API is "entirely
--  unvalidated on purpose" (Interface.agda:33), so the parser has no spec
--  function to state a theorem about. The string-level parse contract (the
--  `show tk ∷ show len ∷ []` body, Interface.agda:162-171, framed by CRLF or
--  LF) is pinned by the unit tests in `src/api.rs` instead.
--------------------------------------------------------------------------------

-- The only `Step` rules that conclude with `read-personal-timeline` are
-- `get-personal-timeline` (a valid session ⇒ `returned-timeline` of the
-- personal-timeline pipeline) and `failed-access` (no valid session ⇒
-- `expired`): there is no `denied` rule for this command — every `denied`
-- rule in the spec presupposes `ValidSession` and mentions other commands
-- (and session-validation failures are always `expired`:
-- `unused-session-has-no-witness` / `revoked-session-has-no-witness`).
-- Inversion of the `Step` hypothesis; the route's two outcomes are exactly
-- these two results.
--
-- Unit tests: route_private_timeline_returns_followed_authors_newest_first
-- and route_private_timeline_expired_returns_401_and_writes_nothing in
-- `src/api.rs` (the route's two outcomes; there is no 403 path).
private-timeline-never-denied :
  ∀ {before after : World} {sid : SessionId} {n : Nat} {result : Result} →
  Step before (read-personal-timeline sid n) after result →
  result ≡ expired ⊎ (∃[ xs ] result ≡ returned-timeline xs)
private-timeline-never-denied (get-personal-timeline _) = inj₂ (_ , refl)
private-timeline-never-denied (failed-access _)         = inj₁ refl

-- The spec pipeline of `Step.get-personal-timeline`
-- (spec/Twitter.agda:555-564), as a named helper:
-- `take n ∘ filterᵇ (follows-post-author w user) ∘ filter (can-read-post w
-- sid) ∘ World.newest-first`. Every listed post is live and its author is
-- followed by `user` — the `follows` join of the Diesel query — and the list
-- is newest-first (the derived `ORDER BY id DESC`).
personal-pipeline : World → String → SessionId → Nat → List PostId
personal-pipeline w user sid n =
  take n
    (filterᵇ (follows-post-author w user)
      (filter (can-read-post w sid) (World.newest-first w)))

-- With a `ValidSession` witness, the result of `read-personal-timeline` is
-- exactly `returned-timeline` of the spec pipeline: inversion of
-- `Step.get-personal-timeline` (the rule's own `ValidSession` witness is the
-- conclusion's witness, and its pipeline term is `personal-pipeline` up to
-- the definition of `_∘_`). The `failed-access` branch is contradictory —
-- its hypothesis rules out the witness.
--
-- Property test: personal_timeline_matches_spec_pipeline (the reference
-- implementation there is `personal-pipeline` over the generated world).
private-timeline-valid-session-result-is-pipeline :
  ∀ {before after : World} {sid : SessionId} {n : Nat} {result : Result} →
  (∃[ acc ] ∃[ user ] ValidSession before sid acc user) →
  Step before (read-personal-timeline sid n) after result →
  ∃[ acc ] ∃[ user ]
    ( ValidSession before sid acc user
    ∧ result ≡ returned-timeline (personal-pipeline before user sid n) )
private-timeline-valid-session-result-is-pipeline
  (acc , user , vs)
  (get-personal-timeline {acc = acc'} {user = user'} w) =
  acc' , user' , ( w , refl )
private-timeline-valid-session-result-is-pipeline
  {sid = sid}
  (acc , user , vs)
  (failed-access novalid) =
  ⊥-elim (novalid {sid} refl (acc , user , vs))

-- The focused property test for `Step.get-personal-timeline`
-- (spec/Twitter.agda:555-564) generates the world in which the pipeline
-- collapses: one account with an active session, a self-follow, and only live
-- posts by that user. There both filter stages of `personal-pipeline` are the
-- identity on `World.newest-first`, so the result is exactly `take n` of the
-- newest-first list:
--
-- - `filter (can-read-post before sid)` (line 562): every listed post exists
--   and is valid (`World.only-valid-posts`), and — by the world hypothesis —
--   is live and authored by the session user. Such a post is readable by the
--   session user (`can-read-post-does-true`): the `everyone` case is
--   `post-is-public`, the `followers-only` case reduces to the self-follow
--   (`readable-po`);
-- - `filterᵇ (follows-post-author before user)` (line 561):
--   `follows-post-author` is `World.follows user ∘ Post.author` on an existing
--   post (line 364), which is the self-follow (`follows-post-author-true`);
-- - `take n` (line 560) truncates.
--
-- The two collapse lemmas are generic: a filter whose predicate decides `yes`
-- (resp. is `true`) on every member keeps the list unchanged.
--
-- Property test: personal_timeline_self_follow_returns_take_of_newest_first
-- (`tests/properties.rs`) — in the generated one-account world the timeline is
-- exactly `take n` of the derived `ORDER BY id DESC` list, strictly decreasing.
-- The strictly-decreasing side is the allocator/derivation's guarantee (the
-- `AUTOINCREMENT` ids and the `ORDER BY id DESC` derivation; `CreateNew` only
-- demands freshness — see the publish-chain section above), asserted by the
-- property test, not a spec theorem.
false≢true : false ≢ true
false≢true ()

-- A filter whose predicate decides `yes` on every member keeps the list.
filter-keeps-members :
  ∀ {A : Set} {p : Level} {P : Pred A p} {P? : Decidable P} →
  ∀ (xs : List A) →
  (∀ x → x ∈ xs → does (P? x) ≡ true) →
  filter P? xs ≡ xs
filter-keeps-members [] h = refl
filter-keeps-members {A} {p} {P} {P?} (x ∷ xs) h
  with does (P? x) in eq
... | true  = cong (x ∷_) (filter-keeps-members xs (λ y y∈ → h y (there y∈)))
... | false = ⊥-elim (false≢true (trans (sym eq) (h x here)))

-- The `filterᵇ` version (`filterᵇ p = filter (T? ∘ p)`): a predicate that is
-- `true` on every member keeps the list.
filterᵇ-keeps-members :
  ∀ {A : Set} {P : A → Bool} →
  ∀ (xs : List A) →
  (∀ x → x ∈ xs → P x ≡ true) →
  filterᵇ P xs ≡ xs
filterᵇ-keeps-members {A} {P} [] h = refl
filterᵇ-keeps-members {A} {P} (x ∷ xs) h
  with P x in eq
... | true =
    cong (x ∷_)
         (filterᵇ-keeps-members xs (λ y y∈ → h y (there y∈)))
... | false = ⊥-elim (false≢true (trans (sym eq) (h x here)))

-- `follows-post-author w user pid` (spec/Twitter.agda:364-367) is `true` when
-- the post exists, is authored by `user`, and `user` follows themself.
follows-post-author-true :
  ∀ {w : World} {user : String} {pid : PostId} {po : Post} →
  World.post-at w pid ≡ just po →
  Post.author po ≡ user →
  World.follows w user user ≡ true →
  follows-post-author w user pid ≡ true
follows-post-author-true {w} {user} {pid} {po} eq aauthor fself
  with World.post-at w pid
... | just p' =
    trans (cong (World.follows w user) (cong Post.author (just-injective eq)))
          (trans (cong (World.follows w user) aauthor) fself)
... | nothing = ⊥-elim (nothing≢just eq)

-- A live post authored by the session user is readable by that user: the
-- `everyone` case is public (`post-is-public`); the `followers-only` case
-- reduces to the self-follow (`post-is-private` with `World.follows user
-- author`, where `author ≡ user`).
readable-po :
  ∀ {w : World} {sid : SessionId} {acc : Account} {user : String}
    {pid : PostId} {po : Post} →
  ValidSession w sid acc user →
  World.post-at w pid ≡ just po →
  Post.author po ≡ user →
  Post.status po ≡ live →
  World.follows w user user ≡ true →
  CanReadPost w sid pid
readable-po {w} {sid} {acc} {user} {pid} {po} vs eqpo aauthor alive fself
  with po
... | post a t vis sts likes replies parent
  with vis
... | everyone =
    post-is-public vs eqpo refl alive
... | followers-only =
    post-is-private vs eqpo refl alive
      (trans (cong (World.follows w user) aauthor) fself)

-- Hence `can-read-post` decides `yes` on such a post: were it to decide `no`,
-- the readable proof above would contradict the decision.
can-read-post-does-true :
  ∀ {w : World} {sid : SessionId} {acc : Account} {user : String}
    {pid : PostId} {po : Post} →
  ValidSession w sid acc user →
  World.post-at w pid ≡ just po →
  Post.author po ≡ user →
  Post.status po ≡ live →
  World.follows w user user ≡ true →
  does (can-read-post w sid pid) ≡ true
can-read-post-does-true {w} {sid} {acc} {user} {pid} {po} vs eqpo aauthor alive fself
  with can-read-post w sid pid
... | yes _ = refl
... | no ¬read = ⊥-elim (¬read (readable-po vs eqpo aauthor alive fself))

-- The collapse of `personal-pipeline` in the focused test's world shape: a
-- valid session, a self-follow, and every post in the world a live post by the
-- session user. Together with
-- `private-timeline-valid-session-result-is-pipeline` this is exactly what
-- `personal_timeline_self_follow_returns_take_of_newest_first` checks: the
-- result is `returned-timeline (take n (World.newest-first before))`.
--
-- Property test: personal_timeline_self_follow_returns_take_of_newest_first.
personal-pipeline-self-follow :
  ∀ {w : World} {sid : SessionId} {acc : Account} {user : String} {n : Nat} →
  ValidSession w sid acc user →
  World.follows w user user ≡ true →
  (∀ {pid : PostId} {post : Post} →
     World.post-at w pid ≡ just post →
     Post.author post ≡ user ∧ Post.status post ≡ live) →
  personal-pipeline w user sid n ≡ take n (World.newest-first w)
personal-pipeline-self-follow {w} {sid} {acc} {user} {n} vs fself hall =
  cong (take n)
       (trans (cong (filterᵇ (follows-post-author w user)) filter-collapse)
              filterᵇ-collapse)
  where
  filter-collapse :
    filter (can-read-post w sid) (World.newest-first w) ≡ World.newest-first w
  filter-collapse =
    filter-keeps-members (World.newest-first w)
      (λ pid pid∈ →
        let p , eq = World.only-valid-posts w pid∈
            author≡user , status≡live = hall eq
        in can-read-post-does-true {w = w} {sid = sid} {user = user} {pid = pid}
             vs eq author≡user status≡live fself)
  filterᵇ-collapse :
    filterᵇ (follows-post-author w user) (World.newest-first w)
      ≡ World.newest-first w
  filterᵇ-collapse =
    filterᵇ-keeps-members (World.newest-first w)
      (λ pid pid∈ →
        let p , eq = World.only-valid-posts w pid∈
            author≡user , _ = hall eq
        in follows-post-author-true {w = w} {user = user} {pid = pid}
             eq author≡user fself)

-- The `take n` boundary stages, pinned by the boundary property test
-- `personal_timeline_take_boundaries` (`tests/properties.rs`): `take 0` is
-- the empty timeline, and once `n` reaches the post count `take n` keeps the
-- whole newest-first list.

-- Taking at least `length xs` elements keeps the list.
take-of-length-or-more :
  ∀ {A : Set} {n : Nat} →
  ∀ (xs : List A) →
  length xs ≤ n →
  take n xs ≡ xs
take-of-length-or-more {n = zero} [] _ = refl
take-of-length-or-more {n = suc _} [] _ = refl
take-of-length-or-more {n = suc _} (x ∷ xs) h
  with take-of-length-or-more xs (≤-pred h)
... | ih = cong (x ∷_) ih

-- `n = 0`: `take 0` of the pipeline is empty — the empty timeline, no
-- `returned`-with-ids outcome.
--
-- Property test: personal_timeline_take_boundaries (the `n = 0` case).
personal-pipeline-take-zero :
  ∀ {w : World} {sid : SessionId} {acc : Account} {user : String} →
  ValidSession w sid acc user →
  World.follows w user user ≡ true →
  (∀ {pid : PostId} {post : Post} →
     World.post-at w pid ≡ just post →
     Post.author post ≡ user ∧ Post.status post ≡ live) →
  personal-pipeline w user sid zero ≡ []
personal-pipeline-take-zero {w} {sid} {acc} {user} vs fself hall =
  personal-pipeline-self-follow {n = zero} vs fself hall

-- `n ≥ length (World.newest-first w)`: `take n` keeps the whole newest-first
-- list — the full timeline of the session user's followed, live, readable
-- posts.
--
-- Property test: personal_timeline_take_boundaries (the `n > post count` case).
personal-pipeline-take-beyond :
  ∀ {w : World} {sid : SessionId} {acc : Account} {user : String} {n : Nat} →
  ValidSession w sid acc user →
  World.follows w user user ≡ true →
  (∀ {pid : PostId} {post : Post} →
     World.post-at w pid ≡ just post →
     Post.author post ≡ user ∧ Post.status post ≡ live) →
  length (World.newest-first w) ≤ n →
  personal-pipeline w user sid n ≡ World.newest-first w
personal-pipeline-take-beyond {w} {sid} {acc} {user} {n} vs fself hall hlen =
  trans (personal-pipeline-self-follow vs fself hall)
        (take-of-length-or-more (World.newest-first w) hlen)

--------------------------------------------------------------------------------
--  The timeline world fixture (`tests/properties.rs`)
--
--  The fixture generates a whole `World` in one value: a list of accounts with
--  default visibilities, `World.follows` rows over those names, posts with
--  unique ids, an active session for one of the accounts, and a take length
--  `n` sampled from `0` to `post_count + 2`. The lemmas below state what its
--  invariants buy: that the world it describes is a valid `World`, and that
--  both `take n` boundary stages of `Step.get-personal-timeline` are reached
--  — for an *arbitrary* valid session, not only the focused self-follow world
--  of `personal-pipeline-take-zero`/`personal-pipeline-take-beyond`.
--------------------------------------------------------------------------------

-- `active username ≢ unused`: the fixture's session is used, so the
-- `session-at sid ≢ unused` side of `World.only-used-sids` is dischargeable.
active≢unused : ∀ {username : String} → active username ≢ unused
active≢unused ()

-- The fixture's world is a valid `World` (`spec/Twitter.agda:63-107`): its
-- account usernames are distinct and its session's username is one of them, so
-- `World.account-at` is defined there and `World.only-valid-sessions` holds
-- for the fixture's session; its post ids are unique, so the derived
-- `World.newest-first` (`SELECT id FROM posts ORDER BY id DESC`) is
-- duplicate-free (`World.no-duplicate-posts`) and every entry of it is a
-- stored post (`World.only-valid-posts`); and it seeds no likes and no
-- replies, so the reply and like clauses hold with empty lists.
--
-- The premises are exactly the fixture's guarantees (distinct usernames and
-- unique ids, the session's account, the derived newest-first list, a stored
-- post for every generated id, no likes or replies); the conclusions are the
-- `World` clauses they discharge.
--
-- Property test: timeline_fixture_is_a_valid_world, and its unit-test instance
-- timeline_fixture_seeds_the_world_it_describes. Both check these very
-- clauses over the seeded schema, with the same local loaders the purity
-- properties use (`all_accounts`, `all_session_rows`, `newest_first`,
-- `all_follows`, `likes_of`, `replies_of`).
timeline-fixture-is-a-valid-world :
  ∀ {w : World} {user : String} {acc : Account} {sid : SessionId} {ids : List PostId} →
  World.account-at w user ≡ just acc →
  World.session-at w sid ≡ active user →
  World.newest-first w ≡ ids →
  uniq ids →
  (∀ {pid} → pid ∈ ids → ∃[ post ] World.post-at w pid ≡ just post) →
  (∀ {pid post} →
     World.post-at w pid ≡ just post →
     Post.likes post ≡ [] ∧ Post.replies post ≡ []) →
  (∃[ acc' ] World.account-at w user ≡ just acc')
    ∧ World.session-at w sid ≢ unused
    ∧ uniq (World.newest-first w)
    ∧ (∀ {pid} →
         pid ∈ World.newest-first w →
         ∃[ post ] World.post-at w pid ≡ just post)
    ∧ (∀ {pid post} →
         World.post-at w pid ≡ just post →
         uniq (Post.replies post) ∧ uniq (Post.likes post))
timeline-fixture-is-a-valid-world
  {w} {user} {acc} {sid} {ids} eqacc eqsid eqnf uids posts-at no-lr =
  (acc , eqacc) , session-used , uniq-newest-first , only-valid-posts , no-duplicates
  where
    -- `World.only-used-sids`: the fixture's session is not `unused`.
    session-used : World.session-at w sid ≢ unused
    session-used equ = active≢unused (trans (sym eqsid) equ)

    -- `World.no-duplicate-posts`: the derived newest-first is duplicate-free,
    -- because the fixture's ids are.
    uniq-newest-first : uniq (World.newest-first w)
    uniq-newest-first = subst uniq (sym eqnf) uids

    -- `World.only-valid-posts`: every listed id has a stored post.
    only-valid-posts :
      ∀ {pid} →
      pid ∈ World.newest-first w →
      ∃[ post ] World.post-at w pid ≡ just post
    only-valid-posts {pid} pid∈nf =
      let pst , eq = posts-at (subst (λ l → pid ∈ l) eqnf pid∈nf)
      in pst , eq

    -- `World.no-duplicate-replies` / `World.no-duplicate-likes`: the fixture
    -- stores no replies and no likes, and an empty list is duplicate-free.
    no-duplicates :
      ∀ {pid pst} →
      World.post-at w pid ≡ just pst →
      uniq (Post.replies pst) ∧ uniq (Post.likes pst)
    no-duplicates {pid} {pst} eq =
      let likes≡[] , replies≡[] = no-lr eq
      in (subst uniq (sym replies≡[]) tt , subst uniq (sym likes≡[]) tt)

-- The `n = 0` boundary stage of `Step.get-personal-timeline` for an arbitrary
-- valid session: `take zero` of the pipeline is empty, so the outcome is
-- `returned-timeline []` — the empty timeline — with no world change. This is
-- `personal-pipeline-take-zero` without the focused world's hypotheses (the
-- self-follow and "every post is the user's live post"), which is what the
-- timeline fixture's multi-account worlds need.
--
-- Property test: timeline_fixture_take_boundaries (the `n = 0` read),
-- personal_timeline_take_zero_returns_empty_timeline (dedicated `n = 0`), and
-- its unit-test instance timeline_fixture_take_boundaries_are_empty_then_full.
personal-timeline-take-zero-any-session :
  ∀ {w : World} {sid : SessionId} {acc : Account} {user : String} →
  ValidSession w sid acc user →
  Step w (read-personal-timeline sid zero) w (returned-timeline [])
personal-timeline-take-zero-any-session {w} {sid} {acc} {user} vs =
  get-personal-timeline {before = w} {n = zero} {sid = sid} {acc = acc} {user = user} vs

-- The `take`-beyond boundary stage for an arbitrary valid session: once `n`
-- reaches the number of posts the pipeline accepts, `take n` truncates nothing
-- and the outcome is `returned-timeline` of the whole filtered newest-first
-- list — the session user's timeline of every live post they follow.
-- Generalizes `personal-pipeline-take-beyond` (which additionally collapsed
-- the filters, for the focused self-follow world) to arbitrary worlds. The
-- timeline fixture samples `n = post_count + 2`, which is beyond every
-- possible length of the filtered list, so the premise always holds there.
--
-- Property test: timeline_fixture_take_boundaries (the `n = post_count + 2`
-- read, whose expected list is the untruncated pipeline), and its unit-test
-- instance timeline_fixture_take_boundaries_are_empty_then_full.
personal-timeline-take-beyond-any-session :
  ∀ {w : World} {sid : SessionId} {acc : Account} {user : String} {n : Nat} →
  ValidSession w sid acc user →
  length
    (filterᵇ (follows-post-author w user)
      (filter (can-read-post w sid) (World.newest-first w)))
    ≤ n →
  Step w (read-personal-timeline sid n) w
    (returned-timeline
      (filterᵇ (follows-post-author w user)
        (filter (can-read-post w sid) (World.newest-first w))))
personal-timeline-take-beyond-any-session {w} {sid} {acc} {user} {n} vs hlen =
  subst (Step w (read-personal-timeline sid n) w)
        (cong returned-timeline
          (take-of-length-or-more
            (filterᵇ (follows-post-author w user)
              (filter (can-read-post w sid) (World.newest-first w)))
            hlen))
        (get-personal-timeline {before = w} {n = n} {sid = sid} {acc = acc}
                               {user = user} vs)

--------------------------------------------------------------------------------
--  The length of the personal timeline: min(n, count)
--
--  `model_take_n_personal_timeline` (`tests/properties.rs`) is the pure model of
--  `Step.get-personal-timeline`'s result list (`spec/Twitter.agda:555-564`): it
--  orders the fixture's posts newest-first (`model_newest_first`), keeps the
--  readable posts (`model_can_read_post`, which already requires
--  `status == live`), keeps the posts whose author the session user follows
--  (`follows-post-author`), and truncates with `take n`. It returns exactly
--  `min(n, count)` entries, where `count` is the number of readable, live,
--  followed posts in the world. The lemmas below are the spec-side counterpart
--  of that property: the general `take`-length law, its instance on
--  `personal-pipeline`, and the `Step`-level outcome statement. The two `take`
--  boundary regimes are its special cases (`min 0 count = 0`, and
--  `count ≤ n ⇒ min n count = count`), which is what
--  `personal-pipeline-take-zero`/`personal-pipeline-take-beyond` and their
--  any-session counterparts pin.
--
--  Unit tests: model_take_n_personal_timeline_take_zero_returns_empty_list
--  (the `n = 0` regime),
--  model_take_n_personal_timeline_keep_whole_list_at_and_beyond_count (the
--  `count ≤ n` regime), and
--  model_take_n_personal_timeline_mixed_fixture_exact_ids (the exact ids at and
--  beyond the count, over a fixture exercising every filter branch).
--  Property tests: timeline_fixture_take_boundaries and
--  personal_timeline_take_zero_returns_empty_timeline (the boundary regimes
--  over generated worlds).
--
--  Property test: model_take_n_personal_timeline_length_is_min_n_count — the
--  QuickCheck property asserting the full law over generated fixtures: a
--  `TimelineWorldFixture` plus a non-negative `n`, `count` computed over the
--  fixture's readable/live/followed posts, and the result length `min(n,
--  count)` (the regime unit tests above pin its two boundary cases).
--------------------------------------------------------------------------------

-- The general law behind `min(n, count)`: `take n` of any list has exactly
-- `min(n, length xs)` elements. Induction on `n`, generalising the list, using
-- the defining clauses of `_⊓_` (`zero ⊓ y ≡ zero`, `suc x ⊓ zero ≡ zero`,
-- `suc x ⊓ suc y ≡ suc (x ⊓ y)`) and of `take`/`length`. No postulates.
length-take-min :
  ∀ {A : Set} (n : Nat) (xs : List A) →
  length (take n xs) ≡ n ⊓ length xs
length-take-min zero     xs       = refl
length-take-min (suc _)  []       = refl
length-take-min (suc n)  (x ∷ xs) = cong suc (length-take-min n xs)

-- `count`: the number of posts of `World.newest-first` that the two filter
-- stages of the personal-timeline pipeline keep — the posts readable by `sid`
-- (`can-read-post` decides `CanReadPost`, which requires the post to exist and
-- to be `live`) and whose author `user` follows (`follows-post-author` requires
-- the post to exist and the author to be followed). This is exactly the `count`
-- the property test computes over the fixture: `model_can_read_post` already
-- requires `status == live`, and the follow filter requires the author to be
-- followed.
personal-timeline-count : World → String → SessionId → Nat
personal-timeline-count w user sid =
  length
    (filterᵇ (follows-post-author w user)
      (filter (can-read-post w sid) (World.newest-first w)))

-- The pipeline length law — the direct counterpart of
-- `model_take_n_personal_timeline`: `personal-pipeline` is `take n` of the
-- filtered list (its definition above), so by `length-take-min` it holds
-- exactly `min(n, count)` entries — for every world, session, user, and `n`.
--
-- Property test: the QuickCheck property that generates a
-- `TimelineWorldFixture` and a non-negative `n`, computes `count` over the
-- fixture's readable/live/followed posts, and asserts
-- `model_take_n_personal_timeline` returns exactly `min(n, count)` entries.
personal-pipeline-length-min :
  ∀ {w : World} {user : String} {sid : SessionId} {n : Nat} →
  length (personal-pipeline w user sid n) ≡ n ⊓ personal-timeline-count w user sid
personal-pipeline-length-min {w} {user} {sid} {n} =
  length-take-min n
    (filterᵇ (follows-post-author w user)
      (filter (can-read-post w sid) (World.newest-first w)))

-- The `Step`-level outcome: every `returned-timeline` outcome of
-- `read-personal-timeline` carries exactly `min(n, count)` ids, for the
-- session's user. Inversion of `Step`: the only rule concluding with
-- `returned-timeline` for this command is `get-personal-timeline`
-- (`failed-access` concludes `expired` — `private-timeline-never-denied`),
-- whose pipeline term is `personal-pipeline before user sid n`; its length is
-- then `personal-pipeline-length-min`.
--
-- Property test: the length law is checked on the model by
-- model_take_n_personal_timeline_length_is_min_n_count, and the DB-backed
-- result is pinned to the pipeline — hence to that length — by
-- personal_timeline_matches_spec_pipeline.
personal-timeline-result-length-min :
  ∀ {before after : World} {sid : SessionId} {n : Nat} {xs : List PostId} →
  Step before (read-personal-timeline sid n) after (returned-timeline xs) →
  ∃[ user ]
    length xs ≡ n ⊓ personal-timeline-count before user sid
personal-timeline-result-length-min
  {before = before} {sid = sid} {n = n}
  (get-personal-timeline {user = user} _) =
  user , personal-pipeline-length-min {w = before} {user = user} {sid = sid} {n = n}

-- Both rules for `read-personal-timeline` step `before → before`: the
-- timeline read is pure — the query mutates no row, and the expired path
-- reads nothing else. Matches the read-only property test.
--
-- Property test: private_timeline_preserves_world.
private-timeline-preserves-world :
  ∀ {before after : World} {sid : SessionId} {n : Nat} {result : Result} →
  Step before (read-personal-timeline sid n) after result →
  after ≡ before
private-timeline-preserves-world (get-personal-timeline _) = refl
private-timeline-preserves-world (failed-access _)         = refl

-- `to-output (returned-timeline x) = timeline x` (Interface.agda:335): the
-- route's returned response is exactly the timeline response — the 200 JSON
-- body `{"timeline": [...]}` of `to-response (timeline xs)`
-- (Interface.agda:258-267), with the ids rendered by `show-tweets`
-- (Interface.agda:219-222: bare decimals, ", "-separated, no quotes). The
-- pipeline behind the ids is
-- `private-timeline-valid-session-result-is-pipeline`.
--
-- Property tests: private_timeline_returned_maps_to_timeline_json,
-- timeline_response_is_timeline_json.
private-timeline-returned-maps-to-timeline :
  ∀ {xs : List PostId} →
  route-response (returned-timeline xs) ≡ route-timeline xs
private-timeline-returned-maps-to-timeline = refl

-- `to-output expired = outdated-login-token` (Interface.agda:332), pinned
-- for this route: the expired response is the 401 JSON body of
-- `Step.failed-access` (Interface.agda:240-248), the outcome that writes
-- nothing (`private-timeline-preserves-world`), and it is distinct from the
-- returned-timeline response.
--
-- Property tests: private_timeline_expired_maps_to_session_expired,
-- timeline_expired_response_is_session_expired_json.
private-timeline-expired-maps-to-session-expired :
  route-response expired ≡ route-session-expired
private-timeline-expired-maps-to-session-expired = refl

--------------------------------------------------------------------------------
--  The ordering of the personal timeline: newest-first, a sublist of
--  `World.newest-first`
--
--  `model_take_n_personal_timeline` (`tests/properties.rs`) is the pure model
--  of `Step.get-personal-timeline`'s result list (`spec/Twitter.agda:555-564`):
--  `take n ∘ filterᵇ (follows-post-author before user) ∘ filter (can-read-post
--  before sid) ∘ World.newest-first`. The QuickCheck property
--  `model_take_n_personal_timeline_is_ordered_newest_first` asserts that the
--  entries it returns are ordered newest-first — the post timestamps along the
--  result are non-increasing — and the unit test
--  `model_take_n_personal_timeline_orders_the_result_newest_first` pins one
--  fixture instance of it.
--
--  The spec's `Post` (`spec/Twitter.agda:47-57`) carries no timestamp field:
--  creation order is the ascending post id (fresh, never-reused
--  `AUTOINCREMENT` ids), the fixture uses each post's `i64` id as its
--  timestamp (larger id = newer), and `World.newest-first`
--  (`spec/Twitter.agda:70`) is the derived `ORDER BY id DESC` list —
--  `chain-newest-first-reversed-creation-order` proves the prepend fold reads
--  as descending id. The spec-level statement of "ordered newest-first" is
--  therefore *sublist of `World.newest-first`*: the result keeps the
--  newest-first order and drops only the entries the filters reject.
--  `filter`, `filterᵇ`, and `take` all preserve sublists, and sublists are
--  transitive, so the whole pipeline does; the lemmas below prove it for
--  every world, session, user, and `n`, and the `Step`-level outcome carries
--  it to every `returned-timeline` of `read-personal-timeline`.
--------------------------------------------------------------------------------

-- The sublist predicate: `xs ⊑ ys` iff `xs` is a subsequence of `ys` — the
-- entries of `ys` in order, with some possibly dropped. The three clauses
-- build every subsequence by walking `ys`: `⊑-nil` starts (the empty
-- subsequence of any list), `⊑-cons` keeps a matching head, and `⊑-skip`
-- drops a head. A helper for the ordering lemmas below.
data _⊑_ {A : Set} : List A → List A → Set where
  ⊑-nil  : ∀ {ys : List A} → [] ⊑ ys
  ⊑-cons : ∀ {x : A} {xs ys : List A} → xs ⊑ ys → (x ∷ xs) ⊑ (x ∷ ys)
  ⊑-skip : ∀ {x : A} {xs : List A} {y : A} {ys : List A} →
    (x ∷ xs) ⊑ ys → (x ∷ xs) ⊑ (y ∷ ys)

-- Adding a head to the superset preserves sublists: `xs ⊑ ys` implies
-- `xs ⊑ (y ∷ ys)` — `⊑-skip` when `xs` is a cons, `⊑-nil` when it is empty.
-- A helper for `⊑-trans`'s `⊑-skip` case, where the first derivation's
-- result may be the empty list.
⊑-head :
  ∀ {A : Set} {y : A} {xs ys : List A} →
  xs ⊑ ys → xs ⊑ (y ∷ ys)
⊑-head {xs = []} _      = ⊑-nil
⊑-head {xs = x ∷ xs'} s = ⊑-skip s

-- Sublists are transitive. Induction on the second derivation, generalising
-- the first argument (`⊑-step`): in the `⊑-nil` case the first derivation
-- can only be `⊑-nil` (no constructor concludes with an empty second
-- argument other than `⊑-nil`), so the result is empty; in the `⊑-cons` case
-- the first derivation is inverted — `⊑-nil` gives the empty list, `⊑-cons`
-- and `⊑-skip` feed their recursive premise to the induction hypothesis, and
-- the head match (`⊑-cons`) or head skip (`⊑-skip`) re-builds the conclusion
-- (the constructor's own heads coincide, so the heads unify); in the
-- `⊑-skip` case the induction hypothesis applied to the first derivation
-- already yields the tail, and the skipped head is re-skipped (`⊑-head`). No
-- postulates.
⊑-trans :
  ∀ {A : Set} {xs ys zs : List A} →
  xs ⊑ ys → ys ⊑ zs → xs ⊑ zs
⊑-trans s1 s2 = ⊑-step s2 s1
  where
  ⊑-step :
    ∀ {A : Set} {ys zs : List A} →
    ys ⊑ zs → ∀ {xs : List A} → xs ⊑ ys → xs ⊑ zs
  ⊑-step ⊑-nil ⊑-nil = ⊑-nil
  ⊑-step (⊑-cons {h} {ys} {zs} ih) {xs} xs⊑ys
    with xs⊑ys
  ... | ⊑-nil = ⊑-nil
  ... | ⊑-cons {a} {xs'} {ys'} premise =
        ⊑-cons (⊑-step ih premise)
  ... | ⊑-skip {a} {xs'} {c} {ys'} premise =
        ⊑-skip (⊑-step ih premise)
  ⊑-step (⊑-skip {h} {ys} {c} {zs} ih) {xs} xs⊑ys =
    ⊑-head (⊑-step ih xs⊑ys)

-- `filter` preserves sublists: it drops the entries the predicate rejects and
-- keeps the rest in order (`spec/Twitter.agda:562` applies it to
-- `can-read-post`). The two branches mirror `filter-keeps-members`: the
-- predicate decides `does (P? x)`, the kept head is re-consed (`⊑-cons`), and
-- the dropped head is re-skipped (`⊑-head` — the filtered tail may be empty,
-- so `⊑-skip` alone does not suffice).
filter-sublist :
  ∀ {A : Set} {p : Level} {P : Pred A p} {P? : Decidable P} →
  ∀ (xs : List A) →
  filter P? xs ⊑ xs
filter-sublist [] = ⊑-nil
filter-sublist {A} {p} {P} {P?} (x ∷ xs)
  with does (P? x) in eq
... | true  = ⊑-cons (filter-sublist xs)
... | false = ⊑-head (filter-sublist xs)

-- `filterᵇ` preserves sublists, the same argument on the `Bool` predicate
-- (`spec/Twitter.agda:561` applies it to `follows-post-author`); mirrors
-- `filterᵇ-keeps-members` (and `⊑-head` re-skips the dropped head).
filterᵇ-sublist :
  ∀ {A : Set} {P : A → Bool} →
  ∀ (xs : List A) →
  filterᵇ P xs ⊑ xs
filterᵇ-sublist {A} {P} [] = ⊑-nil
filterᵇ-sublist {A} {P} (x ∷ xs)
  with P x in eq
... | true  = ⊑-cons (filterᵇ-sublist xs)
... | false = ⊑-head (filterᵇ-sublist xs)

-- `take` preserves sublists: it keeps a prefix of the list, in order
-- (`spec/Twitter.agda:560`).
take-sublist :
  ∀ {A : Set} →
  ∀ (n : Nat) (xs : List A) →
  take n xs ⊑ xs
take-sublist zero    _        = ⊑-nil
take-sublist (suc _) []       = ⊑-nil
take-sublist (suc n) (x ∷ xs) = ⊑-cons (take-sublist n xs)

-- The pipeline instance: `personal-pipeline`
-- (`spec/Twitter.agda:555-564`, `take n ∘ filterᵇ ∘ filter ∘
-- World.newest-first`) is a sublist of `World.newest-first` — `take` of two
-- order-preserving filters, glued by transitivity. This is the spec-level
-- counterpart of the ordering property: in the fixture and the Diesel query,
-- `World.newest-first` is the derived `ORDER BY id DESC` list and each post's
-- timestamp is its id, so a sublist of it is exactly a newest-first-ordered
-- result with non-increasing timestamps (strictly decreasing when the ids are
-- unique, `World.no-duplicate-posts`, `spec/Twitter.agda:106-107`).
--
-- Property test: model_take_n_personal_timeline_is_ordered_newest_first; unit
-- test: model_take_n_personal_timeline_orders_the_result_newest_first.
personal-pipeline-sublist :
  ∀ {w : World} {user : String} {sid : SessionId} {n : Nat} →
  personal-pipeline w user sid n ⊑ World.newest-first w
personal-pipeline-sublist {w} {user} {sid} {n} =
  ⊑-trans (take-sublist n _)
          (⊑-trans (filterᵇ-sublist _) (filter-sublist _))

-- The `Step`-level outcome: every `returned-timeline` of
-- `read-personal-timeline` carries a list that is a sublist of the
-- `World.newest-first` before — the reading session's newest-first timeline,
-- for the session's user. Inversion of `Step` as in
-- `personal-timeline-result-length-min`: the only rule concluding with
-- `returned-timeline` for this command is `get-personal-timeline`
-- (`private-timeline-never-denied`).
--
-- Property test: model_take_n_personal_timeline_is_ordered_newest_first (the
-- DB-backed reading is pinned to the pipeline — hence to this sublist — by
-- personal_timeline_matches_spec_pipeline).
personal-timeline-result-is-sublist :
  ∀ {before after : World} {sid : SessionId} {n : Nat} {xs : List PostId} →
  Step before (read-personal-timeline sid n) after (returned-timeline xs) →
  ∃[ user ] xs ⊑ World.newest-first before
personal-timeline-result-is-sublist
  (get-personal-timeline {user = user} _) =
  user , personal-pipeline-sublist

--------------------------------------------------------------------------------
--  The global timeline
--
--  The `Step` rules that conclude with `read-global-timeline` are
--  `get-private-global-timeline` (a valid session ⇒ the `can-read-post`
--  pipeline, spec/Twitter.agda:566-574), `get-public-global-timeline`
--  (anonymous ⇒ the `is-post-public` pipeline, lines 576-581), and
--  `failed-access` (no valid session ⇒ `expired`); both session rules step
--  `before → before`. The Rust counterpart is `src/posts.rs`
--  (`read_global_timeline`); the QuickCheck properties are
--  in `tests/properties.rs` (`global_timeline_private_matches_spec_pipeline`,
--  `global_timeline_public_matches_spec_pipeline`,
--  `global_timeline_preserves_world`).
--------------------------------------------------------------------------------

-- The spec pipeline of `Step.get-private-global-timeline`
-- (spec/Twitter.agda:566-574), as a named helper:
-- `take n ∘ filter (can-read-post w sid) ∘ World.newest-first`. Unlike the
-- personal timeline there is no `follows-post-author` filter: every live post
-- the session user can read is listed.
global-pipeline : World → SessionId → Nat → List PostId
global-pipeline w sid n =
  take n (filter (can-read-post w sid) (World.newest-first w))

-- With a `ValidSession` witness, the result of a sessioned
-- `read-global-timeline` is exactly `returned-timeline` of the spec pipeline:
-- inversion of `Step.get-private-global-timeline` (the rule's own
-- `ValidSession` witness is the conclusion's witness, and its pipeline term
-- is `global-pipeline` up to the definition of `_∘_`). The `failed-access`
-- branch is contradictory — its hypothesis rules out the witness.
--
-- Property test: global_timeline_private_matches_spec_pipeline.
global-timeline-valid-session-result-is-pipeline :
  ∀ {before after : World} {sid : SessionId} {n : Nat} {result : Result} →
  (∃[ acc ] ∃[ user ] ValidSession before sid acc user) →
  Step before (read-global-timeline (just sid) n) after result →
  ∃[ acc ] ∃[ user ]
    ( ValidSession before sid acc user
    ∧ result ≡ returned-timeline (global-pipeline before sid n) )
global-timeline-valid-session-result-is-pipeline
  (acc , user , vs)
  (get-private-global-timeline {acc = acc'} {user = user'} w) =
  acc' , user' , ( w , refl )
global-timeline-valid-session-result-is-pipeline
  {sid = sid}
  (acc , user , vs)
  (failed-access novalid) =
  ⊥-elim (novalid {sid} refl (acc , user , vs))

-- An anonymous `read-global-timeline` that concludes `returned-timeline`
-- returns exactly `Step.get-public-global-timeline`'s pipeline:
-- `take n ∘ filter (is-post-public w) ∘ World.newest-first` — the live
-- `everyone`-visible posts, newest-first, truncated to `n`
-- (spec/Twitter.agda:576-581). The theorem is conditional on a
-- `returned-timeline` outcome because `failed-access` is vacuously
-- applicable to the anonymous command (`extract-sid` is `nothing`, never
-- `just sid`), so a `Step` derivation could also conclude `expired`; that
-- branch cannot match the `returned-timeline xs` pattern here.
--
-- Property test: global_timeline_public_matches_spec_pipeline (the same
-- conditional claim: the `returned-timeline` ids are the pipeline, and the
-- vacuous `expired` branch is not pinned).
global-timeline-anonymous-returned-is-pipeline :
  ∀ {before after : World} {n : Nat} {xs : List PostId} →
  Step before (read-global-timeline nothing n) after (returned-timeline xs) →
  xs ≡ take n (filter (is-post-public before) (World.newest-first before))
global-timeline-anonymous-returned-is-pipeline
  (get-public-global-timeline) = refl

-- Every `Step` rule for `read-global-timeline` steps `before → before`: the
-- global-timeline read is pure — the anonymous and sessioned reads conclude
-- with `before` in their rules, and `failed-access` writes nothing.
--
-- Property test: global_timeline_preserves_world.
global-timeline-preserves-world :
  ∀ {before after : World} {msid : Maybe SessionId} {n : Nat} {result : Result} →
  Step before (read-global-timeline msid n) after result →
  after ≡ before
global-timeline-preserves-world (get-private-global-timeline _) = refl
global-timeline-preserves-world (get-public-global-timeline)  = refl
global-timeline-preserves-world (failed-access _)               = refl

--------------------------------------------------------------------------------
--  Wire layer of `POST /api/login` (spec/Interface.agda) — RED until
--  implemented
--
--  The `login` action (`Interface.agda:45`; `to-request`, lines 181-190) posts
--  the `username ∷ passwd ∷ []` body to `POST /api/login` and runs
--  `authenticate` (`from-input`, line 348). Its outcomes are
--  `issued-session sid` → `session-token` (200
--  `{"session_token": "<id>"}`, `to-response`, lines 269-278) and
--  `login-failed` → 401 `{"error": "login_failed"}` (lines 278-287, via
--  `to-output`, line 333). The route and the `authenticate` backend are not
--  implemented yet (`src/main.rs` mounts only `post_tweet` and
--  `private_timeline`); the proofs below pin the response mapping the
--  implementation phase's tests will check. No test covers this `forall` yet
--  — neither a QuickCheck property (there is no Rust `authenticate` to call)
--  nor a network test (the route is unmounted, so any request to it is a 404
--  from the router, not a spec outcome). Both land with the signup/login
--  implementation task.
--------------------------------------------------------------------------------

-- The `Step` rules that mention `authenticate` are `login` (valid credentials
-- ⇒ `issued-session sid`), `failed-login-1` (no account ⇒ `login-failed`),
-- and `failed-login-2` (wrong password ⇒ `login-failed`). `failed-access` is
-- vacuously applicable — `extract-sid (authenticate _ _) ≡ nothing`
-- (spec/Twitter.agda:197), so its hypothesis holds for any world — but it
-- concludes `expired`, which neither outcome lemma below covers, so both are
-- stated conditionally on the outcome (the same vacuous-branch situation as
-- `global-timeline-anonymous-returned-is-pipeline` above).
--
-- Tests: none yet — see the note on the section header above.

-- An `issued-session` outcome of `authenticate` can only come from
-- `Step.login`: the account exists, the password matches, and the issued
-- session id was `unused` before the step.
--
-- Tests: none yet — the login route is unmounted (see the note on the
-- section header above).
authenticate-issued-session-comes-from-login :
  ∀ {before after : World} {username passwd : String} {sid : SessionId} →
  Step before (authenticate username passwd) after (issued-session sid) →
  ∃[ user ]
    ( World.session-at before sid      ≡ unused
    ∧ World.account-at before username ≡ just user
    ∧ Account.password user            ≡ passwd )
authenticate-issued-session-comes-from-login
  (login sunused _ acct pw _ _) =
  _ , ( sunused , acct , pw )

-- A `login-failed` outcome of `authenticate` can only come from
-- `Step.failed-login-1` (no account) or `Step.failed-login-2` (the account's
-- password differs): `Step.login` never concludes `login-failed`.
--
-- Tests: none yet — the login route is unmounted (see the note on the
-- section header above).
authenticate-login-failed-comes-from-failed-login :
  ∀ {before : World} {username passwd : String} →
  Step before (authenticate username passwd) before login-failed →
  World.account-at before username ≡ nothing ⊎
    (∃[ user ]
      ( World.account-at before username ≡ just user
      ∧ Account.password user            ≢ passwd ))
authenticate-login-failed-comes-from-failed-login (failed-login-1 noacct) =
  inj₁ noacct
authenticate-login-failed-comes-from-failed-login (failed-login-2 acct neq) =
  inj₂ (_ , acct , neq)

-- `to-output (issued-session x) = session-token x` (`Interface.agda:334`):
-- the route's success response is exactly the session-token response — the
-- 200 JSON body `{"session_token": "<id>"}` of `to-response (session-token
-- (token tk))` (`Interface.agda:269-278`), the outcome `Step.login`
-- concludes with (`authenticate-issued-session-comes-from-login`).
--
-- Tests: none yet — the login route is unmounted (see the note on the
-- section header above).
login-issued-session-maps-to-session-token :
  ∀ {sid : SessionId} →
  route-response (issued-session sid) ≡ route-session-token sid
login-issued-session-maps-to-session-token = refl

-- `to-output login-failed = login-error` (`Interface.agda:333`): the route's
-- failure response is exactly the login-error response — the 401 JSON body
-- `{"error": "login_failed"}` of `to-response login-error`
-- (`Interface.agda:278-287`), the outcome `Step.failed-login-1`/
-- `failed-login-2` conclude with
-- (`authenticate-login-failed-comes-from-failed-login`), and it is distinct from the
-- session-token response (the route never reports a failed login as an
-- issued session).
--
-- Tests: none yet — the login route is unmounted (see the note on the
-- section header above).
login-failed-maps-to-login-error :
  route-response login-failed ≡ route-login-failed
login-failed-maps-to-login-error = refl

--------------------------------------------------------------------------------
--  Reading a single post: Step.read-post (get-tweet)
--
--  The `get-tweet` action of `spec/Interface.agda` (`from-input (get-tweet
--  msid twt) = read-post msid twt`, lines 343-344) steps via the five
--  `read-post` rules of `spec/Twitter.agda:516-553`: `cant-read-post-public`
--  (absent post ⇒ `denied`), `cant-read-post-private` (`followers-only` by an
--  unfollowed author ⇒ `denied`), `cant-read-post-private-deleted` (`deleted`
--  ⇒ `denied`), `read-post-logged-in` (`CanReadPost` ⇒ `returned-post`), and
--  `read-post-anonymously` (anonymous live `everyone` post ⇒ `return-post`,
--  which `spec/Twitter.agda:360-362` collapses to `returned-post`).
--
--  The production function `posts::read_post` (and its `PostReadOutcome`) is
--  implemented: its property tests below check it against the spec and pass.
--  The lemmas pin the spec semantics they check.
--------------------------------------------------------------------------------

-- The readability decision procedure `can-read-post` (`spec/Twitter.agda:283-338`)
-- is *sound*: whenever it decides `yes` (`does … ≡ true`) the post really is
-- readable. This is the half of the decision's correctness that the timeline
-- `filter (can-read-post …)` stages and the `read-post` `Denied` branch rely
-- on: a `yes` decision is a `CanReadPost` witness, never a false positive.
--
-- Property test: read_post_matches_spec_can_read_post (the `Denied`
-- direction — `posts::read_post` against the pure DB-free model
-- `model_can_read_post`, which mirrors the decision clause by clause).
can-read-post-sound :
  ∀ {w : World} {sid : SessionId} {pid : PostId} →
  does (can-read-post w sid pid) ≡ true →
  CanReadPost w sid pid
can-read-post-sound {w} {sid} {pid} eq
  with can-read-post w sid pid
... | yes prf   = prf
... | no ¬read  = ⊥-elim (false≢true eq)

-- …and *complete*: every readable post is decided `yes`. Together with
-- `can-read-post-sound` this is exactly `can-read-post w sid pid` ⟷
-- `CanReadPost w sid pid`, i.e. the decision decides readability — which is
-- what makes the timeline filters and the `read-post` outcome lemmas sound,
-- and what justifies the Rust model `model_can_read_post` the property tests
-- compare `posts::read_post` against.
--
-- Property test: read_post_matches_spec_can_read_post (the `Returned`
-- direction).
can-read-post-complete :
  ∀ {w : World} {sid : SessionId} {pid : PostId} →
  CanReadPost w sid pid →
  does (can-read-post w sid pid) ≡ true
can-read-post-complete {w} {sid} {pid} crp
  with can-read-post w sid pid
... | yes _  = refl
... | no ¬crp = ⊥-elim (¬crp crp)

-- `followers-only ≢ everyone`: the two `Visibility` constructors are distinct,
-- so the `post-is-public` branch of the readability lemma below is
-- contradictory.
followers-only≢everyone : followers-only ≢ everyone
followers-only≢everyone ()

-- `live ≢ deleted`: the two `PostStatus` constructors are distinct, so a
-- `deleted` post can never satisfy the `Post.status post ≡ live` field of
-- either `CanReadPost` constructor.
live≢deleted : live ≢ deleted
live≢deleted ()

-- The decision's leading `can-have-valid-session` branch
-- (`spec/Twitter.agda:288-293`): with no valid session for `sid`, nothing is
-- readable — both `CanReadPost` constructors require a `ValidSession` witness,
-- so the `no` branch of the decision is justified. This is the one clause the
-- pure model `model_can_read_post` cannot express (it takes the already-resolved
-- session user); the DB-backed `posts::read_post` takes the session id, and its
-- `PostReadOutcome::Expired` branch covers it.
--
-- Property test: read_post_matches_spec_can_read_post (an expired session must
-- never return a post).
not-can-read-post-invalid-session :
  ∀ {w : World} {sid : SessionId} {pid : PostId} →
  (∀ {acc user} → ValidSession w sid acc user → ⊥) →
  ¬ CanReadPost w sid pid
not-can-read-post-invalid-session ¬vs crp
  with crp
... | post-is-private vs _ _ _ _ = ¬vs vs
... | post-is-public  vs _ _ _  = ¬vs vs

-- The first branch of the decision `can-read-post` (`spec/Twitter.agda:295-299`):
-- a post id with no post is not readable — both `CanReadPost` constructors need
-- a `World.post-at w pid ≡ just post` witness, contradicting the absence.
--
-- Property/unit test: model_can_read_post_covers_every_spec_branch (the
-- missing-post assertions).
not-can-read-post-missing :
  ∀ {w : World} {sid : SessionId} {pid : PostId} →
  World.post-at w pid ≡ nothing →
  ¬ CanReadPost w sid pid
not-can-read-post-missing {w} {sid} {pid} eqp crp
  with crp
... | post-is-private _ r _ _ _ = ⊥-elim (nothing≢just (trans (sym eqp) r))
... | post-is-public  _ r _ _  = ⊥-elim (nothing≢just (trans (sym eqp) r))

-- The second branch of the decision (`spec/Twitter.agda:300-313`): a `deleted`
-- post is not readable, whatever its visibility — the `live` status field of
-- both `CanReadPost` constructors is refuted by `live≢deleted`. This is the
-- clause the model checks *before* the visibility, so a deleted
-- `followers-only` post stays unreadable even for a follower.
--
-- Property/unit test: model_can_read_post_covers_every_spec_branch (the
-- deleted-post assertions).
not-can-read-post-deleted :
  ∀ {w : World} {sid : SessionId} {pid : PostId} {po : Post} →
  World.post-at w pid ≡ just po →
  Post.status po ≡ deleted →
  ¬ CanReadPost w sid pid
not-can-read-post-deleted {w} {sid} {pid} {po} eqpo eqdel crp
  with crp
... | post-is-private _ r _ st _ =
    live≢deleted
      (trans (sym (subst (λ p → Post.status p ≡ live)
                         (just-injective (trans (sym r) eqpo)) st))
             eqdel)
... | post-is-public _ r _ st =
    live≢deleted
      (trans (sym (subst (λ p → Post.status p ≡ live)
                         (just-injective (trans (sym r) eqpo)) st))
             eqdel)

-- The `yes $ post-is-public` branch of the decision (`spec/Twitter.agda:314-315`):
-- a live `everyone` post is readable by the session user, followed or not — the
-- `post-is-public` witness carries no follow condition.
--
-- Property/unit test: model_can_read_post_covers_every_spec_branch (the
-- `everyone` assertions).
can-read-post-everyone-live :
  ∀ {w : World} {sid : SessionId} {acc : Account} {user : String}
    {pid : PostId} {po : Post} →
  ValidSession w sid acc user →
  World.post-at w pid ≡ just po →
  Post.visibility po ≡ everyone →
  Post.status po ≡ live →
  CanReadPost w sid pid
can-read-post-everyone-live vs eqpo eqvis eqst = post-is-public vs eqpo eqvis eqst

-- The `yes $ post-is-private` branch of the decision
-- (`spec/Twitter.agda:316-340`): a live `followers-only` post by an author the
-- session user follows *is* readable.
--
-- Property/unit test: model_can_read_post_covers_every_spec_branch (the
-- followed `followers-only` assertion).
can-read-post-followers-only-followed :
  ∀ {w : World} {sid : SessionId} {acc : Account} {user : String}
    {pid : PostId} {po : Post} →
  ValidSession w sid acc user →
  World.post-at w pid ≡ just po →
  Post.visibility po ≡ followers-only →
  Post.status po ≡ live →
  World.follows w user (Post.author po) ≡ true →
  CanReadPost w sid pid
can-read-post-followers-only-followed vs eqpo eqvis eqst eqf =
  post-is-private vs eqpo eqvis eqst eqf

-- A `followers-only` post by an author the session user does not follow is not
-- readable: `post-is-private` would need `World.follows w user (Post.author
-- post) ≡ true` (contradicting the hypothesis, after identifying the session
-- user via `ValidSession.session-unchanged` + `active-injective` and the post
-- via `World.post-at` + `just-injective`), and `post-is-public` would need
-- `everyone` visibility (contradicting `followers-only`). This is the
-- readability failure behind `Step.cant-read-post-private`.
--
-- Property test: read_post_denied_for_unfollowed_followers_only (and its unit
-- instance).
not-can-read-post-unfollowed-followers-only :
  ∀ {w : World} {sid : SessionId} {acc : Account} {user : String}
    {pid : PostId} {po : Post} →
  ValidSession w sid acc user →
  World.post-at w pid ≡ just po →
  Post.visibility po ≡ followers-only →
  World.follows w user (Post.author po) ≡ false →
  ¬ CanReadPost w sid pid
not-can-read-post-unfollowed-followers-only
  {w = w} {sid = sid} {user = user} {pid = pid} {po = po}
  vs eqpo eqvis eqnf crp
  with crp
... | post-is-private {user = usr} {post = pst} vs' r _ _ f =
    false≢true
      (trans (sym eqnf)
        (trans
          (sym
            (trans
              (cong (λ u → World.follows w u (Post.author pst))
                    (active-injective
                      (trans (sym (ValidSession.session-unchanged vs'))
                             (ValidSession.session-unchanged vs))))
              (cong (λ p → World.follows w user (Post.author p))
                    (just-injective (trans (sym r) eqpo)))))
          f))
... | post-is-public {post = pst} _ r v _ =
    followers-only≢everyone
      (trans
        (trans (sym eqvis)
               (cong Post.visibility
                     (sym (just-injective (trans (sym r) eqpo)))))
        v)

-- The focused `Denied` outcome the fixture's follows drive: a valid session
-- reading a `followers-only` post by an author it does not follow concludes
-- `denied` (`Step.cant-read-post-private`, `spec/Twitter.agda:522-529`). This
-- is exactly the outcome `read_post` must produce for such a post.
--
-- Property test: read_post_denied_for_unfollowed_followers_only (and its unit
-- instance read_post_denied_for_unfollowed_followers_only_instance).
read-post-denied-unfollowed-followers-only :
  ∀ {before : World} {pid : PostId} {sid : SessionId}
    {acc : Account} {user : String} {post : Post} →
  ValidSession before sid acc user →
  World.post-at before pid ≡ just post →
  Post.visibility post ≡ followers-only →
  World.follows before user (Post.author post) ≡ false →
  Step before (read-post (just sid) pid) before denied
read-post-denied-unfollowed-followers-only vs eqpo eqvis eqnf =
  cant-read-post-private vs eqpo eqvis refl eqnf

--------------------------------------------------------------------------------
--  Follow/unfollow with an invalid session: no success, denial only
--
--  `Step.follow-user` (spec/Twitter.agda:653-662) and `Step.unfollow-user`
--  (spec/Twitter.agda:664-673) are the only `Step` rules that conclude with
--  `success` for the `follow`/`unfollow` commands, and both take
--  `ValidSession before sid acc follower` as their first hypothesis
--  (spec/Twitter.agda:145-154). Inversion of `Step` therefore shows that an
--  invalid session rules out a successful follow/unfollow outright: any such
--  derivation would exhibit a `follower` with `World.session-at before sid ≡
--  active follower`, contradicting the hypothesis. The request can only be
--  denied — and the denial is `Step.failed-access` (spec/Twitter.agda:462-466):
--  `extract-sid (follow sid followee) ≡ just sid` and
--  `extract-sid (unfollow sid followee) ≡ just sid`
--  (spec/Twitter.agda:200-201), so with no valid session for `sid` the rule
--  applies and concludes `before → before` with result `expired`: the world is
--  unchanged and nothing is written. There is no `denied` rule for these
--  commands — as the session-validation section above notes,
--  session-validation failures are always `expired`, never `denied` (every
--  `denied` rule in the spec presupposes `ValidSession`). The spec-level
--  counterparts are `FailedFollowDoesNothing` / `FailedUnfollowDoesNothing`
--  (spec/Proofs.agda:119-129, proved at spec/Proofs.agda:935-943).
--
--  The hypothesis quantifies over every `follower` because the `follower` of a
--  derivation is existential — it is the rule's own implicit argument, the
--  session's user — so "the session is invalid for the requester" is exactly
--  `∀ {follower} → World.session-at before sid ≢ active follower`. That holds
--  for `unused` (unissued) and `revoked` (logged-out / timed-out) sessions by
--  constructor disjointness, and is unsatisfiable for an `active` session; in
--  a valid `World` (`World.only-valid-sessions`, spec/Twitter.agda:82-85) it
--  is equivalent to having no `ValidSession` witness for `sid`, the `no` branch
--  of `can-have-valid-session`.
--
--  In the Rust backend an invalid sid resolves to
--  `SessionOutcome::Expired` (`src/sessions.rs`), and the follow/unfollow
--  command — not implemented yet; `src/` implements neither (todo.md:8) — must
--  map it to a denial that writes no `follows` row.
--
--  Tests: none yet — there is no Rust `follow`/`unfollow` implementation to
--  exercise; the matching QuickCheck properties (invalid session ⇒ no
--  `success` outcome, world unchanged) land with that implementation task.
--------------------------------------------------------------------------------

-- Inversion of `Step.follow-user` (spec/Twitter.agda:653-662): the rule's
-- first hypothesis is a `ValidSession` witness whose
-- `ValidSession.session-unchanged` field says `World.session-at before sid ≡
-- active follower` for the derivation's own `follower` — refuting the
-- hypothesis. `follow-user` is the only `Step` rule concluding with
-- `success` for the `follow` command (`failed-access` concludes `expired`;
-- every other rule carries a different command), so this single case is the
-- whole inversion.
follow-invalid-session-no-success :
  ∀ {before after : World} {sid : SessionId} {followee : String} →
  (∀ {follower : String} → World.session-at before sid ≢ active follower) →
  ¬ Step before (follow sid followee) after success
follow-invalid-session-no-success ¬active
  (follow-user {follower = follower} vs _ _ _ _ _) =
  ¬active (ValidSession.session-unchanged vs)

-- The unfollow counterpart: `unfollow-user` (spec/Twitter.agda:664-673) is the
-- only `Step` rule concluding with `success` for the `unfollow` command, and
-- its first hypothesis is the same `ValidSession` witness.
unfollow-invalid-session-no-success :
  ∀ {before after : World} {sid : SessionId} {followee : String} →
  (∀ {follower : String} → World.session-at before sid ≢ active follower) →
  ¬ Step before (unfollow sid followee) after success
unfollow-invalid-session-no-success ¬active
  (unfollow-user {follower = follower} vs _ _ _ _ _) =
  ¬active (ValidSession.session-unchanged vs)

-- The precise content of "the request can only be denied": with an invalid
-- session, every derivation of the follow step concludes `expired` with the
-- world unchanged. The inversion has two cases — `follow-user`, refuted by
-- `follow-invalid-session-no-success`, and `failed-access`
-- (spec/Twitter.agda:462-466), which concludes `Step before cmd before
-- expired` definitionally. This is the backend's contract for an
-- invalid-session follow: resolve to `Expired`, write no `follows` row.
follow-invalid-session-outcome :
  ∀ {before after : World} {sid : SessionId} {followee : String} {result : Result} →
  (∀ {follower : String} → World.session-at before sid ≢ active follower) →
  Step before (follow sid followee) after result →
  after ≡ before ∧ result ≡ expired
follow-invalid-session-outcome ¬active
  (follow-user {follower = follower} vs _ _ _ _ _) =
  ⊥-elim (¬active (ValidSession.session-unchanged vs))
follow-invalid-session-outcome ¬active (failed-access _) = refl , refl

-- The unfollow counterpart of the outcome lemma: `unfollow-user` is refuted,
-- `failed-access` is the only surviving case, and it leaves the world
-- unchanged with result `expired`.
unfollow-invalid-session-outcome :
  ∀ {before after : World} {sid : SessionId} {followee : String} {result : Result} →
  (∀ {follower : String} → World.session-at before sid ≢ active follower) →
  Step before (unfollow sid followee) after result →
  after ≡ before ∧ result ≡ expired
unfollow-invalid-session-outcome ¬active
  (unfollow-user {follower = follower} vs _ _ _ _ _) =
  ⊥-elim (¬active (ValidSession.session-unchanged vs))
unfollow-invalid-session-outcome ¬active (failed-access _) = refl , refl

--------------------------------------------------------------------------------
--  Logout: Step.logout (spec/Twitter.agda:675-687)
--
--  `Step.logout` is the only `Step` rule that turns `revoke-token sid` into
--  `success`: `World.session-at before sid ≡ active user` becomes
--  `World.session-at after sid ≡ revoked`, and the unchanged-clause (lines
--  680-686) leaves every other sid's `session-at`, every `account-at`, every
--  `post-at`, the whole `follows` relation, and `World.newest-first`
--  untouched. A `revoke-token sid` whose session is not valid steps via
--  `failed-access` (lines 462-466): `expired` with the world unchanged —
--  session-validation failures are always `expired`, never `denied` (every
--  `denied` rule in the spec presupposes `ValidSession`).
--
--  In the Rust backend revocation is a `sessions.status` flip
--  (`active → revoked`): the `sessions` table's CHECK constraint
--  `status IN ('active', 'revoked')` is the storage mechanism for the two
--  stored `SessionStatus` constructors, and revoked ids are never reused
--  (`AUTOINCREMENT`, `src/schema.rs`). The production function does not
--  exist yet — `src/sessions.rs` implements only `resolve_session` — so the
--  stub `sessions::revoke_session` and its tests are red until the logout
--  implementation task; the spec-level existence proof is
--  `revoke-token-exists` (spec/Proofs.agda:1166-1204), which builds the
--  `after` world with `add-session-at session-at sid revoked` and applies
--  exactly this rule.
--
--  The lemmas below are postulate-free inversions/projections of the
--  `logout` constructor plus the existing session lemmas; none of them
--  needs a new axiom, and none of them mentions anything outside the spec.
--------------------------------------------------------------------------------

-- Constructor disjointness of `SessionStatus` (spec/Twitter.agda:58-61):
-- `revoked ≢ active user`. The same lemma lives in spec/Proofs.agda:157
-- (`revoked≢active`), but that module is not imported here; the proof is
-- the empty pattern match on the two distinct constructors.
revoked≢active : ∀ {user : String} → revoked ≢ active user
revoked≢active ()

-- Flip an inequality: needed to instantiate the logout unchanged-clause
-- (which requires `sid ≢ other-sid`) with a hypothesis of the form
-- `other-sid ≢ sid`. Helper for `logout-preserves-other-sessions` below;
-- mentions nothing from the spec on its own.
≢-sym : ∀ {A : Set} {a b : A} → a ≢ b → b ≢ a
≢-sym f e = f (sym e)

-- The forward direction — the rule itself, applied to its hypotheses: the
-- three premises of `Step.logout` (spec/Twitter.agda:675-687) — `session-at
-- before sid ≡ active user`, `session-at after sid ≡ revoked`, and the
-- unchanged-clause for every other sid — directly construct
-- `Step before (revoke-token sid) after success`. The constructor's
-- implicit `user` is determined by the first hypothesis. This is exactly
-- what `spec/Proofs.agda`'s `revoke-token-exists` (lines 1166-1204)
-- discharges for a concretely built `after` world; here the premises are
-- arbitrary.
--
-- Property test: logout_revokes_only_the_given_session_preserves_rest_of_world
-- (the target session flips to `revoked`; the step succeeds — the flip is
-- the observable outcome of the `success` rule).
logout-derives-success :
  ∀ {before after : World} {sid : SessionId} {user : String} →
  World.session-at before sid ≡ active user →
  World.session-at after sid  ≡ revoked →
  (∀ {other-sid} →
    sid ≢ other-sid →
    World.session-at before other-sid ≡ World.session-at after other-sid
    ∧ World.account-at before         ≡ World.account-at after
    ∧ World.post-at before            ≡ World.post-at after
    ∧ World.follows before            ≡ World.follows after
    ∧ World.newest-first before       ≡ World.newest-first after) →
  Step before (revoke-token sid) after success
logout-derives-success p q unchanged = logout p q unchanged

-- Inversion of `Step` for `revoke-token`: the only rule concluding `success`
-- for this command is `logout` (`failed-access` concludes `expired`; every
-- other rule carries a different command), so any successful derivation
-- exhibits the rule's three premises — in particular the session's user,
-- which is the derivation's own implicit argument.
--
-- Property test: logout_revokes_only_the_given_session_preserves_rest_of_world
-- (the premises are exactly what the DB-backed check observes: the target
-- was `active`, becomes `revoked`, and nothing else changed).
logout-success-comes-from-logout :
  ∀ {before after : World} {sid : SessionId} →
  Step before (revoke-token sid) after success →
  ∃[ user ]
    ( World.session-at before sid ≡ active user
    ∧ World.session-at after sid  ≡ revoked
    ∧ (∀ {other-sid} →
        sid ≢ other-sid →
        World.session-at before other-sid ≡ World.session-at after other-sid
        ∧ World.account-at before         ≡ World.account-at after
        ∧ World.post-at before            ≡ World.post-at after
        ∧ World.follows before            ≡ World.follows after
        ∧ World.newest-first before       ≡ World.newest-first after) )
logout-success-comes-from-logout (logout {user = user} p q unchanged) =
  user , (p , (q , unchanged))

-- The unchanged-clause of `Step.logout` (spec/Twitter.agda:680-686),
-- projected out — the logout counterpart of
-- `publish-without-parent-preserves-rest-of-world` and
-- `reply-preserves-rest-of-world`: besides flipping `sid` to `revoked`, a
-- successful logout touches nothing else — every other sid's `session-at`,
-- every `account-at`, every `post-at`, every `follows` entry, and
-- `newest-first` are equal before and after. Pure inversion of the
-- constructor's last argument.
--
-- Property test: logout_revokes_only_the_given_session_preserves_rest_of_world
-- (every component the clause quantifies over is compared before/after via
-- `world_view`).
logout-preserves-rest-of-world :
  ∀ {before after : World} {sid : SessionId} →
  Step before (revoke-token sid) after success →
  (∀ {other-sid} →
    sid ≢ other-sid →
    World.session-at before other-sid ≡ World.session-at after other-sid
    ∧ World.account-at before         ≡ World.account-at after
    ∧ World.post-at before            ≡ World.post-at after
    ∧ World.follows before            ≡ World.follows after
    ∧ World.newest-first before       ≡ World.newest-first after)
logout-preserves-rest-of-world (logout _ _ unchanged) = unchanged

-- The two outcomes of `revoke-token sid`: `success` (the `logout` rule —
-- the world changed at `sid`), or `expired` with the world unchanged
-- (`failed-access`, lines 462-466 — an invalid session writes nothing).
-- There is no `denied` rule for this command: every `denied` rule in the
-- spec presupposes `ValidSession`. This is the backend contract for the
-- logout route: a valid session is revoked (`success`), an invalid one
-- resolves to `SessionOutcome::Expired` and leaves the stored world
-- untouched.
--
-- Property test: logout_invalid_sid_is_expired_and_preserves_world (the
-- `expired` disjunct over generated invalid sids — revoked, active without
-- an account, or unused — the world is byte-identical before/after and the
-- sid still resolves `Expired`).
logout-result-is-success-or-expired :
  ∀ {before after : World} {sid : SessionId} {result : Result} →
  Step before (revoke-token sid) after result →
  result ≡ success ⊎ (after ≡ before ∧ result ≡ expired)
logout-result-is-success-or-expired (logout _ _ _)    = inj₁ refl
logout-result-is-success-or-expired (failed-access _) = inj₂ (refl , refl)

-- Other sessions survive the logout: a session `other-sid ≢ sid` that is
-- valid before is still valid after. The unchanged-clause instantiated at
-- `other-sid` (via `≢-sym`) preserves `session-at` (`ValidSession.
-- session-unchanged` transports through it) and `account-at` (congruence on
-- the function equality transports `ValidSession.account-unchanged`); the
-- witness is re-packaged with `valid-session`. Contrast `sid`, which the
-- rule turns into `revoked` and which loses its witness
-- (`logout-revokes-the-session` below).
--
-- Property test: logout_preserves_other_valid_sessions (every other session
-- row that resolves `Active` before still resolves `Active` after).
logout-preserves-other-sessions :
  ∀ {before after : World} {sid other-sid : SessionId}
    {acc : Account} {user : String} →
  Step before (revoke-token sid) after success →
  other-sid ≢ sid →
  ValidSession before other-sid acc user →
  ValidSession after other-sid acc user
logout-preserves-other-sessions {user = user}
  (logout _ _ unchanged) ne vs =
  valid-session
    (trans (sym (proj₁ (unchanged (≢-sym ne))))
           (ValidSession.session-unchanged vs))
    (trans (sym (cong (λ w → w user) (proj₁ (proj₂ (unchanged (≢-sym ne))))))
           (ValidSession.account-unchanged vs))

-- The revoked session's user had an account before the step: the first
-- hypothesis of `Step.logout` is `session-at before sid ≡ active user`, and
-- `World.only-valid-sessions` (spec/Twitter.agda:82-85) demands an account
-- for every active session. The schema deliberately has no FK on
-- `sessions.username` (the guarantee is behavioral), so this is the
-- invariant the stored world must satisfy for the logout route to be well
-- defined.
--
-- Property test: logout_revoked_session_resolves_expired (the pre-state of
-- the test: the target session resolves `Active` — its username has an
-- account — exactly because the generator draws session usernames from the
-- account alphabet, the DB-side of `World.only-valid-sessions`).
logout-session-belongs-to-account :
  ∀ {before after : World} {sid : SessionId} →
  Step before (revoke-token sid) after success →
  ∃[ user ] ∃[ acc ] World.account-at before user ≡ just acc
logout-session-belongs-to-account {before = before}
  (logout {user = user} p _ _) =
  user , World.only-valid-sessions before p

-- After a successful logout the revoked sid has no valid-session witness:
-- the rule's second hypothesis is `World.session-at after sid ≡ revoked`,
-- and `revoked-session-has-no-witness` (line 448, the `revoked` branch of
-- `can-have-valid-session`) turns that into
-- `¬ (∃[ acc ] ∃[ user ] ValidSession after sid acc user)`. This is the
-- spec content of "the token no longer resolves": the resolver maps it to
-- `Expired` (`src/sessions.rs` branch 2), which `spec/Interface.agda`
-- reports as HTTP 401 `session_expired`.
--
-- Property test: logout_revoked_session_resolves_expired (after the
-- revoke, `resolve_session` on the target sid returns `Expired`).
logout-revokes-the-session :
  ∀ {before after : World} {sid : SessionId} →
  Step before (revoke-token sid) after success →
  ¬ (∃[ acc ] ∃[ user ] ValidSession after sid acc user)
logout-revokes-the-session step =
  revoked-session-has-no-witness
    (proj₁ (proj₂ (proj₂ (logout-success-comes-from-logout step))))

-- The step is not a no-op: `before ≢ after`. If `after ≡ before`, then
-- congruence on `World.session-at … sid` would identify the rule's two
-- session hypotheses — `active user ≡ revoked` — refuting constructor
-- disjointness (`revoked≢active`). The storage counterpart: the `sessions`
-- row's status actually flips from `active` to `revoked`; a successful
-- logout that left every row untouched would contradict the rule.
--
-- Unit test: revoke_session_changes_the_session_status (the target row's
-- status changes from `Active` to `Revoked` — the observable `before ≢ after`).
logout-step-is-not-a-no-op :
  ∀ {before after : World} {sid : SessionId} →
  Step before (revoke-token sid) after success →
  before ≢ after
logout-step-is-not-a-no-op {sid = sid} (logout p q _) eq =
  revoked≢active
    (sym (trans (trans (sym p) (cong (λ w → World.session-at w sid) eq)) q))

--------------------------------------------------------------------------------
--  Session timeout: time-passes (Step.session-timeout, spec/Twitter.agda:689-700)
--
--  The loop task calls this rule `Step.logout-all`, but no such constructor
--  exists in the spec; the matching rule is `Step.session-timeout` (lines
--  689-700), concluded by the `time-passes` command: its first hypothesis
--  sweeps every session that is `active user` before the step to `revoked`
--  after it, and its second clause leaves `account-at`, `post-at`,
--  `follows`, and `newest-first` equal before and after for every sid whose
--  session status the sweep does not change. There are no expiry timestamps
--  in the spec (`src/sessions.rs` module doc): revocation is a sweep, so
--  "expired" means revoked/unknown, not time-based.
--
--  Note the shape of the second clause: it is a curried chain
--  `session-at unchanged → account-at unchanged → post-at unchanged →
--  follows unchanged → newest-first unchanged` whose conclusion is the
--  `newest-first` equality (spec/Proofs.agda:1319 discharges it with `refl`
--  for the concretely built world), so the inversions below project the
--  chain itself, and the forward lemma below takes the four equalities as
--  hypotheses — together they bracket the rule the task describes:
--  "all active sessions become `revoked`, accounts/posts/follows/
--  newest-first unchanged ⇒ `Step before time-passes after success`".
--
--  The Rust backend has no production `time-passes` function yet (this task
--  adds tests and proofs only): the property test performs the sweep with
--  the production revocation primitive `sessions::revoke_session` and
--  observes the rule's two hypotheses through `world_view`. The spec-level
--  existence proof is `time-passes-exists` (spec/Proofs.agda:1309-1337),
--  which builds the `after` world with `revoke-all` (active → revoked,
--  unused/revoked unchanged, spec/Proofs.agda:691-702) and applies exactly
--  this rule.
--
--  The lemmas below are postulate-free derivations/inversions of the
--  `session-timeout` constructor plus the existing session lemmas; none of
--  them needs a new axiom, and none of them mentions anything outside the
--  spec.
--------------------------------------------------------------------------------

-- The rule itself, applied to its hypotheses: the sweep hypothesis (every
-- `active user` session before the step is `revoked` after it) together with
-- the unchanged components (`account-at`, `post-at`, `follows`,
-- `newest-first`) directly construct `Step before time-passes after success`
-- — the constructor's second premise is the curried chain above, discharged
-- by returning the `newest-first` equality. This is exactly what
-- `spec/Proofs.agda`'s `time-passes-exists` (lines 1309-1337) discharges for
-- the concretely built `revoke-all` world; here the hypotheses are arbitrary.
--
-- Property test: session_timeout_revokes_every_active_session_preserves_rest_of_world
-- (the sweep's per-sid effect and the untouched components are exactly what
-- the DB-backed check observes).
session-timeout-derives-success :
  ∀ {before after : World} →
  (∀ {sid user} →
    World.session-at before sid ≡ active user →
    World.session-at after sid  ≡ revoked) →
  World.account-at before     ≡ World.account-at after →
  World.post-at before        ≡ World.post-at after →
  World.follows before        ≡ World.follows after →
  World.newest-first before   ≡ World.newest-first after →
  Step before time-passes after success
session-timeout-derives-success p a po f nf = session-timeout p (λ { sid } _ _ _ _ → nf)

-- Inversion of the sweep hypothesis: any derivation of
-- `Step before time-passes after success` exhibits the rule's first premise —
-- every sid that is `active user` before the step is `revoked` after it.
-- This is the spec content of "no `active` session rows remain": every
-- previously active row is flipped by the sweep, and the sweep touches
-- nothing else.
--
-- Property test: session_timeout_revokes_every_active_session_preserves_rest_of_world
-- (every session `Active` before the sweep is `Revoked` after it).
session-timeout-revokes-every-active-session :
  ∀ {before after : World} →
  Step before time-passes after success →
  ∀ {sid : SessionId} {user : String} →
  World.session-at before sid ≡ active user →
  World.session-at after sid  ≡ revoked
session-timeout-revokes-every-active-session (session-timeout p _) = p

-- The derived "no active session remains" for the sessions the sweep
-- touches: a sid that is `active user` before the step is `revoked` after it
-- (previous lemma), and `revoked ≢ active user` (constructor disjointness,
-- `revoked≢active`), so it is no longer `active` after the step. The scope
-- matters: the rule's premises constrain only previously active sessions;
-- the constructed `after` world of `time-passes-exists` (`revoke-all`:
-- active → revoked, unused/revoked unchanged) leaves no active session at
-- all, but an arbitrary derivation of the rule need not.
--
-- Property test: session_timeout_revokes_every_active_session_preserves_rest_of_world
-- (no session row with status `Active` remains after the sweep).
session-timeout-leaves-no-active-behind :
  ∀ {before after : World} {sid : SessionId} {user : String} →
  Step before time-passes after success →
  World.session-at before sid ≡ active user →
  World.session-at after sid ≢ active user
session-timeout-leaves-no-active-behind step p e =
  revoked≢active
    (trans (sym (session-timeout-revokes-every-active-session step p)) e)

-- Inversion of the "everything else unchanged" clause (lines 693-699),
-- projected out — the timeout counterpart of
-- `logout-preserves-rest-of-world`: every derivation of the step carries the
-- chain "for every sid, if the session status is unchanged then
-- `account-at`, `post-at`, `follows`, and `newest-first` are unchanged".
-- In the concrete `after` world of `time-passes-exists` all four equalities
-- hold by `refl` (`revoke-all` touches only `session-at`), so for every sid
-- the sweep does not flip the clause delivers the unchanged components —
-- the revoked rows of the stored world are exactly those sids.
--
-- Property test: session_timeout_revokes_every_active_session_preserves_rest_of_world
-- (accounts, posts with derived likes/replies, follows, and newest-first are
-- identical before and after; every `Revoked` row is untouched).
session-timeout-preserves-rest-of-world :
  ∀ {before after : World} →
  Step before time-passes after success →
  (∀ {sid} →
    World.session-at before sid ≡ World.session-at after sid →
    World.account-at before     ≡ World.account-at after →
    World.post-at before        ≡ World.post-at after →
    World.follows before        ≡ World.follows after →
    World.newest-first before   ≡ World.newest-first after)
session-timeout-preserves-rest-of-world (session-timeout _ q) = q

-- After the sweep a previously active sid has no valid-session witness: the
-- sweep hypothesis turns `session-at before sid ≡ active user` into
-- `session-at after sid ≡ revoked`, and `revoked-session-has-no-witness`
-- (line 448, the `revoked` branch of `can-have-valid-session`) turns that
-- into `¬ (∃[ acc ] ValidSession after sid acc user)`. This is the spec
-- content of "the token no longer resolves": the resolver maps it to
-- `Expired` (`src/sessions.rs` branch 2), which `spec/Interface.agda`
-- reports as HTTP 401 `session_expired`.
--
-- Property test: session_timeout_revokes_every_active_session_preserves_rest_of_world
-- (every swept sid resolves `Expired` after the sweep).
session-timeout-revoked-session-resolves-expired :
  ∀ {before after : World} {sid : SessionId} {user : String} →
  Step before time-passes after success →
  World.session-at before sid ≡ active user →
  ¬ (∃[ acc ] ValidSession after sid acc user)
session-timeout-revoked-session-resolves-expired {user = user} step p (acc , vs) =
  revoked-session-has-no-witness
    (session-timeout-revokes-every-active-session step p)
    (acc , user , vs)

-- The two outcomes of `time-passes`: `success` (the `session-timeout`
-- rule — the sweep), or `expired` with the world unchanged (`failed-access`,
-- lines 462-466 — vacuously applicable here because
-- `extract-sid time-passes ≡ nothing`, spec/Twitter.agda:204, so its
-- premise `nothing ≡ just sid → …` is refutable by `nothing≢just`). There
-- is no `denied` rule for this command: every `denied` rule in the spec
-- presupposes `ValidSession`.
--
-- Property test: session_timeout_revokes_every_active_session_preserves_rest_of_world
-- (the sweep's outcome is the success side: no active rows remain and the
-- world's non-session components are byte-identical).
time-passes-result-is-success-or-expired :
  ∀ {before after : World} {result : Result} →
  Step before time-passes after result →
  result ≡ success ⊎ (after ≡ before ∧ result ≡ expired)
time-passes-result-is-success-or-expired (session-timeout _ _) = inj₁ refl
time-passes-result-is-success-or-expired (failed-access _)     = inj₂ (refl , refl)
--------------------------------------------------------------------------------
--  World.only-used-pids: used post ids ↔ stored posts
--  (spec/Twitter.agda:74-77)
--
--  The invariant has two directions: a used post id has a stored post
--  (`used-post-ids pid → post-at pid ≢ nothing`), and a post id with no stored
--  post is unused (`¬ used-post-ids pid → post-at pid ≡ nothing`). In the Rust
--  backend `World.used-post-ids` is row-existence in the `posts` table and
--  `World.post-at` is the row lookup (`tests/properties.rs::published_post`),
--  so the invariant says the lookup resolves exactly the seeded ids.
--
--  Property test: only_used_pids_holds_for_seeded_worlds seeds a random set of
--  post ids into a fresh SQLite database and checks both directions over the
--  whole probe universe (the seeded ids 1..=10 and the guaranteed-unused ids
--  11..=20), mirroring `used-session-is-not-unused` for sessions.
--------------------------------------------------------------------------------

-- The forward direction: a used post id resolves to a stored post. The proof
-- is the first projection of the invariant packaged in every `World`, exactly
-- as the test's seeded-id assertions check it.
--
-- Property test: only_used_pids_holds_for_seeded_worlds (the seeded-id side).
used-post-ids-resolve :
  ∀ {w : World} {pid : PostId} →
  World.used-post-ids w pid →
  World.post-at w pid ≢ nothing
used-post-ids-resolve {w} {pid} used =
  proj₁ (World.only-used-pids w {pid}) used

-- The backward direction: a post id with no stored post is not used — an
-- absent row in the `posts` table is exactly `¬ used-post-ids` in the
-- encoding. The proof is the second projection, the test's unseeded-id side.
--
-- Property test: only_used_pids_holds_for_seeded_worlds (the unseeded-id side).
unused-post-ids-absent :
  ∀ {w : World} {pid : PostId} →
  ¬ World.used-post-ids w pid →
  World.post-at w pid ≡ nothing
unused-post-ids-absent {w} {pid} ¬used =
  proj₂ (World.only-used-pids w {pid}) ¬used

-- The equivalence, both directions packaged as the invariant states it:
-- `used-post-ids pid ↔ post-at pid ≢ nothing`.
only-used-pids-equivalence :
  ∀ {w : World} {pid : PostId} →
  (World.used-post-ids w pid → World.post-at w pid ≢ nothing)
  ∧ (World.post-at w pid ≡ nothing → ¬ World.used-post-ids w pid)
only-used-pids-equivalence {w} {pid} =
  used-post-ids-resolve {w} {pid} ,
  λ eq used → used-post-ids-resolve {w} {pid} used eq

-- The storage-level counterpart of the property test: over raw stored data the
-- used-post-id set is exactly the ids of the `posts` table, which are exactly
-- the derived `World.newest-first` (`SELECT id FROM posts ORDER BY id DESC`) —
-- posts are never removed (`delete` only flips `status`,
-- `spec/Twitter.agda:429-458`), so row-existence and list membership coincide.
-- Both directions hold for the stored data: every used id resolves to a stored
-- row, and every id without a row is unused.
--
-- Property test: only_used_pids_holds_for_seeded_worlds (the test's seeded
-- world is exactly such a `StoredPosts`: `sp-post-at` is the row lookup and
-- `sp-newest-first` the derived list).
sp-only-used-pids : StoredPosts → Set
sp-only-used-pids sp =
  (∀ {pid} → pid ∈ StoredPosts.sp-newest-first sp →
     StoredPosts.sp-post-at sp pid ≢ nothing)
  ∧ (∀ {pid} → StoredPosts.sp-post-at sp pid ≡ nothing →
       pid ∉ StoredPosts.sp-newest-first sp)

-- The schema's guarantees discharge it: the primary key on `posts.id` and the
-- derived list give `sp-only-valid-posts` (every listed id has a stored row),
-- whose witness refutes the `nothing` side of the first direction, and whose
-- contrapositive is the second.
--
-- Property test: only_used_pids_holds_for_seeded_worlds.
sp-only-used-pids-holds :
  ∀ {sp : StoredPosts} →
  sp-only-valid-posts sp →
  sp-only-used-pids sp
sp-only-used-pids-holds {sp} ov = resolve , absent
  where
    resolve :
      ∀ {pid} →
      pid ∈ StoredPosts.sp-newest-first sp →
      StoredPosts.sp-post-at sp pid ≢ nothing
    resolve {pid} pid∈ eq =
      ⊥-elim (nothing≢just (trans (sym eq) (proj₂ (ov {pid} pid∈))))
    absent :
      ∀ {pid} →
      StoredPosts.sp-post-at sp pid ≡ nothing →
      pid ∉ StoredPosts.sp-newest-first sp
    absent {pid} eq pid∈ =
      ⊥-elim (nothing≢just (trans (sym eq) (proj₂ (ov {pid} pid∈))))
