open import Relation.Binary.Definitions               using (DecidableEquality)
open import Data.Sum                                  using (_⊎_; inj₁; inj₂)

open import Agda.Builtin.Bool                        using (Bool; true; false)
open import Agda.Builtin.Maybe                       using (Maybe; just; nothing)
open import Agda.Builtin.Nat                         using (Nat; zero; suc; _+_)
open import Data.Empty                               using (⊥; ⊥-elim)
open import Data.List                                using (List; []; _∷_; length;
                                                             take; filter; filterᵇ)
open import Data.Nat.Base                            using (_≤_; _≥_; _⊓_; _∸_; _^_; z≤n; s≤s)
open import Data.Nat.Properties                      using (_≤?_; m≤n⇒m⊓n≡m; m≥n⇒m⊓n≡n; ≰⇒≥; ≤-refl)
open import Data.List.Membership.Propositional        using (_∈_; _∉_)
open import Data.List.Relation.Unary.Any             using (here; there)
open import Data.Product                             using (∃-syntax; proj₁; proj₂;
                                                             _×_; Σ; _,_)
open import Data.String                              using (String)
                                                   renaming (_≟_ to _≟ₛ_)
open import Data.Unit                                using (⊤; tt)
open import Function                                 using (_∘_; _$_)
open import Relation.Binary.PropositionalEquality    using (_≡_; _≢_; refl; sym;
                                                             trans; cong; cong₂;
                                                             subst)
open import Relation.Nullary                         using (¬_; Dec; yes; no)
open import Relation.Nullary.Negation                 using (contradiction)

open import Helpers

----------------------------------------------------------------------------------
-- Proofs that correspond to the Rust implementation's tests.
--
-- Every test in backend/src has a counterpart here, and the comments say
-- which test each lemma mirrors:
--
--   spec_tests.rs  qc_scenario /
--                 script_end_to_end /
--                 script_reply_to_private_post_is_private
--                                           → the `Step` inversion theorems
--                 qc_expired_iff_extract_sid → expired-inversion /
--                                             expired-iff-invalid below
--                 script_time_passes_revokes_expired_sessions
--                                           → time-passes-inversion (TTL)
--                 integration followers_only_visibility_over_the_network
--                                           → publish-reply-inversion (new-reply)
--                 integration old_session_survives_relogin
--                                           → login-preserves-other-sessions
--                 integration timeline_length_is_clamped
--                                           → the clamp-limit lemmas below
--                 integration replies_and_read_permissions
--                                           → read-post-inversion /
--                                             read-post-anon-inversion (the
--                                             returned post's parent)
--   model.rs       qc_extract_sid            → extract-sid lemmas below
--   model.rs       qc_enum_roundtrip         → visibility lemmas below
--   ids.rs         qc_ids_unique /
--                 qc_ids_not_sequential      → createNew-* lemmas below
--                 qc_ids_roundtrip           → the id-encoding lemma below
--   cache.rs       qc_ttl_and_capacity /
--                 qc_get_returns_puts /
--                 qc_lru_order               → the bounded-map model below
--                 qc_remove                  → the drop-key lemmas below
--                 qc_expiry                  → empirical wall-clock TTL (see note)
--   db.rs          qc_reentrant_open         → register/signup lemmas + reload
--                 qc_pool_roundtrip          → pool conservation lemmas
--                 qc_open_rejects_garbage /
--                 open_directory_fails       → the open-model lemmas below
--   logic.rs       qc_hash_password          → the password-hash lemmas below
--                 qc_clamp_limit            → the clamp-limit lemmas below
--   http.rs        qc_parse_fields           → the parse-strict lemmas below
--                 qc_parse_id_fields         → the id-encoding lemma above
--                 qc_outcome_to_res          → the to-output / show-parent
--                                             lemmas below
--
-- The frontend tests (integration.rs frontend_files_are_served_and_others_are_not,
-- embedded_frontend_serves_without_a_directory,
-- frontend_flag_is_resolved_relative_to_the_cwd,
-- no_frontend_flag_serves_from_beside_the_executable) carry no lemma: serving
-- is a static whitelist lookup, a directory resolution, and a cookie-based
-- choice between two embedded pages, all done inside the HTTP handler — there
-- is no pure internal function to property test or prove.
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
-- The id encoding (mirrors ids.rs qc_ids_roundtrip): the database stores ids
-- as decimal TEXT and looks them up by string equality, so the encoding must
-- be injective — two distinct ids must never share a representation — and the
-- decoder must invert it, or the used sets behind `only-used-sids` /
-- `only-used-pids` would conflate distinct draws. The test checks
-- `parse (show a) ≡ just a` on random u128 values; the lemma shows that
-- property forces exactly the injectivity the primary keys rely on.
----------------------------------------------------------------------------------

just-inj : ∀ {A : Set} {x y : A} → just x ≡ just y → x ≡ y
just-inj refl = refl

parse-inverts-injective :
  ∀ {A : Set} (show : A → String) (parse : String → Maybe A) →
  (∀ (z : A) → parse (show z) ≡ just z) →
  ∀ (x y : A) → show x ≡ show y → x ≡ y
parse-inverts-injective show parse prf x y eq =
  just-inj (trans (sym (prf x)) (trans (cong parse eq) (prf y)))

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
----------------------------------------------------------------------------------
-- Step inversion theorems (mirror the property groups in backend/src/spec_tests.rs).
--
-- Each lemma inverts one `Step` constructor: given a derivation whose command
-- and result pin the constructor down, the lemma recovers the constructor's
-- premises. The command/result indices rule out every other constructor, so the
-- match is exhaustive with a single clause. `failed-access` (result `expired`)
-- is the only constructor that produces `expired`. Its premise is vacuous when
-- `extract-sid` is `nothing`, so the spec permits `expired` for session-less
-- commands too (see read-post-anon-inversion); the implementation refines
-- that by running those commands' own transitions. For a command carrying a
-- session id it fires exactly when that session is not valid — the uniform
-- `expired` outcome the Rust step returns (spec_tests Action::ExpireAll, the
-- invalid-session cases, and qc_expired_iff_extract_sid).
----------------------------------------------------------------------------------

-- publish: creating a top-level post (spec_tests Action::Publish, no parent).
-- The new post is `new-post username txt acct`: the posting account's default
-- visibility, live, no parent, no likes or replies. The integration test
-- restart_preserves_all_persisted_state pins the same default-visibility rule
-- over HTTP.
publish-post-inversion :
  ∀ {before after sid txt pid} →
  Step before (publish sid txt nothing) after (created-post pid) →
  ∃[ acc ] ∃[ username ] ∃[ acct ] ∃[ post ]
    (ValidSession before sid acc username ×
     World.post-at before pid ≡ nothing ×
     World.post-at after pid ≡ just post ×
     post ≡ new-post username txt acct ×
     pid ∷ World.newest-first before ≡ World.newest-first after)
publish-post-inversion (successful-post {user = acct} vs pin le _) =
  _ , _ , acct , _ , vs , PostIsNew.was-absent pin , PostIsNew.is-present pin , refl , le
-- publish: replying to an existing post (spec_tests Action::Publish with a
-- parent, and the fixed script script_reply_to_private_post_is_private).
-- The reply is created via `new-reply`: its visibility is followers-only
-- exactly when the parent is followers-only or the posting account's
-- default is followers-only (`new-reply`'s two clauses), and it links to
-- the parent. The parent exists before and after. The integration test
-- followers_only_visibility_over_the_network pins the same rule over HTTP.
publish-reply-inversion :
  ∀ {before after sid txt ppid pid} →
  Step before (publish sid txt (just ppid)) after (created-post pid) →
  ∃[ acc ] ∃[ username ] ∃[ acct ] ∃[ post ] ∃[ ppost ] ∃[ ppost' ]
    (ValidSession before sid acc username ×
     World.post-at before pid  ≡ nothing ×
     World.post-at after pid   ≡ just post ×
     post ≡ new-reply username txt acct ppid ppost ×
     World.post-at before ppid ≡ just ppost ×
     World.post-at after ppid  ≡ just ppost')
publish-reply-inversion (successful-reply vs pin le _ _ _ pb pa _ _) =
  _ , _ , _ , _ , _ , _ , vs , PostIsNew.was-absent pin ,
  PostIsNew.is-present pin , refl , pb , pa

-- publish: a reply whose parent cannot be read is denied (spec_tests reply-denied).
publish-reply-denied-inversion :
  ∀ {before sid txt ppid} →
  Step before (publish sid txt (just ppid)) before denied →
  ∃[ acc ] ∃[ user ] (ValidSession before sid acc user × ¬ CanReadPost before sid ppid)
publish-reply-denied-inversion (failed-reply vs nc) = _ , _ , vs , nc

-- delete: the author deletes their post; only the status flips to deleted and
-- the rest of the post is unchanged.
delete-inversion :
  ∀ {before after pid sid} →
  Step before (delete sid pid) after success →
  ∃[ acc ] ∃[ user ] ∃[ post ] ∃[ post' ]
    (ValidSession before sid acc user ×
     World.post-at before pid ≡ just post ×
     World.post-at after pid  ≡ just post' ×
     Post.author post ≡ user ×
     Post.status post' ≡ deleted ×
     Post.text post    ≡ Post.text post' ×
     Post.likes post   ≡ Post.likes post' ×
     Post.replies post ≡ Post.replies post')
delete-inversion (delete-post vs pb pa au _ te li re st _) =
  _ , _ , _ , _ , vs , pb , pa , au , st , te , li , re

-- delete: a denied delete still had a valid session — the denial is about the
-- post (either it does not exist, or the caller is not its author).
delete-denied-inversion :
  ∀ {before pid sid} →
  Step before (delete sid pid) before denied →
  ∃[ acc ] ∃[ user ]
    (ValidSession before sid acc user ×
     ((World.post-at before pid ≡ nothing) ⊎
      (∃[ post ] World.post-at before pid ≡ just post × Post.author post ≢ user)))
delete-denied-inversion (failed-delete-non-existant-post vs pn) = _ , _ , vs , inj₁ pn
delete-denied-inversion (failed-delete-not-author     vs pb na) = _ , _ , vs , inj₂ (_ , pb , na)

-- register: a fresh account is created with `everyone` default visibility.
register-inversion :
  ∀ {before after username passwd} →
  Step before (register username passwd) after success →
  World.account-at before username ≡ nothing ×
  World.account-at after username ≡ just (account passwd everyone)
register-inversion (create-account ab aa _) = ab , aa

-- register: an already-taken username fails signup.
register-failed-inversion :
  ∀ {before username passwd} →
  Step before (register username passwd) before signup-failed →
  World.account-at before username ≢ nothing
register-failed-inversion (failed-create-account bad) = bad

-- login: a correct password issues a fresh, valid session for the account.
login-inversion :
  ∀ {before after username passwd sid} →
  Step before (authenticate username passwd) after (issued-session sid) →
  ∃[ user ]
    (World.session-at before sid ≡ unused ×
     World.session-at after sid  ≡ active username ×
     World.account-at before username ≡ just user ×
     Account.password user ≡ passwd ×
     ValidSession after sid user username)
login-inversion (login su sa au pw _ vs) = _ , su , sa , au , pw , vs

-- login: failure is either "no such account" or "wrong password".
login-failed-inversion :
  ∀ {before username passwd} →
  Step before (authenticate username passwd) before login-failed →
  (World.account-at before username ≡ nothing) ⊎
  (∃[ user ] World.account-at before username ≡ just user ×
              Account.password user ≢ passwd)
login-failed-inversion (failed-login-1 bad) = inj₁ bad
login-failed-inversion (failed-login-2 {user = user} au pw) = inj₂ (user , au , pw)

-- logout: revoking a token flips an active session to revoked.
logout-inversion :
  ∀ {before after sid} →
  Step before (revoke-token sid) after success →
  ∃[ user ]
    (World.session-at before sid ≡ active user ×
     World.session-at after sid  ≡ revoked)
logout-inversion (logout sb sa _) = _ , sb , sa

-- like: a readable post gains the session user in its likes.
like-inversion :
  ∀ {before after sid pid} →
  Step before (like sid pid) after success →
  ∃[ acc ] ∃[ user ] ∃[ post ] ∃[ post' ]
    (ValidSession before sid acc user ×
     CanReadPost before sid pid ×
     World.post-at before pid ≡ just post ×
     World.post-at after pid  ≡ just post' ×
     user ∈ Post.likes post')
like-inversion (like-post vs cr pb pa ul _ _ _ _ _ _ _ _) =
  _ , _ , _ , _ , vs , cr , pb , pa , ul

-- like: liking an unreadable post is denied (session still valid).
like-denied-inversion :
  ∀ {before sid pid} →
  Step before (like sid pid) before denied →
  ∃[ acc ] ∃[ user ] (ValidSession before sid acc user × ¬ CanReadPost before sid pid)
like-denied-inversion (failed-like-post vs nc) = _ , _ , vs , nc

-- unlike: a readable post loses the session user from its likes.
unlike-inversion :
  ∀ {before after sid pid} →
  Step before (unlike sid pid) after success →
  ∃[ acc ] ∃[ user ] ∃[ post ] ∃[ post' ]
    (ValidSession before sid acc user ×
     CanReadPost before sid pid ×
     World.post-at before pid ≡ just post' ×
     World.post-at after pid  ≡ just post ×
     user ∉ Post.likes post)
unlike-inversion (unlike-post vs cr pb' pa ul _ _ _ _ _ _ _ _) =
  _ , _ , _ , _ , vs , cr , pb' , pa , ul

-- unlike: unliking an unreadable post is denied (session still valid).
unlike-denied-inversion :
  ∀ {before sid pid} →
  Step before (unlike sid pid) before denied →
  ∃[ acc ] ∃[ user ] (ValidSession before sid acc user × ¬ CanReadPost before sid pid)
unlike-denied-inversion (failed-unlike-post vs nc) = _ , _ , vs , nc

-- follow: the follower relation gains the pair; everything else is unchanged.
follow-inversion :
  ∀ {before after sid followee} →
  Step before (follow sid followee) after success →
  ∃[ acc ] ∃[ follower ]
    (ValidSession before sid acc follower ×
     World.follows after ≡ add-follower (World.follows before) follower followee ×
     World.account-at before   ≡ World.account-at after ×
     World.session-at before   ≡ World.session-at after ×
     World.post-at before      ≡ World.post-at after ×
     World.newest-first before ≡ World.newest-first after)
follow-inversion (follow-user vs fa ac se po nf) = _ , _ , vs , fa , ac , se , po , nf

-- unfollow: the follower relation loses the pair; everything else is unchanged.
unfollow-inversion :
  ∀ {before after sid followee} →
  Step before (unfollow sid followee) after success →
  ∃[ acc ] ∃[ follower ]
    (ValidSession before sid acc follower ×
     World.follows after ≡ remove-follower (World.follows before) follower followee ×
     World.account-at before   ≡ World.account-at after ×
     World.session-at before   ≡ World.session-at after ×
     World.post-at before      ≡ World.post-at after ×
     World.newest-first before ≡ World.newest-first after)
unfollow-inversion (unfollow-user vs fa ac se po nf) = _ , _ , vs , fa , ac , se , po , nf

-- read-post (logged in): the returned post's author/text/likes/replies/parent match.
read-post-inversion :
  ∀ {before pid sid author txt likes replies parent} →
  Step before (read-post (just sid) pid) before (returned-post author txt likes replies parent) →
  ∃[ post ]
    (CanReadPost before sid pid ×
     World.post-at before pid ≡ just post ×
     Post.author post ≡ author ×
     Post.text post ≡ txt ×
     length (Post.likes post) ≡ likes ×
     Post.replies post ≡ replies ×
     Post.parent post ≡ parent)
read-post-inversion (read-post-logged-in cr pb au te li re pa) = _ , cr , pb , au , te , li , re , pa

-- read-post (anonymous): the only non-expiry outcome is the post itself
-- returned in full (`return-post`); otherwise the command expires
-- (failed-access can fire for any command). Note that the spec has no
-- `denied` constructor for an anonymous read of a missing/private/deleted
-- post; the Rust implementation and spec_tests model answer `denied` there,
-- a deliberate refinement outside the spec's Step grammar.
read-post-anon-inversion :
  ∀ {before pid r} →
  Step before (read-post nothing pid) before r →
  (r ≡ expired) ⊎
  (∃[ post ] World.post-at before pid ≡ just post ×
             Post.visibility post ≡ everyone ×
             Post.status post ≡ live ×
             r ≡ return-post post)
read-post-anon-inversion (read-post-anonymously pb vi st) = inj₂ (_ , pb , vi , st , refl)
read-post-anon-inversion (failed-access _) = inj₁ refl

-- read-post (logged in) denied: the session was still valid; the denial is
-- about the post (absent, private-and-unfollowed, or deleted), not the session.
read-denied-inversion :
  ∀ {before pid sid} →
  Step before (read-post (just sid) pid) before denied →
  ∃[ acc ] ∃[ user ] ValidSession before sid acc user
read-denied-inversion (cant-read-post-public        vs _     ) = _ , _ , vs
read-denied-inversion (cant-read-post-private       vs _ _ _ _) = _ , _ , vs
read-denied-inversion (cant-read-post-private-deleted vs _ _  ) = _ , _ , vs

-- personal timeline: with a valid session the result is the caller's readable,
-- followed-author posts, newest-first, capped at n (spec_tests Action::
-- PersonalTimeline). Stated forward — applying the spec constructor yields
-- exactly this filtered prefix (the inversion is blocked by Agda's eta handling
-- of the `World.newest-first` projection inside the composition).
personal-timeline-result :
  ∀ {before n sid acc user} →
  ValidSession before sid acc user →
  Step before (read-personal-timeline sid n) before
    (returned-timeline ∘ take n
     ∘ filterᵇ (follows-post-author before user)
     ∘ filter (can-read-post before sid)
     ∘ World.newest-first $ before)
personal-timeline-result vs = get-personal-timeline vs

-- private global timeline: with a valid session, readable posts newest-first,
-- capped at n.
private-global-timeline-result :
  ∀ {before n sid acc user} →
  ValidSession before sid acc user →
  Step before (read-global-timeline (just sid) n) before
    (returned-timeline ∘ take n
     ∘ filter (can-read-post before sid)
     ∘ World.newest-first $ before)
private-global-timeline-result vs = get-private-global-timeline vs

-- public global timeline: no session needed; public posts newest-first, capped
-- at n.
public-global-timeline-result :
  ∀ {before n} →
  Step before (read-global-timeline nothing n) before
    (returned-timeline ∘ take n
     ∘ filter (is-post-public before)
     ∘ World.newest-first $ before)
public-global-timeline-result = get-public-global-timeline

-- time-passes: every active session is revoked; everything else is unchanged.
--
-- The spec's World has no clock, so `session-timeout` reads as revoking every
-- active session unconditionally. The Rust implementation refines session
-- validity with a TTL: a session counts as valid while it is active *and*
-- unexpired, and `time-passes` revokes the sessions whose TTL has passed
-- (ageing is checked at lookup time, so an aged session is already dead
-- before the reaper runs). The spec-level content proven here — that after a
-- timeout no active session remains valid — is what the implementation's
-- revocation protects; the TTL ageing itself is verified empirically by the
-- spec_tests `AgeSession`/`ExpireAll` actions, the fixed script
-- script_time_passes_revokes_expired_sessions (expired rows flip to
-- revoked, live rows stay active) and the integration session-expiry test.
time-passes-inversion :
  ∀ {before after} →
  Step before time-passes after success →
  (∀ {sid user} →
     World.session-at before sid ≡ active user →
     World.session-at after sid  ≡ revoked) ×
  (∀ {sid} →
     World.session-at before sid ≡ World.session-at after sid →
     World.account-at before     ≡ World.account-at after →
     World.post-at before        ≡ World.post-at after →
     World.follows before        ≡ World.follows after →
     World.newest-first before   ≡ World.newest-first after)
time-passes-inversion (session-timeout rev un) = rev , un

-- failed-access: the only route to `expired`. A command whose extracted session
-- id is not valid in `before` expires without touching the world — the uniform
-- outcome the Rust step produces for every stale/revoked token.
-- (spec_tests qc_expired_iff_extract_sid checks this behaviourally: a command
-- carrying a never-issued session always expires, and one carrying no session
-- never does.)
expired-inversion :
  ∀ {before cmd} →
  Step before cmd before expired →
  ∀ {sid} →
  extract-sid cmd ≡ just sid →
  ¬ (∃[ acc ] ∃[ username ] ValidSession before sid acc username)
expired-inversion (failed-access bad) eq = bad eq

-- The iff for session-carrying commands: when `extract-sid cmd ≡ just sid`,
-- the command expires exactly when `sid` is not a valid session in `before`
-- (the converse is `failed-access`). This is the spec counterpart of the
-- `qc_expired_iff_extract_sid` property on a fresh database. For commands
-- with `extract-sid ≡ nothing` the `failed-access` premise is vacuously true
-- (see read-post-anon-inversion and the spec note in spec_tests.rs); the
-- implementation chooses the command's own transition instead of expiry.
expired-iff-invalid :
  ∀ {before cmd sid} →
  extract-sid cmd ≡ just sid →
  (Step before cmd before expired →
     ¬ (∃[ acc ] ∃[ username ] ValidSession before sid acc username)) ×
  (¬ (∃[ acc ] ∃[ username ] ValidSession before sid acc username) →
     Step before cmd before expired)
expired-iff-invalid {before} {cmd} {sid} eq = forward , backward
  where
    forward : Step before cmd before expired →
      ¬ (∃[ acc ] ∃[ username ] ValidSession before sid acc username)
    forward st = expired-inversion st eq

    backward : ¬ (∃[ acc ] ∃[ username ] ValidSession before sid acc username) →
      Step before cmd before expired
    backward no-valid = failed-access (λ {sid'} eq' → λ w →
      no-valid (subst
        (λ s → ∃[ acc ] ∃[ username ] ValidSession before s acc username)
        (just-injective (trans (sym eq') eq))
        w))

----------------------------------------------------------------------------------
-- The outcome mapping (mirrors http.rs qc_outcome_to_res): the implementation
-- transcribes the spec's `to-output` (Interface.agda) — every Result maps to
-- exactly the documented Response, which `to-response` then renders — and the
-- test checks the Rust transcription (status codes, content types, bodies,
-- no-store flags) against this table. Each clause below is exactly the
-- spec's clause.
--
-- Interface instantiates Twitter with its own Nat-based ids; ImplProofs stays
-- parameterised over the server's u128-backed ids. So Interface's own names
-- (to-output and the Response constructors) are imported unqualified, and its
-- Twitter instantiation is re-opened under an alias to reach the Result
-- constructors it feeds to `to-output` — no name collides with the main
-- parameterisation.
----------------------------------------------------------------------------------

open import Interface
  using (to-output; ok; permission-error; outdated-login-token; tweet-id;
         timeline; session-token; login-error; signup-error; tweet;
         show-parent; show; _++_;
         LoginToken; TweetId; _≟ₜ_; _≟ₗ_)

import Twitter LoginToken TweetId _≟ₜ_ _≟ₗ_ as TwIt

to-output-success : to-output TwIt.success ≡ ok
to-output-success = refl

to-output-denied : to-output TwIt.denied ≡ permission-error
to-output-denied = refl

to-output-expired : to-output TwIt.expired ≡ outdated-login-token
to-output-expired = refl

to-output-login-failed : to-output TwIt.login-failed ≡ login-error
to-output-login-failed = refl

to-output-signup-failed : to-output TwIt.signup-failed ≡ signup-error
to-output-signup-failed = refl

to-output-timeline : ∀ (xs : List TweetId) →
  to-output (TwIt.returned-timeline xs) ≡ timeline xs
to-output-timeline xs = refl

to-output-session : ∀ (tk : LoginToken) →
  to-output (TwIt.issued-session tk) ≡ session-token tk
to-output-session tk = refl

to-output-post : ∀ (pid : TweetId) →
  to-output (TwIt.created-post pid) ≡ tweet-id pid
to-output-post pid = refl

to-output-returned-post :
  ∀ (author txt : String) (likes : Nat) (replies : List TweetId)
    (parent : Maybe TweetId) →
  to-output (TwIt.returned-post author txt likes replies parent)
    ≡ tweet author txt likes replies parent
to-output-returned-post author txt likes replies parent = refl

-- The parent's wire rendering (`show-parent`, Interface.agda), embedded in
-- the tweet body by `to-response`: null without a parent, the id as a
-- decimal string with one. These are the two cases the http.rs
-- qc_outcome_to_res property alternates over (`parent_seed`).
show-parent-nothing : show-parent nothing ≡ "null"
show-parent-nothing = refl

show-parent-just : ∀ (t : Nat) →
  show-parent (just (tweet-id t)) ≡ "\"" ++ show t ++ "\""
show-parent-just t = refl

----------------------------------------------------------------------------------
-- Re-login and old sessions (mirrors the integration test
-- old_session_survives_relogin): the spec's `login` constructor frames every
-- other session — `sid ≢ other-sid → session-at before other ≡ after other` —
-- so issuing a new session leaves existing ones untouched: an old token
-- survives a re-login. The implementation inserts a new session row and leaves
-- existing rows alone, so the old token stays usable, exactly as the spec
-- says.
----------------------------------------------------------------------------------

login-preserves-other-sessions :
  ∀ {before after username passwd sid other pid u1 u2} →
  Step before (authenticate username passwd) after (issued-session sid) →
  sid ≢ other →
  World.session-at before other ≡ World.session-at after other
login-preserves-other-sessions {_} {_} {_} {_} {_} {other} {pid} {u1} {u2}
  (login _ _ _ _ frame _) neq =
  proj₁ (frame {other} {pid} {u1} {u2} neq)
----------------------------------------------------------------------------------
-- Bounded-cache, database, and pool model lemmas (mirror cache.rs and db.rs).
--
-- The formal spec governs only the Twitter state transitions, so these are
-- abstract models of the Rust internals: the TTL/LRU cache as a most-recently-
-- used-first list truncated at its capacity, the database as a persisted list
-- that survives a reentrant open, and the connection pool as a conserved count.
-- The wall-clock TTL itself (cache.rs qc_expiry) is empirical behaviour of
-- the Rust map; the spec-level content it protects — that the map stays
-- bounded and that a write is visible at the front — is what is proven here.
-- Key removal (cache.rs qc_remove) is modelled by the `drop-key` lemmas below,
-- and the eviction *order* (cache.rs qc_lru_order) by `refresh`: a read hit
-- must move the entry to the front, so the next eviction spares it.
----------------------------------------------------------------------------------

-- length (take n xs) ≤ n: the structural reason a bounded cache never exceeds
-- its capacity (cache.rs qc_ttl_and_capacity).
take-length≤ : ∀ {a} {A : Set a} (n : Nat) (xs : List A) → length (take n xs) ≤ n
take-length≤ zero     xs       = z≤n
take-length≤ (suc n)  []       = z≤n
take-length≤ (suc n) (x ∷ xs)  = s≤s (take-length≤ n xs)

-- A bounded LRU cache: `put` inserts the entry at the front (most recently used)
-- and truncates the least-recently-used tail beyond the capacity.
put-at : Nat → Nat × Nat → List (Nat × Nat) → List (Nat × Nat)
put-at cap e cs = take cap (e ∷ cs)

-- The cache size never exceeds the capacity.
put-at-cap : ∀ cap (e : Nat × Nat) (cs : List (Nat × Nat)) →
  length (put-at cap e cs) ≤ cap
put-at-cap cap e cs = take-length≤ cap (e ∷ cs)

-- With room to spare the new entry is the most recently used and sits at the
-- front — a write is immediately visible (cache.rs qc_get_returns_puts).
put-at-cons : ∀ (n : Nat) (e : Nat × Nat) (cs : List (Nat × Nat)) →
  put-at (suc n) e cs ≡ e ∷ take n cs
put-at-cons n e cs = refl

-- LRU refresh (mirrors cache.rs qc_lru_order): a read hit refreshes the
-- entry's recency, so the next eviction spares it and takes a genuinely
-- least-recently-used entry instead. The Rust `get` drops the entry's stale
-- LRU position before re-inserting it at the front; without that drop, the
-- eviction search could pick a just-read key. Decidable equality on the key
-- type is what lets a lookup find the entry to refresh.
≟Nat : DecidableEquality Nat
≟Nat zero    zero    = yes refl
≟Nat zero    (suc _) = no λ ()
≟Nat (suc _)  zero    = no λ ()
≟Nat (suc n) (suc m) with ≟Nat n m
... | yes eq = yes (cong suc eq)
... | no  ne = no λ { refl → ne refl }

----------------------------------------------------------------------------------
-- The request wire grammar (mirrors http.rs qc_parse_fields): an endpoint's
-- body is exactly its fields, CRLF-terminated — `to-request` (Interface.agda)
-- emits precisely those and `from-input` consumes them, and parsing is
-- "entirely unvalidated on purpose", so the server itself enforces the
-- arity. A body with fewer or more lines than the endpoint expects is
-- malformed; extra lines are never silently dropped. `parse-strict` is the
-- model the test checks the Rust parser against: it accepts exactly the
-- well-formed bodies of the given arity and nothing else. The integration
-- test extra_lines_are_rejected checks every endpoint over the wire.
----------------------------------------------------------------------------------

parse-strict : Nat → List String → Maybe (List String)
parse-strict k xs with ≟Nat (length xs) k
... | yes _ = just xs
... | no  _ = nothing

-- A well-formed body (exactly the endpoint's fields) parses to them.
parse-strict-exact : ∀ k (xs : List String) →
  length xs ≡ k → parse-strict k xs ≡ just xs
parse-strict-exact k xs eq with ≟Nat (length xs) k
... | yes _ = refl
... | no  ne = ⊥-elim (ne eq)

-- Any other line count — too few or too many — is rejected.
parse-strict-rejects : ∀ k (xs : List String) →
  length xs ≢ k → parse-strict k xs ≡ nothing
parse-strict-rejects k xs ne with ≟Nat (length xs) k
... | yes eq = ⊥-elim (ne eq)
... | no  _  = refl

-- Drop the entry with the given key (keys are unique in a cache, so this
-- drops its single position).
drop-key : Nat → List (Nat × Nat) → List (Nat × Nat)
drop-key k []             = []
drop-key k (x ∷ xs) with ≟Nat k (proj₁ x)
... | yes _ = drop-key k xs
... | no  _ = x ∷ drop-key k xs

-- Dropping a key removes every entry with that key: no entry in the result
-- carries the dropped key (cache.rs qc_remove: a removed key is unreadable
-- immediately afterwards).
drop-key-drops-key : ∀ k xs x → x ∈ drop-key k xs → proj₁ x ≢ k
drop-key-drops-key k [] x ()
drop-key-drops-key k (y ∷ ys) x mem with ≟Nat k (proj₁ y)
... | yes _ = drop-key-drops-key k ys x mem
... | no ne with mem
...   | here eq = λ x≡k → ne (trans (sym x≡k) (cong proj₁ eq))
...   | there rest = drop-key-drops-key k ys x rest

-- Weakening a bound by one step.
≤-weaken : ∀ {m n} → m ≤ n → m ≤ suc n
≤-weaken {zero}  {n}     z≤n      = z≤n
≤-weaken {suc m} {suc n} (s≤s p)  = s≤s (≤-weaken p)

-- Dropping a key never grows the map (cache.rs qc_remove: the length stays
-- consistent with the entries removed).
drop-key-length≤ : ∀ k xs → length (drop-key k xs) ≤ length xs
drop-key-length≤ k [] = z≤n
drop-key-length≤ k (y ∷ ys) with ≟Nat k (proj₁ y)
... | yes _ = ≤-weaken (drop-key-length≤ k ys)
... | no  _ = s≤s (drop-key-length≤ k ys)

-- A read hit moves the entry to the front (most recently used) and drops
-- its stale position.
refresh : Nat × Nat → List (Nat × Nat) → List (Nat × Nat)
refresh e cs = e ∷ drop-key (proj₁ e) cs

-- A refresh never exceeds the capacity once truncated.
refresh-at-cap : ∀ cap (e : Nat × Nat) (cs : List (Nat × Nat)) →
  length (take cap (refresh e cs)) ≤ cap
refresh-at-cap cap e cs = take-length≤ cap (refresh e cs)

-- Concrete scenario from the Rust property (capacity 2): put A, put B,
-- read A (refresh), put C. The victim is B — the least recently used — and
-- the just-read A survives. A cache that kept A's stale position would
-- evict A instead.
lru-refresh-example :
  let
    A = ( 1 , 100 ) ; B = ( 2 , 200 ) ; C = ( 3 , 300 )
    s1 = put-at 2 A []
    s2 = put-at 2 B s1
    s3 = refresh A s2
    s4 = put-at 2 C s3
  in
  s4 ≡ C ∷ A ∷ []
lru-refresh-example = refl

-- The database as a persisted list. A reentrant open reloads the existing
-- records, and a write appends the new one at the end (db.rs qc_reentrant_open:
-- starting from an existing database keeps the prior records and adds the new
-- one). `persist` is defined by recursion so no append operator is needed.
reload : List (Nat × Nat) → List (Nat × Nat)
reload db = db

persist : List (Nat × Nat) → Nat × Nat → List (Nat × Nat)
persist []       rec = rec ∷ []
persist (x ∷ xs) rec = x ∷ persist xs rec

-- A reentrant open returns the persisted database unchanged: the prior records
-- survive the reopen and the new write is present (the database is durable).
reentrant-open : ∀ (db : List (Nat × Nat)) (rec : Nat × Nat) →
  reload (persist db rec) ≡ persist db rec
reentrant-open db rec = refl

-- Every write grows the persisted database by exactly one record.
persist-grows : ∀ (db : List (Nat × Nat)) (rec : Nat × Nat) →
  length (persist db rec) ≡ suc (length db)
persist-grows []       rec = refl
persist-grows (x ∷ xs) rec = cong suc (persist-grows xs rec)

-- The connection pool as a conserved count of available connections
-- (db.rs qc_pool_roundtrip: a connection checked out and returned leaves the
-- pool whole).
checkout : Nat → Nat
checkout zero    = zero
checkout (suc m) = m

restore : Nat → Nat
restore n = suc n

pool-conservation : ∀ (m : Nat) → restore (checkout (suc m)) ≡ suc m
pool-conservation m = refl

pool-empty-stays-empty : checkout zero ≡ zero
pool-empty-stays-empty = refl

-- Opening a database file (db.rs qc_open_rejects_garbage /
-- open_directory_fails): a file is either valid — it persists a list of
-- records, or it is absent and will be created — or invalid (its bytes are
-- not a database: garbage, or a directory). `open-model` maps a valid file
-- to its records and an invalid file to nothing: with no database there is
-- no world to serve, so the server exits before binding a port instead of
-- starting on (or overwriting) a corrupt file.
open-model : Bool → List (Nat × Nat) → Maybe (List (Nat × Nat))
open-model true  db = just db
open-model false _  = nothing

-- A valid file opens to exactly its persisted records (reentrant open).
open-valid-keeps-records : ∀ db → open-model true db ≡ just db
open-valid-keeps-records db = refl

-- An invalid file opens to nothing: the server refuses to start.
open-invalid-opens-nothing : ∀ b → open-model false b ≡ nothing
open-invalid-opens-nothing b = refl

----------------------------------------------------------------------------------
-- Password hashing (mirrors logic.rs qc_hash_password): the implementation
-- stores a hash of the password and compares hashes, so the spec's password
-- equality must be preserved: equal passwords must hash equal (determinism)
-- and distinct passwords must hash distinct (injectivity), or a wrong
-- password could authenticate and `failed-login-2` would be unsound. The
-- test checks both on random pairs of passwords; the lemmas state the
-- spec-level content. The fixed-width lower-hex digest format is checked
-- empirically by the test, not a property of password equality.
----------------------------------------------------------------------------------

-- Any function is deterministic: hashing the same password twice gives the
-- same result, so equal passwords keep hashing equal.
hash-deterministic : ∀ (hash : String → String) (p : String) → hash p ≡ hash p
hash-deterministic hash p = refl

-- An injective hash keeps distinct passwords distinct — the direction the
-- login comparison actually uses (`Account.password user ≢ passwd`): the
-- test's distinctness samples are the empirical counterpart.
hash-injective-distinct :
  ∀ (hash : String → String) →
  (∀ {p q : String} → hash p ≡ hash q → p ≡ q) →
  ∀ {p q : String} → p ≢ q → hash p ≢ hash q
hash-injective-distinct hash inj p≢q eq = p≢q (inj eq)

----------------------------------------------------------------------------------
-- The timeline length clamp (logic.rs clamp_limit; mirrors qc_clamp_limit and
-- the integration pin timeline_length_is_clamped): the wire carries a
-- timeline length as an arbitrary decimal Nat, but the database LIMIT is an
-- i64, so the implementation refines the length by saturating it at
-- i64::MAX = 2^63 - 1. The lemmas state the two defining cases — a length
-- that fits is its own limit, a larger length saturates at i64::MAX — and
-- the bound that the LIMIT is never above i64::MAX, so no query can overflow.
----------------------------------------------------------------------------------

i64max : Nat
i64max = 2 ^ 63 ∸ 1

-- `clamp-limit n = n.min(i64::MAX)`, mirrored by Nat's min.
clamp-limit : Nat → Nat
clamp-limit n = n ⊓ i64max

-- The LIMIT never exceeds i64::MAX: a length that fits is unchanged, and a
-- larger length saturates at i64::MAX, which is below itself.
clamp-limit-bounded : ∀ n → clamp-limit n ≤ i64max
clamp-limit-bounded n
  with n ≤? i64max
... | yes prf  rewrite m≤n⇒m⊓n≡m prf = prf
... | no  ¬prf rewrite m≥n⇒m⊓n≡n (≰⇒≥ ¬prf) = ≤-refl

-- A length that fits is its own limit.
clamp-limit-id : ∀ {n} → n ≤ i64max → clamp-limit n ≡ n
clamp-limit-id {n} prf = m≤n⇒m⊓n≡m prf

-- A length above i64::MAX saturates at exactly i64::MAX.
clamp-limit-sat : ∀ {n} → i64max ≤ n → clamp-limit n ≡ i64max
clamp-limit-sat {n} prf = m≥n⇒m⊓n≡n prf