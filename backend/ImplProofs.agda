open import Relation.Binary.Definitions               using (DecidableEquality)

open import Helpers

-- Model of the backend (src/store.rs, src/wire.rs) and proofs that it refines
-- the specification.  Every unit test in the Rust code carries the name of the
-- theorem here that it samples, with - replaced by _.
module ImplProofs
        (SessionId PostId : Set)
        (new-sid : CreateNew SessionId)
        (new-pid : CreateNew PostId)
        (_≟ₚ_ : DecidableEquality PostId)
        (_≟ₛᵢ_ : DecidableEquality SessionId)
        where

open import Agda.Builtin.Bool
open import Agda.Builtin.Maybe
open import Agda.Builtin.Char                         using (Char)
open import Agda.Builtin.Nat                          using (Nat; _+_; _*_)
open import Agda.Builtin.Sigma

open import Data.Empty                                using (⊥-elim)
open import Data.Char.Properties                      using () renaming (_≟_ to _≟c_)
open import Data.Digit                                using (toDigits; fromDigits)
open import Data.Fin                                  using (Fin; toℕ)
open import Data.List                                 using (List; []; _∷_; _++_;
                                                             reverse; foldl; foldr;
                                                             length; take;
                                                             filter; filterᵇ)
open import Data.List.Properties                      using (reverse-++; reverse-foldl;
                                                             reverse-involutive;
                                                             unfold-reverse; ++-assoc)
open import Data.Nat.Properties                       using (+-comm)
open import Data.Product                              using (∃-syntax)
open import Data.String                               using (String)
                                                      renaming (_≟_ to _≟ₛ_)
open import Relation.Binary.PropositionalEquality     using (_≡_; _≢_; refl;
                                                             cong; sym; trans;
                                                             subst)
open import Relation.Nullary.Decidable.Core           using (Dec; yes; no; does)
open import Relation.Nullary.Negation.Core            using (¬_)

open import Twitter SessionId PostId _≟ₚ_ _≟ₛᵢ_

--------------------------------------------------------------------------------
--                                 THE MODEL                                  --
--------------------------------------------------------------------------------

-- What the database stores, seen as functions: a World without its proofs.
record Tables : Set where
  constructor tables
  field
    accounts : String → Maybe Account
    sessions : SessionId → SessionStatus
    posts    : PostId → Maybe Post
    follows  : String → String → Bool
    newest   : List PostId
open Tables

db : World → Tables
db w = tables (World.account-at w) (World.session-at w) (World.post-at w)
              (World.follows w) (World.newest-first w)

-- store::session_user
session-user : Tables → SessionId → Maybe (Σ String λ _ → Account)
session-user t sid with sessions t sid
... | unused   = nothing
... | revoked  = nothing
... | active u with accounts t u
...   | just acc = just (u , acc)
...   | nothing  = nothing

-- store::visible.  A viewer of `nothing` is an anonymous one.
visible-to : Tables → Maybe String → Post → Bool
visible-to t _        (post _ _ _              deleted _ _ _) = false
visible-to t _        (post _ _ everyone       live    _ _ _) = true
visible-to t nothing  (post _ _ followers-only live    _ _ _) = false
visible-to t (just u) (post a _ followers-only live    _ _ _) = follows t u a

visible : Tables → Maybe String → PostId → Bool
visible t viewer pid with posts t pid
... | just p  = visible-to t viewer p
... | nothing = false

-- store::visible_post
visible-post : Tables → Maybe String → PostId → Maybe Post
visible-post t viewer pid with posts t pid
... | nothing = nothing
... | just p with visible-to t viewer p
...   | true  = just p
...   | false = nothing

by-followed : Tables → String → PostId → Bool
by-followed t u pid with posts t pid
... | just p  = follows t u (Post.author p)
... | nothing = false

_&&_ : Bool → Bool → Bool
true  && b = b
false && _ = false

-- store::timeline
timeline : Tables → Maybe String → Nat → List PostId
timeline t viewer n = take n (filterᵇ (visible t viewer) (newest t))

personal-timeline : Tables → String → Nat → List PostId
personal-timeline t u n =
  take n (filterᵇ (λ p → visible t (just u) p && by-followed t u p) (newest t))

-- INSERT OR IGNORE INTO likes / DELETE FROM likes
insert-like : String → List String → List String
insert-like u []       = u ∷ []
insert-like u (x ∷ xs) with u ≟ₛ x
... | yes _ = x ∷ xs
... | no  _ = x ∷ insert-like u xs

remove-like : String → List String → List String
remove-like u []       = []
remove-like u (x ∷ xs) with u ≟ₛ x
... | yes _ = remove-like u xs
... | no  _ = x ∷ remove-like u xs

set : {A B : Set} → DecidableEquality A → A → B → (A → B) → A → B
set _≟_ k v f x with k ≟ x
... | yes _ = v
... | no  _ = f x

set-post : PostId → Post → Tables → Tables
set-post pid p t = record t { posts = set _≟ₚ_ pid (just p) (posts t) }

insert-post : PostId → Post → Tables → Tables
insert-post pid p t = record (set-post pid p t) { newest = pid ∷ newest t }

add-reply : PostId → Post → Post
add-reply pid p = record p { replies = pid ∷ Post.replies p }

set-likes : (List String → List String) → Post → Post
set-likes f p = record p { likes = f (Post.likes p) }

set-session : SessionId → SessionStatus → Tables → Tables
set-session sid s t = record t { sessions = set _≟ₛᵢ_ sid s (sessions t) }

revoke : SessionStatus → SessionStatus
revoke unused     = unused
revoke (active _) = revoked
revoke revoked    = revoked

Out : Set
Out = Σ Tables λ _ → Result

-- store::run, given the session and post ids the database would hand out next.
-- Each command first resolves the session and then acts on its owner.
run-as : PostId → Tables → SessionId → Command → String → Account → Out
run-as new t _ (publish _ txt nothing) u acc =
  insert-post new (new-post u txt acc) t , created-post new
run-as new t _ (publish _ txt (just ppid)) u acc with visible-post t (just u) ppid
... | nothing = t , denied
... | just p  =
  set-post ppid (add-reply new p) (insert-post new (new-reply u txt acc ppid p) t)
  , created-post new
run-as _ t _ (delete _ pid) u _ with posts t pid
... | nothing = t , denied
... | just p with Post.author p ≟ₛ u
...   | yes _ = set-post pid (record p { status = deleted }) t , success
...   | no  _ = t , denied
run-as _ t _ (read-post _ pid) u _ with visible-post t (just u) pid
... | nothing = t , denied
... | just p  = t , return-post p
run-as _ t _ (read-personal-timeline _ n) u _ =
  t , returned-timeline (personal-timeline t u n)
run-as _ t _ (read-global-timeline _ n) u _ =
  t , returned-timeline (timeline t (just u) n)
run-as _ t sid (revoke-token _) _ _ = set-session sid revoked t , success
run-as _ t _ (follow _ v) u _ =
  record t { follows = add-follower (follows t) u v } , success
run-as _ t _ (unfollow _ v) u _ =
  record t { follows = remove-follower (follows t) u v } , success
run-as _ t _ (like _ pid) u _ with visible-post t (just u) pid
... | nothing = t , denied
... | just p  = set-post pid (set-likes (insert-like u) p) t , success
run-as _ t _ (unlike _ pid) u _ with visible-post t (just u) pid
... | nothing = t , denied
... | just p  = set-post pid (set-likes (remove-like u) p) t , success
run-as _ t _ (authenticate _ _) _ _ = t , expired -- carries no session
run-as _ t _ (register _ _)     _ _ = t , expired -- carries no session
run-as _ t _ time-passes        _ _ = t , expired -- carries no session

run-anon : SessionId → Tables → Command → Out
run-anon _ t (read-post _ pid) with visible-post t nothing pid
... | nothing = t , expired
... | just p  = t , return-post p
run-anon _ t (read-global-timeline _ n) =
  t , returned-timeline (timeline t nothing n)
run-anon new t (authenticate u pw) with accounts t u
... | nothing = t , login-failed
... | just acc with Account.password acc ≟ₛ pw
...   | yes _ = set-session new (active u) t , issued-session new
...   | no  _ = t , login-failed
run-anon _ t (register u pw) with accounts t u
... | just _  = t , signup-failed
... | nothing =
  record t { accounts = set _≟ₛ_ u (just (account pw everyone)) (accounts t) }
  , success
run-anon _ t time-passes = record t { sessions = λ s → revoke (sessions t s) } , success
run-anon _ t _           = t , expired -- carries a session

run : SessionId → PostId → Tables → Command → Out
run new-s new-p t cmd with extract-sid cmd
... | nothing = run-anon new-s t cmd
... | just sid with session-user t sid
...   | nothing        = t , expired
...   | just (u , acc) = run-as new-p t sid cmd u acc

--------------------------------------------------------------------------------
--                                   LEMMAS                                   --
--------------------------------------------------------------------------------

set-same : {A B : Set} (_≟_ : DecidableEquality A) (k : A) {v : B} {f : A → B} →
  set _≟_ k v f k ≡ v
set-same _≟_ k with k ≟ k
... | yes _ = refl
... | no ¬p = ⊥-elim (¬p refl)

set-other : {A B : Set} (_≟_ : DecidableEquality A) {k x : A} {v : B} {f : A → B} →
  k ≢ x → set _≟_ k v f x ≡ f x
set-other _≟_ {k} {x} k≢x with k ≟ x
... | yes p = ⊥-elim (k≢x p)
... | no  _ = refl

nothing≢just : {A : Set} {x : A} → nothing ≢ just x
nothing≢just ()

data SessionView (w : World) (sid : SessionId) :
    Maybe (Σ String λ _ → Account) → Set where
  valid   : ∀ {u acc} → ValidSession w sid acc u → SessionView w sid (just (u , acc))
  invalid : ¬ (∃[ acc ] ∃[ u ] ValidSession w sid acc u) → SessionView w sid nothing

-- store::session_user finds exactly the valid sessions.
session-user-valid : (w : World) (sid : SessionId) →
  SessionView w sid (session-user (db w) sid)
session-user-valid w sid with World.session-at w sid in p
... | unused  = invalid λ { (_ , _ , valid-session s _) → case-unused (trans (sym p) s) }
  where case-unused : ∀ {u} → unused ≢ active u
        case-unused ()
... | revoked = invalid λ { (_ , _ , valid-session s _) → case-revoked (trans (sym p) s) }
  where case-revoked : ∀ {u} → revoked ≢ active u
        case-revoked ()
... | active u with World.account-at w u in q
...   | just acc = valid (valid-session p q)
...   | nothing  =
  ⊥-elim (nothing≢just (trans (sym q) (snd (World.only-valid-sessions w p))))

same-user : ∀ {w sid u v acc acc'} →
  ValidSession w sid acc u → ValidSession w sid acc' v → u ≡ v
same-user a b = active-injective
  (trans (sym (ValidSession.session-unchanged a)) (ValidSession.session-unchanged b))

-- store::visible is the specification's CanReadPost ...
visible-sound : ∀ (w : World) {sid acc u} pid → ValidSession w sid acc u →
  visible (db w) (just u) pid ≡ true → CanReadPost w sid pid
visible-sound w {u = u} pid vs e with World.post-at w pid in p
... | just (post _ _ everyone       live _ _ _) = post-is-public vs p refl refl
... | just (post _ _ followers-only live _ _ _) = post-is-private vs p refl refl e
visible-sound w pid vs () | just (post _ _ _ deleted _ _ _)
visible-sound w pid vs () | nothing

visible-complete : ∀ (w : World) {sid acc u} pid → ValidSession w sid acc u →
  CanReadPost w sid pid → visible (db w) (just u) pid ≡ true
visible-complete w pid vs (post-is-private {post = post _ _ _ _ _ _ _} vs' p refl refl f)
  with refl ← same-user vs vs' rewrite p = f
visible-complete w pid vs (post-is-public {post = post _ _ _ _ _ _ _} vs' p refl refl)
  rewrite p = refl

bool-dec : ∀ {ℓ} {P : Set ℓ} {b : Bool} →
  (b ≡ true → P) → (P → b ≡ true) → (d : Dec P) → b ≡ does d
bool-dec {b = true}  _ _ (yes _) = refl
bool-dec {b = true}  f _ (no ¬p) = ⊥-elim (¬p (f refl))
bool-dec {b = false} _ g (yes p) = g p
bool-dec {b = false} _ _ (no _)  = refl

visible-correct : ∀ (w : World) {sid acc u} pid → ValidSession w sid acc u →
  visible (db w) (just u) pid ≡ does (can-read-post w sid pid)
visible-correct w {sid} pid vs =
  bool-dec (visible-sound w pid vs) (visible-complete w pid vs) (can-read-post w sid pid)

-- ... and, for anonymous viewers, is-post-public.
visible-anonymous-correct : ∀ (w : World) pid →
  visible (db w) nothing pid ≡ does (is-post-public w pid)
visible-anonymous-correct w pid = bool-dec sound complete (is-post-public w pid)
  where
  Public = ∃[ p ] World.post-at w pid ≡ just p
                ∧ Post.visibility p ≡ everyone ∧ Post.status p ≡ live
  sound : visible (db w) nothing pid ≡ true → Public
  sound e with World.post-at w pid
  ... | just p@(post _ _ everyone live _ _ _) = p , refl , refl , refl
  sound () | just (post _ _ followers-only live    _ _ _)
  sound () | just (post _ _ _              deleted _ _ _)
  sound () | nothing
  complete : Public → visible (db w) nothing pid ≡ true
  complete (post _ _ _ _ _ _ _ , p , refl , refl) rewrite p = refl

data PostView (w : World) (sid : SessionId) (pid : PostId) : Maybe Post → Set₁ where
  readable : ∀ {a txt v ls rs par} → CanReadPost w sid pid →
    World.post-at w pid ≡ just (post a txt v live ls rs par) →
    PostView w sid pid (just (post a txt v live ls rs par))
  unreadable : ¬ CanReadPost w sid pid → PostView w sid pid nothing

visible-post-view : ∀ (w : World) {sid acc u} pid → ValidSession w sid acc u →
  PostView w sid pid (visible-post (db w) (just u) pid)
visible-post-view w {u = u} pid vs
  with World.post-at w pid in p | visible-sound w pid vs | visible-complete w pid vs
... | nothing | _ | g = unreadable λ c → false≢true (g c)
  where false≢true : false ≢ true
        false≢true ()
... | just (post _ _ _ deleted _ _ _) | _ | g = unreadable λ c → false≢true (g c)
  where false≢true : false ≢ true
        false≢true ()
... | just (post _ _ everyone live _ _ _) | f | _ = readable (f refl) p
... | just (post a _ followers-only live _ _ _) | f | g with World.follows w u a
...   | true  = readable (f refl) p
...   | false = unreadable λ c → false≢true (g c)
  where false≢true : false ≢ true
        false≢true ()

filter-cong : ∀ {ℓ} {A : Set} {P : A → Set ℓ} (P? : ∀ x → Dec (P x)) {f : A → Bool} →
  (∀ x → f x ≡ does (P? x)) → ∀ xs → filterᵇ f xs ≡ filter P? xs
filter-cong P? e [] = refl
filter-cong P? {f} e (x ∷ xs) with f x | does (P? x) | e x
... | true  | _ | refl = cong (x ∷_) (filter-cong P? e xs)
... | false | _ | refl = filter-cong P? e xs

-- One SQL WHERE with two conditions is the specification's two nested filters.
filter-&& : {A : Set} (f g : A → Bool) → ∀ xs →
  filterᵇ (λ x → f x && g x) xs ≡ filterᵇ g (filterᵇ f xs)
filter-&& f g [] = refl
filter-&& f g (x ∷ xs) with f x
... | false = filter-&& f g xs
... | true with g x
...   | true  = cong (x ∷_) (filter-&& f g xs)
...   | false = filter-&& f g xs

filterᵇ-cong : {A : Set} {f g : A → Bool} → (∀ x → f x ≡ g x) →
  ∀ xs → filterᵇ f xs ≡ filterᵇ g xs
filterᵇ-cong e [] = refl
filterᵇ-cong {f = f} {g} e (x ∷ xs) with f x | g x | e x
... | true  | _ | refl = cong (x ∷_) (filterᵇ-cong e xs)
... | false | _ | refl = filterᵇ-cong e xs

by-followed-correct : ∀ (w : World) u pid →
  by-followed (db w) u pid ≡ follows-post-author w u pid
by-followed-correct w u pid with World.post-at w pid
... | just _  = refl
... | nothing = refl

insert-like-in : ∀ u ls → u ∈ insert-like u ls
insert-like-in u [] = here
insert-like-in u (x ∷ xs) with u ≟ₛ x
... | yes refl = here
... | no  _ = there (insert-like-in u xs)

insert-like-keeps : ∀ {u v} ls → v ∈ ls → v ∈ insert-like u ls
insert-like-keeps {u} (x ∷ xs) m with u ≟ₛ x
... | yes _ = m
insert-like-keeps (x ∷ xs) here      | no _ = here
insert-like-keeps (x ∷ xs) (there m) | no _ = there (insert-like-keeps xs m)

insert-like-only : ∀ {u v} ls → u ≢ v → v ∈ insert-like u ls → v ∈ ls
insert-like-only [] u≢v here = ⊥-elim (u≢v refl)
insert-like-only {u} (x ∷ xs) u≢v m with u ≟ₛ x
... | yes _ = m
insert-like-only (x ∷ xs) u≢v here      | no _ = here
insert-like-only (x ∷ xs) u≢v (there m) | no _ = there (insert-like-only xs u≢v m)

remove-like-out : ∀ u ls → u ∉ remove-like u ls
remove-like-out u (x ∷ xs) m with u ≟ₛ x
... | yes _ = remove-like-out u xs m
remove-like-out u (x ∷ xs) here      | no ¬p = ¬p refl
remove-like-out u (x ∷ xs) (there m) | no _  = remove-like-out u xs m

remove-like-only : ∀ {u v} ls → v ∈ remove-like u ls → v ∈ ls
remove-like-only {u} (x ∷ xs) m with u ≟ₛ x
... | yes _ = there (remove-like-only xs m)
remove-like-only (x ∷ xs) here      | no _ = here
remove-like-only (x ∷ xs) (there m) | no _ = there (remove-like-only xs m)

remove-like-keeps : ∀ {u v} ls → u ≢ v → v ∈ ls → v ∈ remove-like u ls
remove-like-keeps {u} (x ∷ xs) u≢v m with u ≟ₛ x
remove-like-keeps (x ∷ xs) u≢v here      | yes q = ⊥-elim (u≢v q)
remove-like-keeps (x ∷ xs) u≢v (there m) | yes _ = remove-like-keeps xs u≢v m
remove-like-keeps (x ∷ xs) u≢v here      | no _  = here
remove-like-keeps (x ∷ xs) u≢v (there m) | no _  = there (remove-like-keeps xs u≢v m)

--------------------------------------------------------------------------------
--                                 REFINEMENT                                 --
--------------------------------------------------------------------------------

-- A command either leaves the world alone, or produces tables such that every
-- world they represent is one the specification allows.
data Outcome (before : World) (cmd : Command) : Out → Set₁ where
  same    : ∀ {r} → Step before cmd before r → Outcome before cmd (db before , r)
  changed : ∀ {t r} → (∀ {after} → db after ≡ t → Step before cmd after r) →
            Outcome before cmd (t , r)

-- The hypotheses on the fresh ids are what store::fresh_token and AUTOINCREMENT
-- provide.
Refines : Command → Set₁
Refines cmd = ∀ {before new-s new-p} →
  World.session-at before new-s ≡ unused →
  World.post-at before new-p ≡ nothing →
  Outcome before cmd (run new-s new-p (db before) cmd)

expired-step : ∀ {w cmd sid} → extract-sid cmd ≡ just sid →
  ¬ (∃[ acc ] ∃[ u ] ValidSession w sid acc u) → Step w cmd w expired
expired-step {w} e ¬vs = failed-access λ e' →
  subst (λ s → ¬ (∃[ acc ] ∃[ u ] ValidSession w s acc u))
        (just-injective (trans (sym e) e')) ¬vs

module _ {after : World} {t : Tables} (e : db after ≡ t) where
  at-post : ∀ p → World.post-at after p ≡ posts t p
  at-post p = cong (λ t → posts t p) e
  at-account : ∀ u → World.account-at after u ≡ accounts t u
  at-account u = cong (λ t → accounts t u) e
  at-session : ∀ s → World.session-at after s ≡ sessions t s
  at-session s = cong (λ t → sessions t s) e
  at-follows : ∀ u v → World.follows after u v ≡ follows t u v
  at-follows u v = cong (λ t → follows t u v) e

publish-refines : ∀ sid txt parent → Refines (publish sid txt parent)
publish-refines sid txt nothing {w} {_} {new} _ fresh
  with session-user (db w) sid | session-user-valid w sid
... | _ | invalid ¬vs = same (expired-step refl ¬vs)
... | just (_ , acc) | valid vs = changed λ {after} e →
  successful-post {user = acc} vs
    (post-is-new fresh (trans (at-post {after} e _) (set-same _≟ₚ_ new)))
    (sym (cong newest e))
    (λ {p} {u1} {u2} {s} new≢p →
        sym (trans (at-post {after} e _) (set-other _≟ₚ_ new≢p))
      , sym (at-account {after} e u1)
      , sym (at-session {after} e s)
      , sym (at-follows {after} e u1 u2))
publish-refines sid txt (just ppid) {w} {_} {new} _ fresh
  with session-user (db w) sid | session-user-valid w sid
... | _ | invalid ¬vs = same (expired-step refl ¬vs)
... | just (u , acc) | valid vs
  with visible-post (db w) (just u) ppid | visible-post-view w ppid vs
...   | _ | unreadable ¬r = same (failed-reply vs ¬r)
...   | _ | readable r p = changed λ {after} e →
  successful-reply {user = acc} vs
    (post-is-new fresh
      (trans (at-post {after} e _)
        (trans (set-other _≟ₚ_ ppid≢new) (set-same _≟ₚ_ new))))
    (sym (cong newest e))
    r refl refl p
    (trans (at-post {after} e _) (set-same _≟ₚ_ ppid))
    (λ q → ppid≢new (sym q))
    (λ {o} {u1} {u2} {s} new≢o ppid≢o →
        sym (trans (at-post {after} e _)
              (trans (set-other _≟ₚ_ ppid≢o) (set-other _≟ₚ_ new≢o)))
      , sym (at-account {after} e u1)
      , sym (at-session {after} e s)
      , sym (at-follows {after} e u1 u2))
  where
  ppid≢new : ppid ≢ new
  ppid≢new refl = nothing≢just (trans (sym fresh) p)

delete-refines : ∀ sid pid → Refines (delete sid pid)
delete-refines sid pid {w} _ _
  with session-user (db w) sid | session-user-valid w sid
... | _ | invalid ¬vs = same (expired-step refl ¬vs)
... | just (u , _) | valid vs with World.post-at w pid in p
...   | nothing = same (failed-delete-non-existant-post vs p)
...   | just q with Post.author q ≟ₛ u
...     | no  ¬a = same (failed-delete-not-author vs p ¬a)
...     | yes a  = changed λ {after} e →
  delete-post vs p (trans (at-post {after} e _) (set-same _≟ₚ_ pid))
    a refl refl refl refl refl
    (λ {o} {u1} {u2} {s} pid≢o →
        sym (trans (at-post {after} e _) (set-other _≟ₚ_ pid≢o))
      , sym (at-account {after} e u1)
      , sym (at-session {after} e s)
      , sym (at-follows {after} e u1 u2))

cannot-read : ∀ w {sid acc u} pid → ValidSession w sid acc u →
  ¬ CanReadPost w sid pid → Step w (read-post (just sid) pid) w denied
cannot-read w {u = u} pid vs ¬r with World.post-at w pid in p
... | nothing = cant-read-post-public vs p
... | just (post _ _ _ deleted _ _ _) = cant-read-post-private-deleted vs p refl
... | just (post _ _ everyone live _ _ _) = ⊥-elim (¬r (post-is-public vs p refl refl))
... | just (post a _ followers-only live _ _ _) with World.follows w u a in f
...   | true  = ⊥-elim (¬r (post-is-private vs p refl refl f))
...   | false = cant-read-post-private vs p refl refl f

read-post-refines : ∀ viewer pid → Refines (read-post viewer pid)
read-post-refines (just sid) pid {w} _ _
  with session-user (db w) sid | session-user-valid w sid
... | _ | invalid ¬vs = same (expired-step refl ¬vs)
... | just (u , _) | valid vs
  with visible-post (db w) (just u) pid | visible-post-view w pid vs
...   | _ | readable r p  = same (read-post-logged-in r p refl refl refl refl)
...   | _ | unreadable ¬r = same (cannot-read w pid vs ¬r)
-- The specification has no `denied` for anonymous readers; the only step it
-- leaves them is failed-access, hence `expired`.
read-post-refines nothing pid {w} _ _ with World.post-at w pid in p
... | nothing = same (failed-access λ ())
... | just (post _ _ _              deleted _ _ _) = same (failed-access λ ())
... | just (post _ _ followers-only live    _ _ _) = same (failed-access λ ())
... | just (post _ _ everyone       live    _ _ _) = same (read-post-anonymously p refl refl)

read-personal-timeline-refines : ∀ sid n → Refines (read-personal-timeline sid n)
read-personal-timeline-refines sid n {w} _ _
  with session-user (db w) sid | session-user-valid w sid
... | _ | invalid ¬vs = same (expired-step refl ¬vs)
... | just (u , _) | valid vs =
  same (subst (λ ps → Step w (read-personal-timeline sid n) w (returned-timeline (take n ps)))
              (sym agree) (get-personal-timeline vs))
  where
  agree : filterᵇ (λ p → visible (db w) (just u) p && by-followed (db w) u p)
                  (World.newest-first w)
        ≡ filterᵇ (follows-post-author w u)
                  (filter (can-read-post w sid) (World.newest-first w))
  agree = trans (filter-&& (visible (db w) (just u)) (by-followed (db w) u) (World.newest-first w))
         (trans (cong (filterᵇ (by-followed (db w) u))
                  (filter-cong (can-read-post w sid) (λ p → visible-correct w p vs) (World.newest-first w)))
                (filterᵇ-cong (by-followed-correct w u) (filter (can-read-post w sid) (World.newest-first w))))

read-global-timeline-refines : ∀ viewer n → Refines (read-global-timeline viewer n)
read-global-timeline-refines nothing n {w} _ _ =
  same (subst (λ ps → Step w (read-global-timeline nothing n) w (returned-timeline (take n ps)))
              (sym (filter-cong (is-post-public w) (visible-anonymous-correct w) (World.newest-first w)))
              get-public-global-timeline)
read-global-timeline-refines (just sid) n {w} _ _
  with session-user (db w) sid | session-user-valid w sid
... | _ | invalid ¬vs = same (expired-step refl ¬vs)
... | _ | valid vs =
  same (subst (λ ps → Step w (read-global-timeline (just sid) n) w (returned-timeline (take n ps)))
              (sym (filter-cong (can-read-post w sid) (λ p → visible-correct w p vs) (World.newest-first w)))
              (get-private-global-timeline vs))

authenticate-refines : ∀ u pw → Refines (authenticate u pw)
authenticate-refines u pw {w} {new} fresh _ with World.account-at w u in a
... | nothing  = same (failed-login-1 a)
... | just acc with Account.password acc ≟ₛ pw
...   | no  ¬p = same (failed-login-2 a ¬p)
...   | yes p  = changed λ {after} e →
  let active-now = trans (at-session {after} e _) (set-same _≟ₛᵢ_ new) in
  login fresh active-now a p
    (λ {s} {pid} {u1} {u2} new≢s →
        sym (trans (at-session {after} e _) (set-other _≟ₛᵢ_ new≢s))
      , sym (at-account {after} e u1)
      , sym (at-post {after} e pid)
      , sym (at-follows {after} e u1 u2)
      , sym (cong newest e))
    (valid-session active-now (trans (at-account {after} e u) a))

revoke-token-refines : ∀ sid → Refines (revoke-token sid)
revoke-token-refines sid {w} _ _
  with session-user (db w) sid | session-user-valid w sid
... | _ | invalid ¬vs = same (expired-step refl ¬vs)
... | _ | valid vs = changed λ {after} e →
  logout (ValidSession.session-unchanged vs)
    (trans (at-session {after} e _) (set-same _≟ₛᵢ_ sid))
    (λ sid≢s →
        sym (trans (at-session {after} e _) (set-other _≟ₛᵢ_ sid≢s))
      , sym (cong accounts e)
      , sym (cong posts e)
      , sym (cong follows e)
      , sym (cong newest e))

register-refines : ∀ u pw → Refines (register u pw)
register-refines u pw {w} _ _ with World.account-at w u in a
... | just _  = same (failed-create-account λ n → nothing≢just (trans (sym n) a))
... | nothing = changed λ {after} e →
  create-account a (trans (at-account {after} e _) (set-same _≟ₛ_ u))
    (λ {s} {pid} {u1} {u2} u≢u1 _ →
        sym (trans (at-account {after} e _) (set-other _≟ₛ_ u≢u1))
      , sym (at-session {after} e s)
      , sym (at-post {after} e pid)
      , sym (at-follows {after} e u1 u2)
      , sym (cong newest e))

follow-refines : ∀ sid v → Refines (follow sid v)
follow-refines sid v {w} _ _
  with session-user (db w) sid | session-user-valid w sid
... | _ | invalid ¬vs = same (expired-step refl ¬vs)
... | _ | valid vs = changed λ e →
  follow-user vs (cong follows e) (sym (cong accounts e)) (sym (cong sessions e))
    (sym (cong posts e)) (sym (cong newest e))

unfollow-refines : ∀ sid v → Refines (unfollow sid v)
unfollow-refines sid v {w} _ _
  with session-user (db w) sid | session-user-valid w sid
... | _ | invalid ¬vs = same (expired-step refl ¬vs)
... | _ | valid vs = changed λ e →
  unfollow-user vs (cong follows e) (sym (cong accounts e)) (sym (cong sessions e))
    (sym (cong posts e)) (sym (cong newest e))

like-refines : ∀ sid pid → Refines (like sid pid)
like-refines sid pid {w} _ _
  with session-user (db w) sid | session-user-valid w sid
... | _ | invalid ¬vs = same (expired-step refl ¬vs)
... | just (u , _) | valid vs
  with visible-post (db w) (just u) pid | visible-post-view w pid vs
...   | _ | unreadable ¬r = same (failed-like-post vs ¬r)
...   | _ | readable {ls = ls} r p = changed λ {after} e →
  like-post vs r p (trans (at-post {after} e _) (set-same _≟ₚ_ pid))
    (insert-like-in u ls) refl refl refl refl refl refl
    (λ u≢v → insert-like-keeps ls , λ v∉ v∈ → v∉ (insert-like-only ls u≢v v∈))
    (λ pid≢o →
        sym (cong accounts e)
      , sym (cong sessions e)
      , sym (trans (at-post {after} e _) (set-other _≟ₚ_ pid≢o))
      , sym (cong follows e)
      , sym (cong newest e))

unlike-refines : ∀ sid pid → Refines (unlike sid pid)
unlike-refines sid pid {w} _ _
  with session-user (db w) sid | session-user-valid w sid
... | _ | invalid ¬vs = same (expired-step refl ¬vs)
... | just (u , _) | valid vs
  with visible-post (db w) (just u) pid | visible-post-view w pid vs
...   | _ | unreadable ¬r = same (failed-unlike-post vs ¬r)
...   | _ | readable {ls = ls} r p = changed λ {after} e →
  unlike-post vs r p (trans (at-post {after} e _) (set-same _≟ₚ_ pid))
    (remove-like-out u ls) refl refl refl refl refl refl
    (λ u≢v → remove-like-only ls , λ v∉ v∈ → v∉ (remove-like-keeps ls u≢v v∈))
    (λ pid≢o →
        sym (trans (at-post {after} e _) (set-other _≟ₚ_ pid≢o))
      , sym (cong accounts e)
      , sym (cong sessions e)
      , sym (cong follows e)
      , sym (cong newest e))

time-passes-refines : Refines time-passes
time-passes-refines = λ _ _ → changed λ {after} e →
  session-timeout
    (λ {s} a → trans (at-session {after} e s) (cong revoke a))
    (λ _ _ _ _ → sym (cong newest e))

-- All of the above: whatever is asked of it, the backend takes a step that the
-- specification allows.
run-refines : ∀ cmd → Refines cmd
run-refines (publish sid txt parent)        = publish-refines sid txt parent
run-refines (delete sid pid)                = delete-refines sid pid
run-refines (read-post viewer pid)          = read-post-refines viewer pid
run-refines (read-personal-timeline sid n)  = read-personal-timeline-refines sid n
run-refines (read-global-timeline viewer n) = read-global-timeline-refines viewer n
run-refines (authenticate u pw)             = authenticate-refines u pw
run-refines (revoke-token sid)              = revoke-token-refines sid
run-refines (register u pw)                 = register-refines u pw
run-refines (follow sid v)                  = follow-refines sid v
run-refines (unfollow sid v)                = unfollow-refines sid v
run-refines (like sid pid)                  = like-refines sid pid
run-refines (unlike sid pid)                = unlike-refines sid pid
run-refines time-passes                     = time-passes-refines

--------------------------------------------------------------------------------
--                                THE WIRE FORMAT                             --
--------------------------------------------------------------------------------

Str : Set
Str = List Char

crlf : Str
crlf = '\r' ∷ '\n' ∷ []

-- unlines-crlf for the one, two and three field bodies of to-request
frame₁ : Str → Str
frame₁ a = a ++ crlf

frame₂ : Str → Str → Str
frame₂ a b = a ++ crlf ++ b ++ crlf

frame₃ : Str → Str → Str → Str
frame₃ a b c = a ++ crlf ++ b ++ crlf ++ c ++ crlf

-- Split around the first occurrence of the two characters p q.
split-on : (p q : Char) → Str → Maybe (Σ Str λ _ → Str)
split-on p q [] = nothing
split-on p q (_ ∷ []) = nothing
split-on p q (c ∷ d ∷ cs) with c ≟c p | d ≟c q | split-on p q (d ∷ cs)
... | yes _ | yes _ | _              = just ([] , cs)
... | _     | _     | just (l , r)   = just (c ∷ l , r)
... | _     | _     | nothing        = nothing

-- str::split_once("\r\n")
split-first : Str → Maybe (Σ Str λ _ → Str)
split-first = split-on '\r' '\n'

-- str::rsplit_once("\r\n")
split-last : Str → Maybe (Σ Str λ _ → Str)
split-last s with split-on '\n' '\r' (reverse s)
... | just (l , r) = just (reverse r , reverse l)
... | nothing      = nothing

-- str::strip_suffix("\r\n")
unterminate : Str → Maybe Str
unterminate s with split-last s
... | just (l , []) = just l
... | just (_ , _ ∷ _) = nothing
... | nothing = nothing

-- wire::one_field, wire::two_fields and wire::three_fields
one-field : Str → Maybe Str
one-field = unterminate

two-fields : Str → Maybe (Σ Str λ _ → Str)
two-fields s with unterminate s
... | nothing = nothing
... | just s' = split-first s'

three-fields : Str → Maybe (Σ Str λ _ → Σ Str λ _ → Str)
three-fields s with two-fields s
... | nothing = nothing
... | just (a , bc) with split-last bc
...   | nothing      = nothing
...   | just (b , c) = just (a , b , c)

data Lacks (p : Char) : Str → Set where
  []  : Lacks p []
  _∷_ : ∀ {c cs} → c ≢ p → Lacks p cs → Lacks p (c ∷ cs)

split-on-hit : ∀ p q l r → Lacks p l → split-on p q (l ++ p ∷ q ∷ r) ≡ just (l , r)
split-on-hit p q [] r [] with p ≟c p | q ≟c q
... | yes _ | yes _ = refl
... | no ¬e | _     = ⊥-elim (¬e refl)
... | yes _ | no ¬e = ⊥-elim (¬e refl)
split-on-hit p q (c ∷ []) r (c≢p ∷ []) with c ≟c p | split-on-hit p q [] r []
... | yes e | _ = ⊥-elim (c≢p e)
... | no _  | ih rewrite ih = refl
split-on-hit p q (c ∷ d ∷ l) r (c≢p ∷ ls) with c ≟c p | split-on-hit p q (d ∷ l) r ls
... | yes e | _ = ⊥-elim (c≢p e)
... | no _  | ih rewrite ih = refl

lacks-++ : ∀ {p xs ys} → Lacks p xs → Lacks p ys → Lacks p (xs ++ ys)
lacks-++ []       m = m
lacks-++ (n ∷ ns) m = n ∷ lacks-++ ns m

lacks-reverse : ∀ {p xs} → Lacks p xs → Lacks p (reverse xs)
lacks-reverse [] = []
lacks-reverse {p} {x ∷ xs} (n ∷ ns) =
  subst (Lacks p) (sym (unfold-reverse x xs)) (lacks-++ (lacks-reverse ns) (n ∷ []))

split-last-hit : ∀ l r → Lacks '\n' r → split-last (l ++ crlf ++ r) ≡ just (l , r)
split-last-hit l r nr
  rewrite trans (reverse-++ l (crlf ++ r))
         (trans (cong (_++ reverse l) (reverse-++ crlf r))
                (++-assoc (reverse r) ('\n' ∷ '\r' ∷ []) (reverse l)))
        | split-on-hit '\n' '\r' (reverse r) (reverse l) (lacks-reverse nr)
        | reverse-involutive l | reverse-involutive r = refl

-- Text ending the body may hold anything, line breaks included.
one-field-correct : ∀ a → one-field (frame₁ a) ≡ just a
one-field-correct a rewrite split-last-hit a [] [] = refl

two-fields-correct : ∀ a b → Lacks '\r' a → two-fields (frame₂ a b) ≡ just (a , b)
two-fields-correct a b na
  rewrite sym (++-assoc a (crlf ++ b) crlf)
        | one-field-correct (a ++ crlf ++ b)
        | split-on-hit '\r' '\n' a b na = refl

three-fields-correct : ∀ a b c → Lacks '\r' a → Lacks '\n' c →
  three-fields (frame₃ a b c) ≡ just (a , b , c)
three-fields-correct a b c na nc
  rewrite sym (++-assoc b (crlf ++ c) crlf)
        | two-fields-correct a (b ++ crlf ++ c) na
        | split-last-hit b c nc = refl

-- wire::parse_nat, most significant digit first.  The Rust version saturates at
-- the end of the integer type, where no id is ever issued.
parse-nat : List (Fin 10) → Nat
parse-nat = foldl (λ n d → n * 10 + toℕ d) 0

show-nat : Nat → List (Fin 10)
show-nat n = reverse (fst (toDigits 10 n))

parse-nat-correct : ∀ n → parse-nat (show-nat n) ≡ n
parse-nat-correct n = trans (reverse-foldl _ 0 (fst (toDigits 10 n)))
                     (trans (value (fst (toDigits 10 n))) (snd (toDigits 10 n)))
  where
  value : ∀ ds → foldr (λ d n → n * 10 + toℕ d) 0 ds ≡ fromDigits ds
  value [] = refl
  value (d ∷ ds) = trans (cong (λ m → m * 10 + toℕ d) (value ds))
                         (+-comm (fromDigits ds * 10) (toℕ d))

--------------------------------------------------------------------------------
--                              WHEN ACCESS FAILS                             --
--------------------------------------------------------------------------------

-- failed-access holds vacuously of every command that carries no session, so
-- the refinement alone would let register always answer `expired`.  It does not:
data Unserved (w : World) : Command → Set₁ where
  no-session : ∀ {cmd sid} → extract-sid cmd ≡ just sid →
    ¬ (∃[ acc ] ∃[ u ] ValidSession w sid acc u) → Unserved w cmd
  not-public : ∀ {pid} →
    ¬ (∃[ p ] World.post-at w pid ≡ just p
            ∧ Post.visibility p ≡ everyone ∧ Post.status p ≡ live) →
    Unserved w (read-post nothing pid)

private
  run-as-serves : ∀ w new sid cmd u acc → extract-sid cmd ≡ just sid →
    snd (run-as new (db w) sid cmd u acc) ≢ expired
  run-as-serves w new sid (publish _ _ nothing) u acc _ ()
  run-as-serves w new sid (publish _ _ (just ppid)) u acc _ e
    with visible-post (db w) (just u) ppid | e
  ... | nothing | ()
  ... | just _  | ()
  run-as-serves w new sid (delete _ pid) u acc _ e with World.post-at w pid
  run-as-serves w new sid (delete _ pid) u acc _ () | nothing
  ... | just p with Post.author p ≟ₛ u | e
  ...   | yes _ | ()
  ...   | no _  | ()
  run-as-serves w new sid (read-post _ pid) u acc _ e
    with visible-post (db w) (just u) pid | e
  ... | nothing | ()
  ... | just (post _ _ _ _ _ _ _) | ()
  run-as-serves w new sid (read-personal-timeline _ _) u acc _ ()
  run-as-serves w new sid (read-global-timeline _ _) u acc _ ()
  run-as-serves w new sid (revoke-token _) u acc _ ()
  run-as-serves w new sid (follow _ _) u acc _ ()
  run-as-serves w new sid (unfollow _ _) u acc _ ()
  run-as-serves w new sid (like _ pid) u acc _ e
    with visible-post (db w) (just u) pid | e
  ... | nothing | ()
  ... | just _  | ()
  run-as-serves w new sid (unlike _ pid) u acc _ e
    with visible-post (db w) (just u) pid | e
  ... | nothing | ()
  ... | just _  | ()

expired-justified : ∀ w new-s new-p cmd →
  snd (run new-s new-p (db w) cmd) ≡ expired → Unserved w cmd
expired-justified w new-s new-p cmd e with extract-sid cmd in x
expired-justified w new-s new-p cmd e | just sid
  with session-user (db w) sid | session-user-valid w sid
... | _ | invalid ¬vs = no-session x ¬vs
... | just (u , acc) | valid _ = ⊥-elim (run-as-serves w new-p sid cmd u acc x e)
expired-justified w new-s new-p (read-post nothing pid) e | nothing
  with World.post-at w pid in p
... | nothing = not-public λ { (_ , q , _) → nothing≢just (trans (sym p) q) }
... | just (post _ _ _ deleted _ _ _) = not-public λ { (_ , q , _ , s) →
  live≢deleted (trans (sym s) (cong Post.status (just-injective (trans (sym q) p)))) }
  where live≢deleted : live ≢ deleted
        live≢deleted ()
... | just (post _ _ followers-only live _ _ _) = not-public λ { (_ , q , v , _) →
  everyone≢private (trans (sym v) (cong Post.visibility (just-injective (trans (sym q) p)))) }
  where everyone≢private : everyone ≢ followers-only
        everyone≢private ()
expired-justified w new-s new-p (read-post nothing pid) () | nothing
  | just (post _ _ everyone live _ _ _)
expired-justified w new-s new-p (authenticate u pw) e | nothing with World.account-at w u
expired-justified w new-s new-p (authenticate u pw) () | nothing | nothing
... | just acc with Account.password acc ≟ₛ pw | e
...   | yes _ | ()
...   | no _  | ()
expired-justified w new-s new-p (register u pw) e | nothing with World.account-at w u | e
... | nothing | ()
... | just _  | ()
expired-justified w new-s new-p (read-global-timeline nothing _) () | nothing
expired-justified w new-s new-p time-passes () | nothing
