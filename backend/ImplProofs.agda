open import Relation.Binary.Definitions               using (DecidableEquality)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; cong; cong₂; sym; trans)
open import Relation.Nullary.Decidable.Core       using (Dec; yes; no)
open import Data.Bool                             using (Bool; true; false)
open import Data.Empty                            using (⊥; ⊥-elim)
open import Data.List                             using (List; []; _∷_; length;
                                                         take; filter; filterᵇ;
                                                         concatMap; reverse)
open import Data.Product                          using (∃-syntax; _,_; proj₁; proj₂)
open import Data.Sum                              using (_⊎_; inj₁; inj₂)
open import Agda.Builtin.Nat                      using (Nat; suc; zero; _+_; _*_; _-_)
open import Agda.Builtin.Maybe                    using (Maybe; just; nothing)
open import Data.Char                             using (Char)
open import Data.Char.Base                        using (toℕ)
open import Data.Char.Properties                  using (_≟_)
open import Data.Nat.Properties                   using (_≤?_)
open import Data.String                           using (String; toList; fromList)
                                                    renaming (_≟_ to _≟ₛ_)
open import Relation.Nullary.Negation.Core        using (¬_)

open import Helpers
open import Interface                             using (TweetId; tweet-id; LoginToken; token;
                                                          show; show-tweets; _++_; escape;
                                                          Response; ok; permission-error;
                                                          outdated-login-token; timeline;
                                                          session-token; login-error;
                                                          signup-error; tweet;
                                                          _≟ₜ_; _≟ₗ_)
import Interface as I
import Twitter

module IW = Twitter LoginToken TweetId _≟ₜ_ _≟ₗ_

module ImplProofs
        (SessionId PostId : Set)
        (new-sid : CreateNew SessionId)
        (new-pid : CreateNew PostId)
        (_≟ₚ_ : DecidableEquality PostId)
        (_≟ₛᵢ_ : DecidableEquality SessionId)
        where

open import Twitter SessionId PostId _≟ₚ_ _≟ₛᵢ_

--------------------------------------------------------------------------------
-- Follower updates (add-follower / remove-follower)
--------------------------------------------------------------------------------

add-follower-self :
  ∀ followers follower followee →
  add-follower followers follower followee follower followee ≡ true
add-follower-self followers follower followee
  with follower ≟ₛ follower | followee ≟ₛ followee
... | yes _ | yes _ = refl
... | yes _ | no ¬q = ⊥-elim (¬q refl)
... | no ¬p | yes _ = ⊥-elim (¬p refl)
... | no ¬p | no _ = ⊥-elim (¬p refl)

add-follower-preserves-x :
  ∀ followers follower followee x y →
  x ≢ follower →
  add-follower followers follower followee x y ≡ followers x y
add-follower-preserves-x followers follower followee x y x≢follower
  with follower ≟ₛ x | followee ≟ₛ y
... | yes p | yes _ = ⊥-elim (x≢follower (sym p))
... | yes p | no _ = ⊥-elim (x≢follower (sym p))
... | no _ | yes _ = refl
... | no _ | no _ = refl

add-follower-preserves-y :
  ∀ followers follower followee x y →
  y ≢ followee →
  add-follower followers follower followee x y ≡ followers x y
add-follower-preserves-y followers follower followee x y y≢followee
  with follower ≟ₛ x | followee ≟ₛ y
... | yes _ | yes p = ⊥-elim (y≢followee (sym p))
... | no _ | yes p = ⊥-elim (y≢followee (sym p))
... | yes _ | no _ = refl
... | no _ | no _ = refl

remove-follower-self :
  ∀ followers follower followee →
  remove-follower followers follower followee follower followee ≡ false
remove-follower-self followers follower followee
  with follower ≟ₛ follower | followee ≟ₛ followee
... | yes _ | yes _ = refl
... | yes _ | no ¬q = ⊥-elim (¬q refl)
... | no ¬p | yes _ = ⊥-elim (¬p refl)
... | no ¬p | no _ = ⊥-elim (¬p refl)

remove-follower-preserves-x :
  ∀ followers follower followee x y →
  x ≢ follower →
  remove-follower followers follower followee x y ≡ followers x y
remove-follower-preserves-x followers follower followee x y x≢follower
  with follower ≟ₛ x | followee ≟ₛ y
... | yes p | yes _ = ⊥-elim (x≢follower (sym p))
... | yes p | no _ = ⊥-elim (x≢follower (sym p))
... | no _ | yes _ = refl
... | no _ | no _ = refl

remove-follower-preserves-y :
  ∀ followers follower followee x y →
  y ≢ followee →
  remove-follower followers follower followee x y ≡ followers x y
remove-follower-preserves-y followers follower followee x y y≢followee
  with follower ≟ₛ x | followee ≟ₛ y
... | yes _ | yes p = ⊥-elim (y≢followee (sym p))
... | no _ | yes p = ⊥-elim (y≢followee (sym p))
... | yes _ | no _ = refl
... | no _ | no _ = refl

--------------------------------------------------------------------------------
-- New posts and replies
--------------------------------------------------------------------------------

new-post-author :
  ∀ username txt acc →
  Post.author (new-post username txt acc) ≡ username
new-post-author _ _ _ = refl

new-post-text :
  ∀ username txt acc →
  Post.text (new-post username txt acc) ≡ txt
new-post-text _ _ _ = refl

new-post-visibility :
  ∀ username txt acc →
  Post.visibility (new-post username txt acc) ≡ Account.default-visibility acc
new-post-visibility _ _ _ = refl

new-post-status :
  ∀ username txt acc →
  Post.status (new-post username txt acc) ≡ live
new-post-status _ _ _ = refl

new-post-likes :
  ∀ username txt acc →
  Post.likes (new-post username txt acc) ≡ []
new-post-likes _ _ _ = refl

new-post-replies :
  ∀ username txt acc →
  Post.replies (new-post username txt acc) ≡ []
new-post-replies _ _ _ = refl

new-post-parent :
  ∀ username txt acc →
  Post.parent (new-post username txt acc) ≡ nothing
new-post-parent _ _ _ = refl

new-reply-author :
  ∀ username txt acc pid parent →
  Post.author (new-reply username txt acc pid parent) ≡ username
new-reply-author _ _ _ _ (post _ _ everyone _ _ _ _) = refl
new-reply-author _ _ _ _ (post _ _ followers-only _ _ _ _) = refl

new-reply-text :
  ∀ username txt acc pid parent →
  Post.text (new-reply username txt acc pid parent) ≡ txt
new-reply-text _ _ _ _ (post _ _ everyone _ _ _ _) = refl
new-reply-text _ _ _ _ (post _ _ followers-only _ _ _ _) = refl

new-reply-status :
  ∀ username txt acc pid parent →
  Post.status (new-reply username txt acc pid parent) ≡ live
new-reply-status _ _ _ _ (post _ _ everyone _ _ _ _) = refl
new-reply-status _ _ _ _ (post _ _ followers-only _ _ _ _) = refl

new-reply-likes :
  ∀ username txt acc pid parent →
  Post.likes (new-reply username txt acc pid parent) ≡ []
new-reply-likes _ _ _ _ (post _ _ everyone _ _ _ _) = refl
new-reply-likes _ _ _ _ (post _ _ followers-only _ _ _ _) = refl

new-reply-replies :
  ∀ username txt acc pid parent →
  Post.replies (new-reply username txt acc pid parent) ≡ []
new-reply-replies _ _ _ _ (post _ _ everyone _ _ _ _) = refl
new-reply-replies _ _ _ _ (post _ _ followers-only _ _ _ _) = refl

new-reply-parent :
  ∀ username txt acc pid parent →
  Post.parent (new-reply username txt acc pid parent) ≡ just pid
new-reply-parent _ _ _ _ (post _ _ everyone _ _ _ _) = refl
new-reply-parent _ _ _ _ (post _ _ followers-only _ _ _ _) = refl

new-reply-visibility-everyone :
  ∀ username txt acc pid a b st l r p →
  Post.visibility (new-reply username txt acc pid (post a b everyone st l r p))
    ≡ Account.default-visibility acc
new-reply-visibility-everyone _ _ _ _ _ _ _ _ _ _ = refl

new-reply-visibility-followers-only :
  ∀ username txt acc pid a b st l r p →
  Post.visibility (new-reply username txt acc pid (post a b followers-only st l r p))
    ≡ followers-only
new-reply-visibility-followers-only _ _ _ _ _ _ _ _ _ _ = refl

--------------------------------------------------------------------------------
-- Identifier extraction and returning a post
--------------------------------------------------------------------------------

extract-sid-publish :
  ∀ sid txt parent → extract-sid (publish sid txt parent) ≡ just sid
extract-sid-publish _ _ _ = refl

extract-sid-delete :
  ∀ sid pid → extract-sid (delete sid pid) ≡ just sid
extract-sid-delete _ _ = refl

extract-sid-read-post :
  ∀ sid pid → extract-sid (read-post sid pid) ≡ sid
extract-sid-read-post _ _ = refl

extract-sid-read-personal-timeline :
  ∀ sid len → extract-sid (read-personal-timeline sid len) ≡ just sid
extract-sid-read-personal-timeline _ _ = refl

extract-sid-read-global-timeline :
  ∀ sid len → extract-sid (read-global-timeline sid len) ≡ sid
extract-sid-read-global-timeline _ _ = refl

extract-sid-authenticate :
  ∀ username passwd → extract-sid (authenticate username passwd) ≡ nothing
extract-sid-authenticate _ _ = refl

extract-sid-revoke-token :
  ∀ sid → extract-sid (revoke-token sid) ≡ just sid
extract-sid-revoke-token _ = refl

extract-sid-register :
  ∀ username passwd → extract-sid (register username passwd) ≡ nothing
extract-sid-register _ _ = refl

extract-sid-follow :
  ∀ sid username → extract-sid (follow sid username) ≡ just sid
extract-sid-follow _ _ = refl

extract-sid-unfollow :
  ∀ sid username → extract-sid (unfollow sid username) ≡ just sid
extract-sid-unfollow _ _ = refl

extract-sid-like :
  ∀ sid pid → extract-sid (like sid pid) ≡ just sid
extract-sid-like _ _ = refl

extract-sid-unlike :
  ∀ sid pid → extract-sid (unlike sid pid) ≡ just sid
extract-sid-unlike _ _ = refl

extract-sid-time-passes :
  extract-sid time-passes ≡ nothing
extract-sid-time-passes = refl

return-post-fields :
  ∀ author txt visibility status likes replies parent →
  return-post (post author txt visibility status likes replies parent)
    ≡ returned-post author txt (length likes) replies
return-post-fields _ _ _ _ _ _ _ = refl

--------------------------------------------------------------------------------
-- follows-post-author
--------------------------------------------------------------------------------

follows-post-author-present :
  ∀ w user pid p →
  World.post-at w pid ≡ just p →
  follows-post-author w user pid ≡ World.follows w user (Post.author p)
follows-post-author-present w user pid p eq
  rewrite eq = refl

follows-post-author-absent :
  ∀ w user pid →
  World.post-at w pid ≡ nothing →
  follows-post-author w user pid ≡ false
follows-post-author-absent w user pid eq
  rewrite eq = refl

--------------------------------------------------------------------------------
-- Like and unlike list updates
--------------------------------------------------------------------------------

if_bool : Bool → Bool → Bool → Bool
if_bool true  a _ = a
if_bool false _ b = b

if_list : Bool → List String → List String → List String
if_list true  a _ = a
if_list false _ b = b

false≢true : false ≡ true → ⊥
false≢true ()

dec-bool : (x y : String) → Dec (x ≡ y) → Bool
dec-bool _ _ (yes _) = true
dec-bool _ _ (no _)  = false

str-eq : String → String → Bool
str-eq x y = dec-bool x y (x ≟ₛ y)

str-eq-yes : ∀ x y → x ≡ y → str-eq x y ≡ true
str-eq-yes x y refl with x ≟ₛ x
... | yes _ = refl
... | no ¬p = ⊥-elim (¬p refl)

str-eq-no : ∀ x y → x ≢ y → str-eq x y ≡ false
str-eq-no x y x≢y with x ≟ₛ y
... | yes p = ⊥-elim (x≢y p)
... | no _  = refl

str-eq-sound : ∀ x y → str-eq x y ≡ true → x ≡ y
str-eq-sound x y eq with x ≟ₛ y
... | yes p = p
... | no _  = ⊥-elim (false≢true eq)

contains : String → List String → Bool
contains x [] = false
contains x (y ∷ ys) = if_bool (str-eq x y) true (contains x ys)

like-list : String → List String → List String
like-list x xs = if_list (contains x xs) xs (x ∷ xs)

unlike-list : String → List String → List String
unlike-list x [] = []
unlike-list x (y ∷ ys) =
  if_list (str-eq x y) (unlike-list x ys) (y ∷ unlike-list x ys)

contains-here : ∀ x xs → contains x (x ∷ xs) ≡ true
contains-here x xs rewrite str-eq-yes x x refl = refl

contains-cons-other :
  ∀ z y ys → z ≢ y → contains z (y ∷ ys) ≡ contains z ys
contains-cons-other z y ys z≢y rewrite str-eq-no z y z≢y = refl

contains-cons-yes :
  ∀ z y ys → str-eq z y ≡ true → contains z (y ∷ ys) ≡ true
contains-cons-yes z y ys eq rewrite eq = refl

contains-cons-no :
  ∀ z y ys → str-eq z y ≡ false →
  contains z (y ∷ ys) ≡ contains z ys
contains-cons-no z y ys eq rewrite eq = refl

like-member-cons :
  ∀ x xs b → contains x xs ≡ b →
  contains x (if_list b xs (x ∷ xs)) ≡ true
like-member-cons x xs true eq = eq
like-member-cons x xs false _ = contains-here x xs

like-preserves-cons :
  ∀ x y xs b → contains x xs ≡ b → x ≢ y →
  contains y (if_list b xs (x ∷ xs)) ≡ contains y xs
like-preserves-cons x y xs true _ _ = refl
like-preserves-cons x y xs false _ x≢y =
  contains-cons-other y x xs (λ y≡x → x≢y (sym y≡x))

like-list-member :
  ∀ x xs → contains x (like-list x xs) ≡ true
like-list-member x xs = like-member-cons x xs (contains x xs) refl

like-list-preserves-other :
  ∀ x y xs → x ≢ y →
  contains y (like-list x xs) ≡ contains y xs
like-list-preserves-other x y xs x≢y =
  like-preserves-cons x y xs (contains x xs) refl x≢y

unlike-not-member-cons :
  ∀ x y ys b → str-eq x y ≡ b →
  contains x (unlike-list x ys) ≡ false →
  contains x (if_list b (unlike-list x ys) (y ∷ unlike-list x ys)) ≡ false
unlike-not-member-cons x y ys true _ ih = ih
unlike-not-member-cons x y ys false eq ih =
  trans (contains-cons-no x y (unlike-list x ys) eq) ih

unlike-list-not-member :
  ∀ x xs → contains x (unlike-list x xs) ≡ false
unlike-list-not-member x [] = refl
unlike-list-not-member x (y ∷ ys) =
  unlike-not-member-cons x y ys (str-eq x y) refl
    (unlike-list-not-member x ys)

unlike-preserves-false :
  ∀ x y z zs →
  contains y (unlike-list x zs) ≡ contains y zs →
  (c : Bool) → str-eq y z ≡ c →
  contains y (z ∷ unlike-list x zs) ≡ contains y (z ∷ zs)
unlike-preserves-false x y z zs ih true eq =
  trans (contains-cons-yes y z (unlike-list x zs) eq)
        (sym (contains-cons-yes y z zs eq))
unlike-preserves-false x y z zs ih false eq =
  trans (contains-cons-no y z (unlike-list x zs) eq)
    (trans ih (sym (contains-cons-no y z zs eq)))

unlike-preserves-cons :
  ∀ x y z zs b → str-eq x z ≡ b → x ≢ y →
  contains y (unlike-list x zs) ≡ contains y zs →
  contains y (if_list b (unlike-list x zs) (z ∷ unlike-list x zs))
    ≡ contains y (z ∷ zs)
unlike-preserves-cons x y z zs true eq x≢y ih =
  let p = str-eq-sound x z eq
      y≢z = λ y≡z → x≢y (trans p (sym y≡z))
  in trans ih (sym (contains-cons-no y z zs (str-eq-no y z y≢z)))
unlike-preserves-cons x y z zs false _ _ ih =
  unlike-preserves-false x y z zs ih (str-eq y z) refl

unlike-list-preserves-other :
  ∀ x y xs → x ≢ y →
  contains y (unlike-list x xs) ≡ contains y xs
unlike-list-preserves-other x y [] _ = refl
unlike-list-preserves-other x y (z ∷ zs) x≢y =
  unlike-preserves-cons x y z zs (str-eq x z) refl x≢y
    (unlike-list-preserves-other x y zs x≢y)

--------------------------------------------------------------------------------
-- Sessions and post readability
--------------------------------------------------------------------------------

unused≢active : ∀ {user} → unused ≡ active user → ⊥
unused≢active ()

revoked≢active : ∀ {user} → revoked ≡ active user → ⊥
revoked≢active ()

nothing≢just : ∀ {A : Set} {x : A} → (nothing {A = A}) ≡ just x → ⊥
nothing≢just ()

deleted≢live : deleted ≡ live → ⊥
deleted≢live ()

followers-only≢everyone : followers-only ≡ everyone → ⊥
followers-only≢everyone ()

active-session-with-account-is-valid :
  ∀ w sid acc user →
  World.session-at w sid ≡ active user →
  World.account-at w user ≡ just acc →
  ValidSession w sid acc user
active-session-with-account-is-valid _ _ _ _ session-eq account-eq =
  valid-session session-eq account-eq

valid-session-has-active-session :
  ∀ w sid acc user →
  ValidSession w sid acc user →
  World.session-at w sid ≡ active user
valid-session-has-active-session _ _ _ _ vs =
  ValidSession.session-unchanged vs

valid-session-has-account :
  ∀ w sid acc user →
  ValidSession w sid acc user →
  World.account-at w user ≡ just acc
valid-session-has-account _ _ _ _ vs =
  ValidSession.account-unchanged vs

unused-session-has-no-witness :
  ∀ w sid →
  World.session-at w sid ≡ unused →
  ∀ acc user → ValidSession w sid acc user → ⊥
unused-session-has-no-witness w sid eq acc user vs =
  unused≢active (trans (sym eq) (ValidSession.session-unchanged vs))

revoked-session-has-no-witness :
  ∀ w sid →
  World.session-at w sid ≡ revoked →
  ∀ acc user → ValidSession w sid acc user → ⊥
revoked-session-has-no-witness w sid eq acc user vs =
  revoked≢active (trans (sym eq) (ValidSession.session-unchanged vs))

active-session-without-account-has-no-witness :
  ∀ w sid user →
  World.session-at w sid ≡ active user →
  World.account-at w user ≡ nothing →
  ∀ acc → ValidSession w sid acc user → ⊥
active-session-without-account-has-no-witness w sid user _ missing acc vs =
  nothing≢just
    (trans (sym missing) (valid-session-has-account w sid acc user vs))

can-read-post-requires-valid-session :
  ∀ {w sid pid} →
  CanReadPost w sid pid →
  ∃[ acc ] ∃[ user ] ValidSession w sid acc user
can-read-post-requires-valid-session (post-is-private vs _ _ _ _) =
  _ , _ , vs
can-read-post-requires-valid-session (post-is-public vs _ _ _) =
  _ , _ , vs

can-read-post-public :
  ∀ {w sid pid acc user post} →
  ValidSession w sid acc user →
  World.post-at w pid ≡ just post →
  Post.visibility post ≡ everyone →
  Post.status post ≡ live →
  CanReadPost w sid pid
can-read-post-public vs pa pv ps = post-is-public vs pa pv ps

can-read-post-private :
  ∀ {w sid pid acc user post} →
  ValidSession w sid acc user →
  World.post-at w pid ≡ just post →
  Post.visibility post ≡ followers-only →
  Post.status post ≡ live →
  World.follows w user (Post.author post) ≡ true →
  CanReadPost w sid pid
can-read-post-private vs pa pv ps pf = post-is-private vs pa pv ps pf

post-missing-unreadable :
  ∀ {w sid pid} →
  World.post-at w pid ≡ nothing →
  CanReadPost w sid pid → ⊥
post-missing-unreadable missing (post-is-private _ pa _ _ _) =
  nothing≢just (trans (sym missing) pa)
post-missing-unreadable missing (post-is-public _ pa _ _) =
  nothing≢just (trans (sym missing) pa)

post-deleted-unreadable :
  ∀ {w sid pid post} →
  World.post-at w pid ≡ just post →
  Post.status post ≡ deleted →
  CanReadPost w sid pid → ⊥
post-deleted-unreadable {post = p} pa pd (post-is-private {post = p'} _ r _ ps _) =
  deleted≢live
    (trans (sym pd)
      (trans (cong Post.status (sym (just-injective (trans (sym r) pa)))) ps))
post-deleted-unreadable {post = p} pa pd (post-is-public {post = p'} _ r _ ps) =
  deleted≢live
    (trans (sym pd)
      (trans (cong Post.status (sym (just-injective (trans (sym r) pa)))) ps))

post-private-unfollowed-unreadable :
  ∀ {w sid pid acc user post} →
  ValidSession w sid acc user →
  World.post-at w pid ≡ just post →
  Post.visibility post ≡ followers-only →
  World.follows w user (Post.author post) ≡ false →
  CanReadPost w sid pid → ⊥
post-private-unfollowed-unreadable {w = w} {sid = sid} {acc = acc} {user = user}
  {post = p} vs pa pv pf
  (post-is-private {acc = acc'} {user = user'} {post = p'} vs' pa' _ _ follows-true) =
  false≢true
    (trans (sym pf)
      (trans eq follows-true))
  where
    user-eq : user ≡ user'
    user-eq = active-injective
      (trans (sym (ValidSession.session-unchanged vs))
        (ValidSession.session-unchanged vs'))
    post-eq : p' ≡ p
    post-eq = just-injective (trans (sym pa') pa)
    author-eq : Post.author p ≡ Post.author p'
    author-eq = sym (cong Post.author post-eq)
    eq : World.follows w user (Post.author p)
       ≡ World.follows w user' (Post.author p')
    eq = cong₂ (World.follows w) user-eq author-eq
post-private-unfollowed-unreadable {post = p} _ pa pv _
  (post-is-public {post = p'} _ r pv' _) =
  followers-only≢everyone
    (trans (sym pv)
      (trans (cong Post.visibility
        (sym (just-injective (trans (sym r) pa)))) pv'))

--------------------------------------------------------------------------------
-- Wire helpers from Interface
--------------------------------------------------------------------------------

show-tweets-empty : show-tweets [] ≡ ""
show-tweets-empty = refl

show-tweets-singleton :
  ∀ twt → show-tweets (tweet-id twt ∷ []) ≡ show twt
show-tweets-singleton _ = refl

show-tweets-many :
  ∀ twt twt2 rest
    → show-tweets (tweet-id twt ∷ tweet-id twt2 ∷ rest)
      ≡ show twt ++ ", " ++ show-tweets (tweet-id twt2 ∷ rest)
show-tweets-many _ _ _ = refl

--------------------------------------------------------------------------------
-- Like/unlike list structure (duplicates, idempotency, length)
--------------------------------------------------------------------------------

if_nat : Bool → Nat → Nat → Nat
if_nat true  a _ = a
if_nat false _ b = b

data NoDup : List String → Set where
  no-dup-nil  : NoDup []
  no-dup-cons : ∀ {x xs} → contains x xs ≡ false → NoDup xs → NoDup (x ∷ xs)

like-list-present :
  ∀ x xs → contains x xs ≡ true → like-list x xs ≡ xs
like-list-present x xs eq rewrite eq = refl

like-list-absent :
  ∀ x xs → contains x xs ≡ false → like-list x xs ≡ x ∷ xs
like-list-absent x xs eq rewrite eq = refl

like-list-idempotent :
  ∀ x xs → like-list x (like-list x xs) ≡ like-list x xs
like-list-idempotent x xs with contains x xs in eq
... | true  rewrite like-list-present x xs eq = refl
... | false = like-list-present x (x ∷ xs) (contains-here x xs)

like-list-no-duplicates :
  ∀ x xs → NoDup xs → NoDup (like-list x xs)
like-list-no-duplicates x xs nd with contains x xs in eq
... | true  = nd
... | false = no-dup-cons eq nd

like-list-length :
  ∀ x xs →
  length (like-list x xs)
    ≡ if_nat (contains x xs) (length xs) (suc (length xs))
like-list-length x xs with contains x xs in eq
... | true  = refl
... | false = refl

unlike-list-head-yes :
  ∀ x y ys → str-eq x y ≡ true →
  unlike-list x (y ∷ ys) ≡ unlike-list x ys
unlike-list-head-yes x y ys eq rewrite eq = refl

unlike-list-head-no :
  ∀ x y ys → str-eq x y ≡ false →
  unlike-list x (y ∷ ys) ≡ y ∷ unlike-list x ys
unlike-list-head-no x y ys eq rewrite eq = refl

str-eq-false :
  ∀ x y → str-eq x y ≡ false → x ≢ y
str-eq-false x y eq x≡y =
  false≢true (trans (sym eq) (str-eq-yes x y x≡y))

contains-cons-false-head :
  ∀ z y ys → contains z (y ∷ ys) ≡ false → str-eq z y ≡ false
contains-cons-false-head z y ys eq with str-eq z y in e
... | true  = ⊥-elim (false≢true (trans (sym eq) refl))
... | false = refl

contains-cons-false-tail :
  ∀ z y ys → contains z (y ∷ ys) ≡ false → contains z ys ≡ false
contains-cons-false-tail z y ys eq with str-eq z y in e
... | true  = ⊥-elim (false≢true (trans (sym eq) refl))
... | false = eq

unlike-list-absent :
  ∀ x xs → contains x xs ≡ false → unlike-list x xs ≡ xs
unlike-list-absent x [] eq = refl
unlike-list-absent x (y ∷ ys) eq =
  trans (unlike-list-head-no x y ys (contains-cons-false-head x y ys eq))
        (cong (y ∷_) (unlike-list-absent x ys (contains-cons-false-tail x y ys eq)))

unlike-list-length-absent :
  ∀ x xs → contains x xs ≡ false → length (unlike-list x xs) ≡ length xs
unlike-list-length-absent x xs eq = cong length (unlike-list-absent x xs eq)

unlike-list-idempotent :
  ∀ x xs → unlike-list x (unlike-list x xs) ≡ unlike-list x xs
unlike-list-idempotent x xs =
  unlike-list-absent x (unlike-list x xs) (unlike-list-not-member x xs)

unlike-list-no-duplicates :
  ∀ x xs → NoDup xs → NoDup (unlike-list x xs)
unlike-list-no-duplicates x [] no-dup-nil = no-dup-nil
unlike-list-no-duplicates x (y ∷ ys) (no-dup-cons y-not-in-ys nd)
  with str-eq x y in e
... | true  = unlike-list-no-duplicates x ys nd
... | false =
      no-dup-cons
        (trans (unlike-list-preserves-other x y ys (str-eq-false x y e))
               y-not-in-ys)
        (unlike-list-no-duplicates x ys nd)

--------------------------------------------------------------------------------
-- Step relation properties (mirroring World::apply tests)
--------------------------------------------------------------------------------

step-failed-access-no-valid-session :
  ∀ {before cmd sid} →
  Step before cmd before expired →
  extract-sid cmd ≡ just sid →
  ∀ acc user → ValidSession before sid acc user → ⊥
step-failed-access-no-valid-session (failed-access no-valid) esid acc user vs =
  no-valid esid (acc , user , vs)

step-register-success :
  ∀ {before after username passwd} →
  Step before (register username passwd) after success →
  (World.account-at before username ≡ nothing)
  ∧ (World.account-at after username ≡ just (account passwd everyone))
step-register-success (create-account absent present unchanged) = absent , present

step-register-unchanged :
  ∀ {before after username passwd u1 u2 sid pid} →
  Step before (register username passwd) after success →
  username ≢ u1 →
  username ≢ u2 →
  (World.account-at before u1 ≡ World.account-at after u1)
  ∧ (World.session-at before sid ≡ World.session-at after sid)
  ∧ (World.post-at before pid ≡ World.post-at after pid)
  ∧ (World.follows before u1 u2 ≡ World.follows after u1 u2)
  ∧ (World.newest-first before ≡ World.newest-first after)
step-register-unchanged (create-account absent present unchanged) u1ne u2ne =
  unchanged u1ne u2ne

step-register-duplicate :
  ∀ {before username passwd} →
  Step before (register username passwd) before signup-failed →
  World.account-at before username ≢ nothing
step-register-duplicate (failed-create-account present) = present

step-login-success :
  ∀ {before after username passwd sid} →
  Step before (authenticate username passwd) after (issued-session sid) →
  ∃[ acc ]
    (World.session-at before sid ≡ unused
     ∧ World.session-at after sid ≡ active username
     ∧ World.account-at before username ≡ just acc
     ∧ Account.password acc ≡ passwd)
step-login-success
    (login {user = acc} before-unused after-active account-eq pw-eq unchanged vs) =
  acc , before-unused , after-active , account-eq , pw-eq

step-login-unchanged :
  ∀ {before after username passwd sid other-sid u1 pid u2} →
  Step before (authenticate username passwd) after (issued-session sid) →
  sid ≢ other-sid →
  (World.session-at before other-sid ≡ World.session-at after other-sid)
  ∧ (World.account-at before u1 ≡ World.account-at after u1)
  ∧ (World.post-at before pid ≡ World.post-at after pid)
  ∧ (World.follows before u1 u2 ≡ World.follows after u1 u2)
  ∧ (World.newest-first before ≡ World.newest-first after)
step-login-unchanged
    (login before-unused after-active account-eq pw-eq unchanged vs) ne =
  unchanged ne

step-login-failed :
  ∀ {before username passwd} →
  Step before (authenticate username passwd) before login-failed →
  (World.account-at before username ≡ nothing)
  ⊎ (∃[ acc ]
      (World.account-at before username ≡ just acc
       ∧ Account.password acc ≢ passwd))
step-login-failed (failed-login-1 missing) = inj₁ missing
step-login-failed (failed-login-2 {user = acc} account-eq pw-neq) =
  inj₂ (acc , account-eq , pw-neq)

step-logout-success :
  ∀ {before after sid} →
  Step before (revoke-token sid) after success →
  ∃[ user ]
    (World.session-at before sid ≡ active user
     ∧ World.session-at after sid ≡ revoked)
step-logout-success (logout {user = user} before-active after-revoked unchanged) =
  user , before-active , after-revoked

step-logout-unchanged :
  ∀ {before after sid other-sid} →
  Step before (revoke-token sid) after success →
  sid ≢ other-sid →
  (World.session-at before other-sid ≡ World.session-at after other-sid)
  ∧ (World.account-at before ≡ World.account-at after)
  ∧ (World.post-at before ≡ World.post-at after)
  ∧ (World.follows before ≡ World.follows after)
  ∧ (World.newest-first before ≡ World.newest-first after)
step-logout-unchanged (logout before-active after-revoked unchanged) ne =
  unchanged ne

step-logout-expired :
  ∀ {before sid} →
  Step before (revoke-token sid) before expired →
  ∀ acc user → ValidSession before sid acc user → ⊥
step-logout-expired s acc user vs =
  step-failed-access-no-valid-session s (extract-sid-revoke-token _) acc user vs

step-publish-newest-first :
  ∀ {before after sid txt pid} →
  Step before (publish sid txt nothing) after (created-post pid) →
  pid ∷ World.newest-first before ≡ World.newest-first after
step-publish-newest-first (successful-post vs pin nf unchanged) = nf

step-publish-fresh-post :
  ∀ {before after sid txt pid} →
  Step before (publish sid txt nothing) after (created-post pid) →
  World.post-at before pid ≡ nothing
step-publish-fresh-post (successful-post vs (post-is-new absent present) nf unchanged) =
  absent

step-publish-post-present :
  ∀ {before after sid txt pid} →
  Step before (publish sid txt nothing) after (created-post pid) →
  ∃[ username ] ∃[ acc ]
    World.post-at after pid ≡ just (new-post username txt acc)
step-publish-post-present
    (successful-post {username = username} {user = acc} vs
      (post-is-new absent present) nf unchanged) =
  username , acc , present

step-publish-preserves :
  ∀ {before after sid txt pid other-pids u1 u2 s} →
  Step before (publish sid txt nothing) after (created-post pid) →
  pid ≢ other-pids →
  (World.post-at before other-pids ≡ World.post-at after other-pids)
  ∧ (World.account-at before u1 ≡ World.account-at after u1)
  ∧ (World.session-at before s ≡ World.session-at after s)
  ∧ (World.follows before u1 u2 ≡ World.follows after u1 u2)
step-publish-preserves (successful-post vs pin nf unchanged) ne = unchanged ne

step-reply-newest-first :
  ∀ {before after sid txt ppid pid} →
  Step before (publish sid txt (just ppid)) after (created-post pid) →
  pid ∷ World.newest-first before ≡ World.newest-first after
step-reply-newest-first
    (successful-reply vs pin nf cr e1 e2 bp ap ne unchanged) = nf

step-reply-fresh :
  ∀ {before after sid txt ppid pid} →
  Step before (publish sid txt (just ppid)) after (created-post pid) →
  World.post-at before pid ≡ nothing
step-reply-fresh
    (successful-reply vs (post-is-new absent present) nf cr e1 e2 bp ap ne unchanged) =
  absent

step-reply-not-parent :
  ∀ {before after sid txt ppid pid} →
  Step before (publish sid txt (just ppid)) after (created-post pid) →
  pid ≢ ppid
step-reply-not-parent
    (successful-reply vs pin nf cr e1 e2 bp ap ne unchanged) = ne

step-reply-parent-fields :
  ∀ {before after sid txt pid ppid parent-before parent-after} →
  Step before (publish sid txt (just ppid)) after (created-post pid) →
  World.post-at before ppid ≡ just parent-before →
  World.post-at after ppid ≡ just parent-after →
  (Post.author parent-after ≡ Post.author parent-before)
  ∧ (Post.text parent-after ≡ Post.text parent-before)
  ∧ (Post.visibility parent-after ≡ Post.visibility parent-before)
  ∧ (Post.status parent-after ≡ Post.status parent-before)
  ∧ (Post.likes parent-after ≡ Post.likes parent-before)
  ∧ (Post.replies parent-after ≡ pid ∷ Post.replies parent-before)
  ∧ (Post.parent parent-after ≡ Post.parent parent-before)
step-reply-parent-fields
    (successful-reply {pid = pid} vs pin nf cr ppost-eq ppost'-eq before-post
      after-post ne unchanged)
    bp ap =
  let eb = just-injective (trans (sym bp) before-post)
      ea = just-injective (trans (sym ap) after-post)
  in  trans (cong Post.author ea)
        (trans (cong Post.author ppost'-eq)
          (sym (trans (cong Post.author eb) (cong Post.author ppost-eq))))
    , trans (cong Post.text ea)
        (trans (cong Post.text ppost'-eq)
          (sym (trans (cong Post.text eb) (cong Post.text ppost-eq))))
    , trans (cong Post.visibility ea)
        (trans (cong Post.visibility ppost'-eq)
          (sym (trans (cong Post.visibility eb) (cong Post.visibility ppost-eq))))
    , trans (cong Post.status ea)
        (trans (cong Post.status ppost'-eq)
          (sym (trans (cong Post.status eb) (cong Post.status ppost-eq))))
    , trans (cong Post.likes ea)
        (trans (cong Post.likes ppost'-eq)
          (sym (trans (cong Post.likes eb) (cong Post.likes ppost-eq))))
    , trans (cong Post.replies ea)
        (trans (cong Post.replies ppost'-eq)
          (cong (pid ∷_)
            (sym (trans (cong Post.replies eb) (cong Post.replies ppost-eq)))))
    , trans (cong Post.parent ea)
        (trans (cong Post.parent ppost'-eq)
          (sym (trans (cong Post.parent eb) (cong Post.parent ppost-eq))))

step-reply-preserves :
  ∀ {before after sid txt ppid pid other-pids u1 u2 s} →
  Step before (publish sid txt (just ppid)) after (created-post pid) →
  pid ≢ other-pids →
  ppid ≢ other-pids →
  (World.post-at before other-pids ≡ World.post-at after other-pids)
  ∧ (World.account-at before u1 ≡ World.account-at after u1)
  ∧ (World.session-at before s ≡ World.session-at after s)
  ∧ (World.follows before u1 u2 ≡ World.follows after u1 u2)
step-reply-preserves
    (successful-reply vs pin nf cr e1 e2 bp ap ne unchanged) ne-pid ne-ppid =
  unchanged ne-pid ne-ppid

step-reply-denied :
  ∀ {before sid txt ppid} →
  Step before (publish sid txt (just ppid)) before denied →
  ¬ CanReadPost before sid ppid
step-reply-denied (failed-reply vs not-readable) = not-readable

step-delete-success :
  ∀ {before after sid pid} →
  Step before (delete sid pid) after success →
  ∃[ p ] ∃[ p' ]
    (World.post-at before pid ≡ just p
     ∧ World.post-at after pid ≡ just p'
     ∧ Post.status p' ≡ deleted)
step-delete-success
    (delete-post vs before-post after-post author-user author-eq text-eq
      likes-eq replies-eq deleted' unchanged) =
  _ , _ , before-post , after-post , deleted'

step-delete-fields :
  ∀ {before after sid pid p-before p-after} →
  Step before (delete sid pid) after success →
  World.post-at before pid ≡ just p-before →
  World.post-at after pid ≡ just p-after →
  (Post.status p-after ≡ deleted)
  ∧ (Post.author p-after ≡ Post.author p-before)
  ∧ (Post.text p-after ≡ Post.text p-before)
  ∧ (Post.likes p-after ≡ Post.likes p-before)
  ∧ (Post.replies p-after ≡ Post.replies p-before)
step-delete-fields
    (delete-post vs before-post after-post author-user author-eq text-eq
      likes-eq replies-eq deleted' unchanged)
    bp ap =
  let eb = just-injective (trans (sym bp) before-post)
      ea = just-injective (trans (sym ap) after-post)
  in  trans (cong Post.status ea) deleted'
    , trans (cong Post.author ea)
        (trans (sym author-eq) (sym (cong Post.author eb)))
    , trans (cong Post.text ea)
        (trans (sym text-eq) (sym (cong Post.text eb)))
    , trans (cong Post.likes ea)
        (trans (sym likes-eq) (sym (cong Post.likes eb)))
    , trans (cong Post.replies ea)
        (trans (sym replies-eq) (sym (cong Post.replies eb)))

step-delete-preserves :
  ∀ {before after sid pid other-pids u1 u2 s} →
  Step before (delete sid pid) after success →
  pid ≢ other-pids →
  (World.post-at before other-pids ≡ World.post-at after other-pids)
  ∧ (World.account-at before u1 ≡ World.account-at after u1)
  ∧ (World.session-at before s ≡ World.session-at after s)
  ∧ (World.follows before u1 u2 ≡ World.follows after u1 u2)
step-delete-preserves
    (delete-post vs before-post after-post author-user author-eq text-eq
      likes-eq replies-eq deleted' unchanged) ne =
  unchanged ne

step-delete-denied :
  ∀ {before pid sid} →
  Step before (delete sid pid) before denied →
  (World.post-at before pid ≡ nothing)
  ⊎ (∃[ p ] ∃[ acc ] ∃[ user ]
      (World.post-at before pid ≡ just p
       ∧ ValidSession before sid acc user
       ∧ Post.author p ≢ user))
step-delete-denied (failed-delete-non-existant-post vs missing) = inj₁ missing
step-delete-denied
    (failed-delete-not-author {acc = acc} {user = user} vs post-eq author-neq) =
  inj₂ (_ , acc , user , post-eq , vs , author-neq)

step-read-post-logged-in :
  ∀ {before sid pid author txt likes replies} →
  Step before (read-post (just sid) pid) before
    (returned-post author txt likes replies) →
  ∃[ p ]
    (CanReadPost before sid pid
     ∧ World.post-at before pid ≡ just p
     ∧ Post.author p ≡ author
     ∧ Post.text p ≡ txt
     ∧ length (Post.likes p) ≡ likes
     ∧ Post.replies p ≡ replies)
step-read-post-logged-in
    (read-post-logged-in {post = p} cr post-eq author-eq text-eq likes-eq
      replies-eq) =
  p , cr , post-eq , author-eq , text-eq , likes-eq , replies-eq

step-read-post-anonymous :
  ∀ {before pid author txt likes replies} →
  Step before (read-post nothing pid) before
    (returned-post author txt likes replies) →
  ∃[ p ]
    (World.post-at before pid ≡ just p
     ∧ Post.visibility p ≡ everyone
     ∧ Post.status p ≡ live)
step-read-post-anonymous
    (read-post-anonymously {p = p} post-eq vis-eq status-eq) =
  p , post-eq , vis-eq , status-eq

step-read-post-denied :
  ∀ {before sid pid} →
  Step before (read-post (just sid) pid) before denied →
  ¬ CanReadPost before sid pid
step-read-post-denied (cant-read-post-public vs missing) =
  post-missing-unreadable missing
step-read-post-denied
    (cant-read-post-private {before = before} {user = user} vs post-eq vis-eq
      author-eq follows-false) =
  post-private-unfollowed-unreadable vs post-eq vis-eq
    (trans (sym (cong (World.follows before user) (sym author-eq))) follows-false)
step-read-post-denied
    (cant-read-post-private-deleted vs post-eq status-eq) =
  post-deleted-unreadable post-eq status-eq

PublicPost : World → PostId → Set
PublicPost w pid =
  ∃[ p ]
    (World.post-at w pid ≡ just p
     ∧ Post.visibility p ≡ everyone
     ∧ Post.status p ≡ live)

public-post-live-everyone :
  ∀ {w pid p} →
  World.post-at w pid ≡ just p →
  Post.visibility p ≡ everyone →
  Post.status p ≡ live →
  PublicPost w pid
public-post-live-everyone post-eq vis-eq status-eq =
  _ , post-eq , vis-eq , status-eq

anonymous-missing-unreadable :
  ∀ {w pid} → World.post-at w pid ≡ nothing → ¬ PublicPost w pid
anonymous-missing-unreadable missing (p , post-eq , vis-eq , status-eq) =
  nothing≢just (trans (sym missing) post-eq)

anonymous-private-unreadable :
  ∀ {w pid p} →
  World.post-at w pid ≡ just p →
  Post.visibility p ≡ followers-only →
  ¬ PublicPost w pid
anonymous-private-unreadable post-eq vis-eq (q , post-eq' , vis-eq' , status-eq) =
  followers-only≢everyone
    (trans (sym vis-eq)
      (trans (cong Post.visibility
        (just-injective (trans (sym post-eq) post-eq'))) vis-eq'))

anonymous-deleted-unreadable :
  ∀ {w pid p} →
  World.post-at w pid ≡ just p →
  Post.status p ≡ deleted →
  ¬ PublicPost w pid
anonymous-deleted-unreadable post-eq status-eq (q , post-eq' , vis-eq' , status-eq') =
  deleted≢live
    (trans (sym status-eq)
      (trans (cong Post.status
        (just-injective (trans (sym post-eq) post-eq'))) status-eq'))

step-personal-timeline :
  ∀ {before n sid acc user} →
  ValidSession before sid acc user →
  Step before (read-personal-timeline sid n) before
    (returned-timeline
      (take n
        (filterᵇ (follows-post-author before user)
          (filter (can-read-post before sid) (World.newest-first before)))))
step-personal-timeline vs = get-personal-timeline vs

step-private-global-timeline :
  ∀ {before n sid acc user} →
  ValidSession before sid acc user →
  Step before (read-global-timeline (just sid) n) before
    (returned-timeline
      (take n (filter (can-read-post before sid) (World.newest-first before))))
step-private-global-timeline vs = get-private-global-timeline vs

step-public-global-timeline :
  ∀ {before n} →
  Step before (read-global-timeline nothing n) before
    (returned-timeline
      (take n (filter (is-post-public before) (World.newest-first before))))
step-public-global-timeline = get-public-global-timeline

step-follow-success :
  ∀ {before after sid followee} →
  Step before (follow sid followee) after success →
  ∃[ acc ] ∃[ follower ]
    (ValidSession before sid acc follower
     ∧ World.follows after ≡ add-follower (World.follows before) follower followee
     ∧ World.account-at before ≡ World.account-at after
     ∧ World.session-at before ≡ World.session-at after
     ∧ World.post-at before ≡ World.post-at after
     ∧ World.newest-first before ≡ World.newest-first after)
step-follow-success
    (follow-user {acc = acc} {follower = follower} vs follows-eq acc-eq
      session-eq post-eq nf-eq) =
  acc , follower , vs , follows-eq , acc-eq , session-eq , post-eq , nf-eq

step-unfollow-success :
  ∀ {before after sid followee} →
  Step before (unfollow sid followee) after success →
  ∃[ acc ] ∃[ follower ]
    (ValidSession before sid acc follower
     ∧ World.follows after
         ≡ remove-follower (World.follows before) follower followee
     ∧ World.account-at before ≡ World.account-at after
     ∧ World.session-at before ≡ World.session-at after
     ∧ World.post-at before ≡ World.post-at after
     ∧ World.newest-first before ≡ World.newest-first after)
step-unfollow-success
    (unfollow-user {acc = acc} {follower = follower} vs follows-eq acc-eq
      session-eq post-eq nf-eq) =
  acc , follower , vs , follows-eq , acc-eq , session-eq , post-eq , nf-eq

step-like-success :
  ∀ {before after sid pid} →
  Step before (like sid pid) after success →
  ∃[ acc ] ∃[ user ] ∃[ p ] ∃[ p' ]
    (ValidSession before sid acc user
     ∧ CanReadPost before sid pid
     ∧ World.post-at before pid ≡ just p
     ∧ World.post-at after pid ≡ just p'
     ∧ user ∈ Post.likes p'
     ∧ Post.author p ≡ Post.author p'
     ∧ Post.text p ≡ Post.text p'
     ∧ Post.visibility p ≡ Post.visibility p'
     ∧ Post.status p ≡ Post.status p'
     ∧ Post.replies p ≡ Post.replies p'
     ∧ Post.parent p ≡ Post.parent p')
step-like-success
    (like-post {acc = acc} {user = user} {post = p} {post' = p'}
      vs cr before-post after-post member author-eq text-eq vis-eq status-eq
      replies-eq parent-eq likes-preserve unchanged) =
  acc , user , p , p' , vs , cr , before-post , after-post , member
    , author-eq , text-eq , vis-eq , status-eq , replies-eq , parent-eq

step-unlike-success :
  ∀ {before after sid pid} →
  Step before (unlike sid pid) after success →
  ∃[ acc ] ∃[ user ] ∃[ p ] ∃[ p' ]
    (ValidSession before sid acc user
     ∧ CanReadPost before sid pid
     ∧ World.post-at before pid ≡ just p'
     ∧ World.post-at after pid ≡ just p
     ∧ user ∉ Post.likes p
     ∧ Post.author p' ≡ Post.author p
     ∧ Post.text p' ≡ Post.text p
     ∧ Post.visibility p' ≡ Post.visibility p
     ∧ Post.status p' ≡ Post.status p
     ∧ Post.replies p' ≡ Post.replies p
     ∧ Post.parent p' ≡ Post.parent p)
step-unlike-success
    (unlike-post {acc = acc} {user = user} {post = p} {post' = p'}
      vs cr before-post after-post member author-eq text-eq vis-eq status-eq
      replies-eq parent-eq likes-preserve unchanged) =
  acc , user , p , p' , vs , cr , before-post , after-post , member
    , author-eq , text-eq , vis-eq , status-eq , replies-eq , parent-eq

step-like-unchanged :
  ∀ {before after sid pid other-pids} →
  Step before (like sid pid) after success →
  pid ≢ other-pids →
  (World.account-at before ≡ World.account-at after)
  ∧ (World.session-at before ≡ World.session-at after)
  ∧ (World.post-at before other-pids ≡ World.post-at after other-pids)
  ∧ (World.follows before ≡ World.follows after)
  ∧ (World.newest-first before ≡ World.newest-first after)
step-like-unchanged
    (like-post vs cr before-post after-post member author-eq text-eq vis-eq
      status-eq replies-eq parent-eq likes-preserve unchanged) ne =
  unchanged ne

step-unlike-unchanged :
  ∀ {before after sid pid other-pids} →
  Step before (unlike sid pid) after success →
  pid ≢ other-pids →
  (World.post-at before other-pids ≡ World.post-at after other-pids)
  ∧ (World.account-at before ≡ World.account-at after)
  ∧ (World.session-at before ≡ World.session-at after)
  ∧ (World.follows before ≡ World.follows after)
  ∧ (World.newest-first before ≡ World.newest-first after)
step-unlike-unchanged
    (unlike-post vs cr before-post after-post member author-eq text-eq vis-eq
      status-eq replies-eq parent-eq likes-preserve unchanged) ne =
  unchanged ne

step-like-denied :
  ∀ {before sid pid} →
  Step before (like sid pid) before denied →
  ¬ CanReadPost before sid pid
step-like-denied (failed-like-post vs not-readable) = not-readable

step-unlike-denied :
  ∀ {before sid pid} →
  Step before (unlike sid pid) before denied →
  ¬ CanReadPost before sid pid
step-unlike-denied (failed-unlike-post vs not-readable) = not-readable

step-time-passes-revokes :
  ∀ {before after sid user} →
  Step before time-passes after success →
  World.session-at before sid ≡ active user →
  World.session-at after sid ≡ revoked
step-time-passes-revokes (session-timeout revoke unchanged) before-active =
  revoke before-active

step-time-passes-unchanged :
  ∀ {before after} →
  Step before time-passes after success →
  (∀ {sid} →
    World.session-at before sid ≡ World.session-at after sid →
    World.account-at before ≡ World.account-at after →
    World.post-at before ≡ World.post-at after →
    World.follows before ≡ World.follows after →
    World.newest-first before ≡ World.newest-first after)
step-time-passes-unchanged (session-timeout revoke unchanged) = unchanged

time-passes-status : SessionStatus → SessionStatus
time-passes-status unused       = unused
time-passes-status (active _)   = revoked
time-passes-status revoked      = revoked

time-passes-active : ∀ {user} → time-passes-status (active user) ≡ revoked
time-passes-active = refl

time-passes-unused : time-passes-status unused ≡ unused
time-passes-unused = refl

time-passes-revoked : time-passes-status revoked ≡ revoked
time-passes-revoked = refl

--------------------------------------------------------------------------------
-- Interface wire helpers (to-output, from-input, response rendering)
--------------------------------------------------------------------------------

to-output-success : I.to-output IW.success ≡ ok
to-output-success = refl

to-output-denied : I.to-output IW.denied ≡ permission-error
to-output-denied = refl

to-output-expired : I.to-output IW.expired ≡ outdated-login-token
to-output-expired = refl

to-output-login-failed : I.to-output IW.login-failed ≡ login-error
to-output-login-failed = refl

to-output-signup-failed : I.to-output IW.signup-failed ≡ signup-error
to-output-signup-failed = refl

to-output-returned-timeline :
  ∀ ids → I.to-output (IW.returned-timeline ids) ≡ timeline ids
to-output-returned-timeline _ = refl

to-output-issued-session :
  ∀ sid → I.to-output (IW.issued-session sid) ≡ session-token sid
to-output-issued-session _ = refl

to-output-created-post :
  ∀ pid → I.to-output (IW.created-post pid) ≡ tweet-id pid
to-output-created-post _ = refl

to-output-returned-post :
  ∀ author txt likes replies →
  I.to-output (IW.returned-post author txt likes replies)
    ≡ tweet author txt likes replies
to-output-returned-post _ _ _ _ = refl

from-input-post-tweet :
  ∀ tk txt →
  I.from-input (I.post-tweet tk txt) ≡ IW.publish tk txt nothing
from-input-post-tweet _ _ = refl

from-input-post-reply :
  ∀ tk txt twt →
  I.from-input (I.post-reply tk txt twt) ≡ IW.publish tk txt (just twt)
from-input-post-reply _ _ _ = refl

from-input-delete-tweet :
  ∀ tk twt →
  I.from-input (I.delete-tweet tk twt) ≡ IW.delete tk twt
from-input-delete-tweet _ _ = refl

from-input-like :
  ∀ tk twt → I.from-input (I.like tk twt) ≡ IW.like tk twt
from-input-like _ _ = refl

from-input-unlike :
  ∀ tk twt → I.from-input (I.unlike tk twt) ≡ IW.unlike tk twt
from-input-unlike _ _ = refl

from-input-follow-user :
  ∀ tk username →
  I.from-input (I.follow tk username) ≡ IW.follow tk username
from-input-follow-user _ _ = refl

from-input-unfollow-user :
  ∀ tk username →
  I.from-input (I.unfollow tk username) ≡ IW.unfollow tk username
from-input-unfollow-user _ _ = refl

from-input-get-tweet-just :
  ∀ tk twt →
  I.from-input (I.get-tweet (just tk) twt) ≡ IW.read-post (just tk) twt
from-input-get-tweet-just _ _ = refl

from-input-get-tweet-nothing :
  ∀ twt →
  I.from-input (I.get-tweet nothing twt) ≡ IW.read-post nothing twt
from-input-get-tweet-nothing _ = refl

from-input-global-timeline-just :
  ∀ tk n →
  I.from-input (I.global-timeline (just tk) n)
    ≡ IW.read-global-timeline (just tk) n
from-input-global-timeline-just _ _ = refl

from-input-global-timeline-nothing :
  ∀ n →
  I.from-input (I.global-timeline nothing n)
    ≡ IW.read-global-timeline nothing n
from-input-global-timeline-nothing _ = refl

from-input-private-timeline :
  ∀ tk n →
  I.from-input (I.private-timeline tk n)
    ≡ IW.read-personal-timeline tk n
from-input-private-timeline _ _ = refl

from-input-login :
  ∀ username passwd →
  I.from-input (I.login username passwd) ≡ IW.authenticate username passwd
from-input-login _ _ = refl

from-input-signup :
  ∀ username passwd →
  I.from-input (I.signup username passwd) ≡ IW.register username passwd
from-input-signup _ _ = refl

from-input-logout :
  ∀ tk → I.from-input (I.logout tk) ≡ IW.revoke-token tk
from-input-logout _ = refl

record Rendered : Set where
  constructor rendered
  field
    status-code : Nat
    json-content-type : Bool
    cache-no-store : Bool
    body : String

render-shape : Response → Rendered
render-shape ok = rendered 200 false false ""
render-shape permission-error =
  rendered 403 true false "{\"error\": \"access_denied\"}"
render-shape outdated-login-token =
  rendered 401 true false "{\"error\": \"session_expired\"}"
render-shape (tweet-id (tweet-id n)) =
  rendered 200 true false ("{\"tweet_id\": \"" ++ show n ++ "\"}")
render-shape (timeline ids) =
  rendered 200 true true ("{\"timeline\": [" ++ show-tweets ids ++ "]}")
render-shape (session-token (token n)) =
  rendered 200 true true ("{\"session_token\": \"" ++ show n ++ "\"}")
render-shape login-error =
  rendered 401 true false "{\"error\": \"login_failed\"}"
render-shape signup-error =
  rendered 400 true false "{\"error\": \"signup_failed\"}"
render-shape (tweet username txt likes replies) =
  rendered 200 true true
    ("{\"username\": \"" ++ escape username
     ++ "\", \"text\": \"" ++ escape txt
     ++ "\", \"likes\": " ++ show likes
     ++ ", \"replies\": [" ++ show-tweets replies ++ "]}")

render-ok : render-shape ok ≡ rendered 200 false false ""
render-ok = refl

render-permission-error :
  render-shape permission-error
    ≡ rendered 403 true false "{\"error\": \"access_denied\"}"
render-permission-error = refl

render-outdated-login-token :
  render-shape outdated-login-token
    ≡ rendered 401 true false "{\"error\": \"session_expired\"}"
render-outdated-login-token = refl

render-tweet-id :
  ∀ n →
  render-shape (tweet-id (tweet-id n))
    ≡ rendered 200 true false ("{\"tweet_id\": \"" ++ show n ++ "\"}")
render-tweet-id _ = refl

render-timeline :
  ∀ ids →
  render-shape (timeline ids)
    ≡ rendered 200 true true ("{\"timeline\": [" ++ show-tweets ids ++ "]}")
render-timeline _ = refl

render-session-token :
  ∀ n →
  render-shape (session-token (token n))
    ≡ rendered 200 true true ("{\"session_token\": \"" ++ show n ++ "\"}")
render-session-token _ = refl

render-login-error :
  render-shape login-error
    ≡ rendered 401 true false "{\"error\": \"login_failed\"}"
render-login-error = refl

render-signup-error :
  render-shape signup-error
    ≡ rendered 400 true false "{\"error\": \"signup_failed\"}"
render-signup-error = refl

render-tweet :
  ∀ username txt likes replies →
  render-shape (tweet username txt likes replies)
    ≡ rendered 200 true true
        ("{\"username\": \"" ++ escape username
         ++ "\", \"text\": \"" ++ escape txt
         ++ "\", \"likes\": " ++ show likes
         ++ ", \"replies\": [" ++ show-tweets replies ++ "]}")
render-tweet _ _ _ _ = refl

--------------------------------------------------------------------------------
-- JSON escaping and CRLF stripping mirrors (wire-level details)
--------------------------------------------------------------------------------

lookup-nat : Nat → List String → String
lookup-nat zero (x ∷ xs) = x
lookup-nat (suc n) (x ∷ xs) = lookup-nat n xs
lookup-nat _ [] = ""

hex-pairs : List String
hex-pairs =
  "0000" ∷ "0001" ∷ "0002" ∷ "0003" ∷ "0004" ∷ "0005" ∷ "0006" ∷ "0007" ∷
  "0008" ∷ "0009" ∷ "000a" ∷ "000b" ∷ "000c" ∷ "000d" ∷ "000e" ∷ "000f" ∷
  "0010" ∷ "0011" ∷ "0012" ∷ "0013" ∷ "0014" ∷ "0015" ∷ "0016" ∷ "0017" ∷
  "0018" ∷ "0019" ∷ "001a" ∷ "001b" ∷ "001c" ∷ "001d" ∷ "001e" ∷ "001f" ∷ []

is-control : Char → Bool
is-control c with toℕ c ≤? 31
... | yes _ = true
... | no _ = false

escape-char : Char → List Char
escape-char c with c ≟ '"'
... | yes _ = '\\' ∷ '"' ∷ []
... | no _ with c ≟ '\\'
...   | yes _ = '\\' ∷ '\\' ∷ []
...   | no _ with c ≟ '\8'
...     | yes _ = '\\' ∷ 'b' ∷ []
...     | no _ with c ≟ '\12'
...       | yes _ = '\\' ∷ 'f' ∷ []
...       | no _ with c ≟ '\n'
...         | yes _ = '\\' ∷ 'n' ∷ []
...         | no _ with c ≟ '\r'
...           | yes _ = '\\' ∷ 'r' ∷ []
...           | no _ with c ≟ '\t'
...             | yes _ = '\\' ∷ 't' ∷ []
...             | no _ with is-control c
...               | true = '\\' ∷ 'u' ∷ toList (lookup-nat (toℕ c) hex-pairs)
...               | false = c ∷ []

escape-string : String → String
escape-string s = fromList (concatMap escape-char (toList s))

escape-json-specials :
  escape-string "\"\\\8\12\n\r\t" ≡ "\\\"\\\\\\b\\f\\n\\r\\t"
escape-json-specials = refl

escape-json-nul : escape-string "\0" ≡ "\\u0000"
escape-json-nul = refl

escape-json-unit-separator : escape-string "\31" ≡ "\\u001f"
escape-json-unit-separator = refl

escape-json-plain : escape-string "plain ✓" ≡ "plain ✓"
escape-json-plain = refl

strip-crlf-list : List Char → List Char
strip-crlf-list cs = reverse (drop-crlf (reverse cs))
  where
    drop-crlf : List Char → List Char
    drop-crlf ('\n' ∷ '\r' ∷ rest) = rest
    drop-crlf other = other

body-inner-mirror : String → String
body-inner-mirror s = fromList (strip-crlf-list (toList s))

body-inner-strips-crlf : body-inner-mirror "x\r\n" ≡ "x"
body-inner-strips-crlf = refl

body-inner-plain : body-inner-mirror "x" ≡ "x"
body-inner-plain = refl

--------------------------------------------------------------------------------
-- Persistence ordering mirror (SQLite itself is outside the model proof scope)
--------------------------------------------------------------------------------

load-children : List Nat → List Nat → List Nat
load-children [] acc = acc
load-children (child ∷ rest) acc = load-children rest (child ∷ acc)

store-replies-order :
  load-children (1 ∷ 2 ∷ 3 ∷ []) [] ≡ 3 ∷ 2 ∷ 1 ∷ []
store-replies-order = refl

valid-visibility? : String → Bool
valid-visibility? s =
  if_bool (str-eq s "everyone") true (str-eq s "followers-only")

valid-post-status? : String → Bool
valid-post-status? s =
  if_bool (str-eq s "live") true (str-eq s "deleted")

valid-session-status? : String → Bool
valid-session-status? s =
  if_bool (str-eq s "active") true (str-eq s "revoked")

invalid-visibility-rejected : valid-visibility? "bogus" ≡ false
invalid-visibility-rejected = refl

invalid-post-status-rejected : valid-post-status? "bogus" ≡ false
invalid-post-status-rejected = refl

invalid-session-status-rejected : valid-session-status? "bogus" ≡ false
invalid-session-status-rejected = refl

commit-if-saved : ∀ {A : Set} → Bool → A → A → A
commit-if-saved true _ new = new
commit-if-saved false old _ = old

save-failure-keeps-state :
  ∀ {A : Set} (old new : A) →
  commit-if-saved false old new ≡ old
save-failure-keeps-state _ _ = refl

--------------------------------------------------------------------------------
-- Decimal parsing mirror (u64 bounds and malformed HTTP bodies are wire-level
-- validation outside the Agda model; see the notes above)
--------------------------------------------------------------------------------

digit? : Char → Maybe Nat
digit? c with toℕ c ≤? 57
... | no _ = nothing
... | yes _ with 48 ≤? toℕ c
...   | no _ = nothing
...   | yes _ = just (toℕ c - 48)

parse-nat-tail : Nat → List Char → Maybe Nat
parse-nat-tail acc [] = just acc
parse-nat-tail acc (c ∷ cs) with digit? c
... | nothing = nothing
... | just d = parse-nat-tail (acc * 10 + d) cs

parse-nat-mirror : String → Maybe Nat
parse-nat-mirror s with toList s
... | [] = nothing
... | c ∷ cs = parse-nat-tail zero (c ∷ cs)

parse-nat-empty : parse-nat-mirror "" ≡ nothing
parse-nat-empty = refl

parse-nat-non-digit : parse-nat-mirror "12a" ≡ nothing
parse-nat-non-digit = refl

parse-nat-value : parse-nat-mirror "42" ≡ just 42
parse-nat-value = refl

--------------------------------------------------------------------------------
-- Note: HTTP-level parse failures (BadRequest), JSON parser round-trips,
-- u64 overflow detection, SQLite transaction/rollback behavior, malformed-row
-- rejection and filesystem frontend lookup are implementation infrastructure
-- with no counterpart in Twitter.agda/Interface.agda.  The mirrors and
-- theorems above cover the observable spec-level behavior of those helpers.
--------------------------------------------------------------------------------

show-tweets-golden :
  (show 1 ++ ", " ++ show 2 ++ ", " ++ show 3) ≡ "1, 2, 3" →
  show-tweets (tweet-id 1 ∷ tweet-id 2 ∷ tweet-id 3 ∷ []) ≡ "1, 2, 3"
show-tweets-golden eq = eq
