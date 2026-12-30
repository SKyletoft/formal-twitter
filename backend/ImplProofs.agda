open import Relation.Binary.Definitions               using (DecidableEquality)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; cong; cong₂; sym; trans)
open import Relation.Nullary.Decidable.Core       using (Dec; yes; no)
open import Data.Bool                             using (Bool; true; false)
open import Data.Empty                            using (⊥; ⊥-elim)
open import Data.List                             using (List; []; _∷_; length)
open import Agda.Builtin.Nat                      using (Nat)
open import Agda.Builtin.Maybe                    using (just; nothing)
open import Data.String                           using (String)
                                                    renaming (_≟_ to _≟ₛ_)

open import Helpers
open import Interface                             using (TweetId; tweet-id; show;
                                                          show-tweets; _++_)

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
