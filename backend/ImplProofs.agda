open import Agda.Builtin.Bool                       using (Bool; true; false)
open import Agda.Builtin.Maybe                      using (Maybe; just; nothing)
open import Agda.Builtin.Nat                        using (Nat)
open import Agda.Builtin.String                     using (String)

open import Data.Empty                              using (⊥; ⊥-elim)
open import Data.Nat.Base                           using (zero; suc; _≤_; z≤n; s≤s)
open import Data.String                             using (String)
                                                    renaming (_≟_ to _≟ₛ_)
open import Level                                  using (Level)
open import Data.List                               using (List; []; _∷_; length;
                                                          filter; filterᵇ; take)
open import Data.Product                            using (Σ; _,_; proj₁; proj₂)
                                                    renaming (_×_ to _×ₛ_)
open import Relation.Binary.Definitions             using (DecidableEquality)
open import Relation.Binary.PropositionalEquality   using (_≡_; _≢_; refl; sym; trans; subst; cong)
open import Relation.Nullary.Decidable.Core         using (Dec; yes; no)
open import Relation.Nullary.Negation.Core          using (¬_)

open import Helpers
open import Interface                               using (TweetId; tweet-id; show; escape; _++_)

module ImplProofs
        (SessionId PostId : Set)
        (new-sid : CreateNew SessionId)
        (new-pid : CreateNew PostId)
        (_≟ₚ_ : DecidableEquality PostId)
        (_≟ₛᵢ_ : DecidableEquality SessionId)
        where

open import Twitter SessionId PostId _≟ₚ_ _≟ₛᵢ_

--------------------------------------------------------------------------------
--                    TWEET SUMMARY WIRE MODEL (INTERFACE)                     --
--------------------------------------------------------------------------------

record Summary : Set where
  constructor summary
  field
    id       : TweetId
    username : String
    text     : String
    likes    : Nat
    replies  : List TweetId

data Entry : Set where
  available   : Summary → Entry
  unavailable : TweetId → Entry

serialize-id : TweetId → String
serialize-id (tweet-id n) = show n

-- Reply IDs are decimal JSON strings, matching the TweetSummary contract.
show-quoted-id : TweetId → String
show-quoted-id tid = "\"" ++ serialize-id tid ++ "\""

show-ids : List TweetId → String
show-ids [] = ""
show-ids (x ∷ []) = show-quoted-id x
show-ids (x ∷ xs@(_ ∷ _)) = show-quoted-id x ++ "," ++ show-ids xs

serialize-replies : List TweetId → String
serialize-replies rs = "[" ++ show-ids rs ++ "]"

serialize-summary : Summary → String
serialize-summary s =
  "{\"id\":\"" ++ serialize-id (Summary.id s)
  ++ "\",\"username\":\"" ++ escape (Summary.username s)
  ++ "\",\"text\":\"" ++ escape (Summary.text s)
  ++ "\",\"likes\":" ++ show (Summary.likes s)
  ++ ",\"replies\":" ++ serialize-replies (Summary.replies s)
  ++ "}"

serialize-entry : Entry → String
serialize-entry (available s) = serialize-summary s
serialize-entry (unavailable tid) =
  "{\"id\":\"" ++ serialize-id tid ++ "\",\"unavailable\":true}"

-- Interface.agda postulates escape, show and _++_ without defining their
-- concrete wire behaviour, so wire decoding cannot be inverted concretely.
-- Each theorem below therefore takes the decoder and the relevant inverse law
-- as explicit parameters rather than introducing postulates.

--------------------------------------------------------------------------------
--                        PROPERTIES AND TEST ALIGNMENT                         --
--------------------------------------------------------------------------------

-- Aligns with prop_summary_roundtrip.
summary-fields-preserved :
  (decode-summary : String → Maybe Summary)
  (decode-summary-serialize :
    (s : Summary) → decode-summary (serialize-summary s) ≡ just s)
  (s : Summary) →
  Σ Summary (λ t →
    decode-summary (serialize-summary s) ≡ just t
    ×ₛ Summary.id t ≡ Summary.id s
    ×ₛ Summary.username t ≡ Summary.username s
    ×ₛ Summary.text t ≡ Summary.text s
    ×ₛ Summary.likes t ≡ Summary.likes s
    ×ₛ Summary.replies t ≡ Summary.replies s)
summary-fields-preserved decode-summary decode-summary-serialize s =
  s , decode-summary-serialize s , refl , refl , refl , refl , refl

decoded-replies :
  (String → Maybe (List TweetId)) → Summary → Maybe (List TweetId)
decoded-replies decode-replies s =
  decode-replies (serialize-replies (Summary.replies s))

-- Aligns with prop_reply_order_and_length_preserved. This uses its own reply
-- decoder assumption so the ordering/length claim does not rely on the full
-- summary round-trip assumption.
summary-replies-order-and-length-preserved :
  (decode-replies : String → Maybe (List TweetId))
  (decode-replies-serialize :
    (rs : List TweetId) → decode-replies (serialize-replies rs) ≡ just rs)
  (s : Summary) →
  Σ (List TweetId) (λ replies →
    decoded-replies decode-replies s ≡ just replies
    ×ₛ replies ≡ Summary.replies s
    ×ₛ length replies ≡ length (Summary.replies s))
summary-replies-order-and-length-preserved decode-replies decode-replies-serialize s =
  Summary.replies s , decode-replies-serialize (Summary.replies s) , refl , refl

-- Aligns with prop_unavailable_entry_only_id_and_marker.
unavailable-entry-only-id-and-marker :
  (decode-entry : String → Maybe Entry)
  (decode-entry-serialize :
    (e : Entry) → decode-entry (serialize-entry e) ≡ just e)
  (tid : TweetId) →
  decode-entry (serialize-entry (unavailable tid)) ≡ just (unavailable tid)
  ×ₛ serialize-entry (unavailable tid)
      ≡ "{\"id\":\"" ++ serialize-id tid ++ "\",\"unavailable\":true}"
unavailable-entry-only-id-and-marker decode-entry decode-entry-serialize tid =
  decode-entry-serialize (unavailable tid) , refl

--------------------------------------------------------------------------------
--                           SESSION VALIDATION                               --
--------------------------------------------------------------------------------

maybe-true : {A : Set} → Maybe A → Bool
maybe-true nothing = false
maybe-true (just _) = true

dec-true : {ℓ : Level} {A : Set ℓ} → Dec A → Bool
dec-true (yes _) = true
dec-true (no _) = false

CanHaveResult : World → SessionId → Set
CanHaveResult w sid =
  Σ Account (λ acc → Σ String (λ user → ValidSession w sid acc user))

can-have-valid-session-account :
  (w : World) (sid : SessionId) (user : String)
  (account : Maybe Account) →
  World.session-at w sid ≡ active user →
  World.account-at w user ≡ account →
  Maybe (CanHaveResult w sid)
can-have-valid-session-account w sid user nothing _ _ = nothing
can-have-valid-session-account w sid user (just acc) p q =
  just (acc , user , valid-session p q)

can-have-valid-session-status :
  (w : World) (sid : SessionId) (s : SessionStatus) →
  World.session-at w sid ≡ s →
  Maybe (CanHaveResult w sid)
can-have-valid-session-status w sid unused _ = nothing
can-have-valid-session-status w sid revoked _ = nothing
can-have-valid-session-status w sid (active user) p =
  can-have-valid-session-account w sid user
    (World.account-at w user) p refl

can-have-valid-session-mirror :
  (w : World) (sid : SessionId) → Maybe (CanHaveResult w sid)
can-have-valid-session-mirror w sid =
  can-have-valid-session-status w sid (World.session-at w sid) refl

both : {A B : Set} → Dec A → Dec B → Bool
both (yes _) (yes _) = true
both (yes _) (no _) = false
both (no _) _ = false

is-valid-status :
  (s : SessionStatus) (acc : Account) (user : String)
  (account : Maybe Account) → Bool
is-valid-status unused _ _ _ = false
is-valid-status revoked _ _ _ = false
is-valid-status (active u) acc user nothing = false
is-valid-status (active u) acc user (just a) =
  both (active u ≟active user) (just a ≟just acc)

is-valid-session-mirror :
  (w : World) (sid : SessionId) (acc : Account) (user : String) → Bool
is-valid-session-mirror w sid acc user =
  is-valid-status (World.session-at w sid) acc user (World.account-at w user)

can-have-exact-active :
  (u : String) (account : Maybe Account) (acc : Account) (user : String) → Bool
can-have-exact-active u nothing _ _ = false
can-have-exact-active u (just a) acc user =
  both (active u ≟active user) (just a ≟just acc)

can-have-exact-status :
  (String → Maybe Account) → SessionStatus → Account → String → Bool
can-have-exact-status account-at unused _ _ = false
can-have-exact-status account-at revoked _ _ = false
can-have-exact-status account-at (active u) acc user =
  can-have-exact-active u (account-at u) acc user

can-have-exact-matches :
  (w : World) (sid : SessionId) (acc : Account) (user : String) → Bool
can-have-exact-matches w sid acc user =
  can-have-exact-status (World.account-at w) (World.session-at w sid) acc user

validation-succeeds : (w : World) (sid : SessionId) → Bool
validation-succeeds w sid = maybe-true (can-have-valid-session-mirror w sid)

active-and-accounted-status :
  (String → Maybe Account) → SessionStatus → Bool
active-and-accounted-status account-at unused = false
active-and-accounted-status account-at revoked = false
active-and-accounted-status account-at (active user) =
  maybe-true (account-at user)

active-and-accounted : (w : World) (sid : SessionId) → Bool
active-and-accounted w sid =
  active-and-accounted-status (World.account-at w) (World.session-at w sid)

can-have-valid-session-account-succeeds :
  (w : World) (sid : SessionId) (user : String)
  (p : World.session-at w sid ≡ active user)
  (account : Maybe Account)
  (q : World.account-at w user ≡ account) →
  maybe-true (can-have-valid-session-account w sid user account p q)
  ≡ maybe-true account
can-have-valid-session-account-succeeds w sid user p nothing q = refl
can-have-valid-session-account-succeeds w sid user p (just acc) q = refl

validation-succeeds-status :
  (w : World) (sid : SessionId) (s : SessionStatus)
  (p : World.session-at w sid ≡ s) →
  maybe-true (can-have-valid-session-status w sid s p)
  ≡ active-and-accounted-status (World.account-at w) s
validation-succeeds-status w sid unused p = refl
validation-succeeds-status w sid revoked p = refl
validation-succeeds-status w sid (active user) p =
  can-have-valid-session-account-succeeds w sid user p
    (World.account-at w user) refl

-- Aligns with prop_validation_iff_active_and_account.
validation-succeeds-iff-active-and-accounted :
  (w : World) (sid : SessionId) →
  validation-succeeds w sid ≡ active-and-accounted w sid
validation-succeeds-iff-active-and-accounted w sid =
  validation-succeeds-status w sid (World.session-at w sid) refl

-- Aligns with prop_success_returns_active_username.
successful-result-returns-active-username :
  (w : World) (sid : SessionId)
  (r : CanHaveResult w sid) →
  can-have-valid-session-mirror w sid ≡ just r →
  World.session-at w sid ≡ active (proj₁ (proj₂ r))
  ×ₛ World.account-at w (proj₁ (proj₂ r)) ≡ just (proj₁ r)
successful-result-returns-active-username w sid (acc , user , vs) _ =
  ValidSession.session-unchanged vs , ValidSession.account-unchanged vs

can-have-valid-session-account-result-nothing :
  (w : World) (sid : SessionId) (user : String)
  (p : World.session-at w sid ≡ active user)
  (account : Maybe Account)
  (q : World.account-at w user ≡ account) →
  account ≡ nothing →
  can-have-valid-session-account w sid user account p q ≡ nothing
can-have-valid-session-account-result-nothing w sid user p nothing q refl = refl
can-have-valid-session-account-result-nothing w sid user p (just acc) q ()

can-have-valid-session-mirror-unused :
  (w : World) (sid : SessionId) →
  World.session-at w sid ≡ unused →
  can-have-valid-session-mirror w sid ≡ nothing
can-have-valid-session-mirror-unused w sid eq =
  subst
    (λ s → (p : World.session-at w sid ≡ s) →
      can-have-valid-session-status w sid s p ≡ nothing)
    (sym eq)
    (λ _ → refl)
    refl

can-have-valid-session-mirror-revoked :
  (w : World) (sid : SessionId) →
  World.session-at w sid ≡ revoked →
  can-have-valid-session-mirror w sid ≡ nothing
can-have-valid-session-mirror-revoked w sid eq =
  subst
    (λ s → (p : World.session-at w sid ≡ s) →
      can-have-valid-session-status w sid s p ≡ nothing)
    (sym eq)
    (λ _ → refl)
    refl

can-have-valid-session-status-active-nothing :
  (w : World) (sid : SessionId) (user : String)
  (p : World.session-at w sid ≡ active user)
  (q : World.account-at w user ≡ nothing) →
  can-have-valid-session-status w sid (active user) p ≡ nothing
can-have-valid-session-status-active-nothing w sid user p q =
  can-have-valid-session-account-result-nothing w sid user p
    (World.account-at w user) refl q

can-have-valid-session-mirror-active-nothing :
  (w : World) (sid : SessionId) (user : String) →
  World.session-at w sid ≡ active user →
  World.account-at w user ≡ nothing →
  can-have-valid-session-mirror w sid ≡ nothing
can-have-valid-session-mirror-active-nothing w sid user eq q =
  subst
    (λ s → (p : World.session-at w sid ≡ s) →
      can-have-valid-session-status w sid s p ≡ nothing)
    (sym eq)
    (λ p → can-have-valid-session-status-active-nothing w sid user p q)
    refl

-- Aligns with prop_unused_revoked_missing_account_never_validate.
unused-revoked-missing-account-never-validate :
  (w : World) (sid : SessionId) →
  ((World.session-at w sid ≡ unused) → can-have-valid-session-mirror w sid ≡ nothing)
  ×ₛ ((World.session-at w sid ≡ revoked) → can-have-valid-session-mirror w sid ≡ nothing)
  ×ₛ ((user : String) →
      World.session-at w sid ≡ active user →
      World.account-at w user ≡ nothing →
      can-have-valid-session-mirror w sid ≡ nothing)
unused-revoked-missing-account-never-validate w sid =
  (λ eq → can-have-valid-session-mirror-unused w sid eq)
  , (λ eq → can-have-valid-session-mirror-revoked w sid eq)
  , (λ user eq q →
      can-have-valid-session-mirror-active-nothing w sid user eq q)

decide : {A : Set} {B : Set} →
  (d : Dec A) → (A → B) → (¬ A → B) → B
decide (yes a) f _ = f a
decide (no ne) _ g = g ne

both-ne-false : {A B : Set} →
  (d : Dec A) → ¬ A → (d2 : Dec B) → both d d2 ≡ false
both-ne-false (yes a) ne d2 = ⊥-elim (ne a)
both-ne-false (no _) ne d2 = refl

agrees-active-same :
  (account-at : String → Maybe Account) (u : String) (acc : Account) →
  can-have-exact-active u (account-at u) acc u
  ≡ is-valid-status (active u) acc u (account-at u)
agrees-active-same account-at u acc with account-at u
... | nothing = refl
... | just a = refl

agrees-active-not-equal :
  (account-at : String → Maybe Account) (u : String) (acc : Account)
  (user : String) → ¬ (active u ≡ active user) →
  can-have-exact-active u (account-at u) acc user
  ≡ is-valid-status (active u) acc user (account-at user)
agrees-active-not-equal account-at u acc user ne
  with account-at u | account-at user
... | nothing | nothing = refl
... | nothing | just b =
  sym (both-ne-false (active u ≟active user) ne (just b ≟just acc))
... | just a | nothing =
  both-ne-false (active u ≟active user) ne (just a ≟just acc)
... | just a | just b =
  trans
    (both-ne-false (active u ≟active user) ne (just a ≟just acc))
    (sym (both-ne-false (active u ≟active user) ne (just b ≟just acc)))

can-have-exact-equals-is-valid-active :
  (account-at : String → Maybe Account) (u : String)
  (acc : Account) (user : String) →
  can-have-exact-active u (account-at u) acc user
  ≡ is-valid-status (active u) acc user (account-at user)
can-have-exact-equals-is-valid-active account-at u acc user =
  decide (active u ≟active user)
    (λ e → subst
      (λ z → can-have-exact-active u (account-at u) acc z
           ≡ is-valid-status (active u) acc z (account-at z))
      (active-injective e)
      (agrees-active-same account-at u acc))
    (agrees-active-not-equal account-at u acc user)

can-have-exact-equals-is-valid-status :
  (account-at : String → Maybe Account)
  (s : SessionStatus) (acc : Account) (user : String) →
  can-have-exact-status account-at s acc user
  ≡ is-valid-status s acc user (account-at user)
can-have-exact-equals-is-valid-status account-at unused acc user = refl
can-have-exact-equals-is-valid-status account-at revoked acc user = refl
can-have-exact-equals-is-valid-status account-at (active u) acc user =
  can-have-exact-equals-is-valid-active account-at u acc user

-- Aligns with prop_can_have_agrees_with_is_valid.
can-have-agrees-with-is-valid :
  (w : World) (sid : SessionId) (acc : Account) (user : String) →
  can-have-exact-matches w sid acc user ≡ is-valid-session-mirror w sid acc user
can-have-agrees-with-is-valid w sid acc user =
  can-have-exact-equals-is-valid-status
    (World.account-at w) (World.session-at w sid) acc user

false-not-true : false ≡ true → ⊥
false-not-true ()

matches-can-have :
  {w : World} {sid : SessionId} →
  Maybe (CanHaveResult w sid) → Account → String → Bool
matches-can-have nothing _ _ = false
matches-can-have (just (a , u , _)) acc user =
  both (active u ≟active user) (just a ≟just acc)

matches-mirror-active :
  (w : World) (sid : SessionId) (u : String)
  (p : World.session-at w sid ≡ active u) (acc : Account) (user : String)
  (account : Maybe Account) (q : World.account-at w u ≡ account) →
  matches-can-have
    (can-have-valid-session-account w sid u account p q) acc user
  ≡ can-have-exact-active u account acc user
matches-mirror-active w sid u p acc user nothing q = refl
matches-mirror-active w sid u p acc user (just a) q = refl

matches-mirror-status :
  (w : World) (sid : SessionId) (s : SessionStatus)
  (p : World.session-at w sid ≡ s) (acc : Account) (user : String) →
  matches-can-have (can-have-valid-session-status w sid s p) acc user
  ≡ can-have-exact-status (World.account-at w) s acc user
matches-mirror-status w sid unused p acc user = refl
matches-mirror-status w sid revoked p acc user = refl
matches-mirror-status w sid (active u) p acc user =
  matches-mirror-active w sid u p acc user (World.account-at w u) refl

can-have-exact-matches-agrees-with-mirror-result :
  (w : World) (sid : SessionId) (acc : Account) (user : String) →
  can-have-exact-matches w sid acc user
  ≡ matches-can-have (can-have-valid-session-mirror w sid) acc user
can-have-exact-matches-agrees-with-mirror-result w sid acc user =
  sym (matches-mirror-status w sid (World.session-at w sid) refl acc user)

active-and-accounted-status-valid :
  (account-at : String → Maybe Account) (s : SessionStatus)
  (acc : Account) (user : String) →
  s ≡ active user → account-at user ≡ just acc →
  active-and-accounted-status account-at s ≡ true
active-and-accounted-status-valid account-at .(active user) acc user refl q
  rewrite q = refl

active-and-accounted-of-valid :
  (w : World) (sid : SessionId) (acc : Account) (user : String) →
  ValidSession w sid acc user →
  active-and-accounted w sid ≡ true
active-and-accounted-of-valid w sid acc user (valid-session p q) =
  active-and-accounted-status-valid
    (World.account-at w) (World.session-at w sid) acc user p q

mirror-succeeds-of-valid :
  (w : World) (sid : SessionId) (acc : Account) (user : String) →
  ValidSession w sid acc user →
  maybe-true (can-have-valid-session-mirror w sid) ≡ true
mirror-succeeds-of-valid w sid acc user vs =
  trans (validation-succeeds-iff-active-and-accounted w sid)
    (active-and-accounted-of-valid w sid acc user vs)

-- Bridges the executable mirror to the spec's can-have-valid-session:
-- validation succeeds exactly when the spec decision is `yes`.
can-have-valid-session-spec-agrees :
  (w : World) (sid : SessionId) →
  maybe-true (can-have-valid-session-mirror w sid)
  ≡ dec-true (can-have-valid-session w sid)
can-have-valid-session-spec-agrees w sid
  with can-have-valid-session w sid in d
     | can-have-valid-session-mirror w sid in m
... | yes r | just r' = refl
... | yes (acc , user , vs) | nothing =
  ⊥-elim (false-not-true
    (trans (sym (cong maybe-true m)) (mirror-succeeds-of-valid w sid acc user vs)))
... | no ¬r | just r' = ⊥-elim (¬r r')
... | no ¬r | nothing = refl

both-true :
  {A B : Set} (d1 : Dec A) (d2 : Dec B) →
  both d1 d2 ≡ true → A ×ₛ B
both-true (yes a) (yes b) _ = a , b
both-true (yes _) (no _) ()
both-true (no _) _ ()

both-true-of :
  {A B : Set} (d1 : Dec A) (d2 : Dec B) → A → B →
  both d1 d2 ≡ true
both-true-of (yes _) (yes _) _ _ = refl
both-true-of (yes _) (no ¬b) _ b = ⊥-elim (¬b b)
both-true-of (no ¬a) _ a _ = ⊥-elim (¬a a)

is-valid-status-complete :
  (s : SessionStatus) (acc : Account) (user : String)
  (account : Maybe Account) →
  s ≡ active user → account ≡ just acc →
  is-valid-status s acc user account ≡ true
is-valid-status-complete unused _ _ _ () _
is-valid-status-complete revoked _ _ _ () _
is-valid-status-complete (active u) _ _ nothing _ ()
is-valid-status-complete (active u) acc user (just a) refl refl =
  both-true-of (active u ≟active user) (just a ≟just acc) refl refl

is-valid-status-sound :
  (s : SessionStatus) (acc : Account) (user : String)
  (account : Maybe Account) →
  is-valid-status s acc user account ≡ true →
  s ≡ active user ×ₛ account ≡ just acc
is-valid-status-sound unused _ _ _ ()
is-valid-status-sound revoked _ _ _ ()
is-valid-status-sound (active u) acc user nothing ()
is-valid-status-sound (active u) acc user (just a) eq =
  both-true (active u ≟active user) (just a ≟just acc) eq

is-valid-session-mirror-complete :
  (w : World) (sid : SessionId) (acc : Account) (user : String) →
  ValidSession w sid acc user →
  is-valid-session-mirror w sid acc user ≡ true
is-valid-session-mirror-complete w sid acc user (valid-session p q) =
  is-valid-status-complete
    (World.session-at w sid) acc user (World.account-at w user) p q

is-valid-session-mirror-sound :
  (w : World) (sid : SessionId) (acc : Account) (user : String) →
  is-valid-session-mirror w sid acc user ≡ true →
  ValidSession w sid acc user
is-valid-session-mirror-sound w sid acc user eq =
  let p , q = is-valid-status-sound
        (World.session-at w sid) acc user (World.account-at w user) eq
  in valid-session p q

-- Bridges the executable mirror to the spec's is-valid-session:
-- the boolean result agrees with the spec decision for the same account/user.
is-valid-session-spec-agrees :
  (w : World) (sid : SessionId) (acc : Account) (user : String) →
  is-valid-session-mirror w sid acc user
  ≡ dec-true (is-valid-session w sid acc user)
is-valid-session-spec-agrees w sid acc user
  with is-valid-session w sid acc user
... | yes vs = is-valid-session-mirror-complete w sid acc user vs
... | no ¬vs with is-valid-session-mirror w sid acc user in b
...   | true = ⊥-elim (¬vs (is-valid-session-mirror-sound w sid acc user b))
...   | false = refl

--------------------------------------------------------------------------------
--                    VISIBILITY AND TIMELINE FILTERS                         --
--------------------------------------------------------------------------------

can-read-post-post : (w : World) (user : String) → Post → Bool
can-read-post-post w user (post _ _ everyone live _ _ _) = true
can-read-post-post w user (post _ _ everyone deleted _ _ _) = false
can-read-post-post w user (post author _ followers-only live _ _ _) =
  World.follows w user author
can-read-post-post w user (post _ _ followers-only deleted _ _ _) = false

can-read-post-at :
  (w : World) (user : String) (pid : PostId) → Bool
can-read-post-at w user pid with World.post-at w pid
... | nothing = false
... | just p = can-read-post-post w user p

can-read-post-mirror :
  (w : World) (sid : SessionId) (pid : PostId) → Bool
can-read-post-mirror w sid pid with can-have-valid-session-mirror w sid
... | nothing = false
... | just (_ , user , _) = can-read-post-at w user pid

is-post-public-post : Post → Bool
is-post-public-post (post _ _ everyone live _ _ _) = true
is-post-public-post (post _ _ everyone deleted _ _ _) = false
is-post-public-post (post _ _ followers-only _ _ _ _) = false

is-post-public-mirror : (w : World) (pid : PostId) → Bool
is-post-public-mirror w pid with World.post-at w pid
... | nothing = false
... | just p = is-post-public-post p

follows-post-author-mirror :
  (w : World) (user : String) (pid : PostId) → Bool
follows-post-author-mirror w user pid with World.post-at w pid
... | just p = World.follows w user (Post.author p)
... | nothing = false

can-read-post-mirror-just :
  (w : World) (sid : SessionId) (pid : PostId)
  (r : CanHaveResult w sid) →
  can-have-valid-session-mirror w sid ≡ just r →
  can-read-post-mirror w sid pid ≡ can-read-post-at w (proj₁ (proj₂ r)) pid
can-read-post-mirror-just w sid pid r eq
  with can-have-valid-session-mirror w sid | eq
... | just .r | refl = refl
... | nothing | ()

can-read-post-at-just :
  (w : World) (user : String) (pid : PostId) (p : Post) →
  World.post-at w pid ≡ just p →
  can-read-post-at w user pid ≡ can-read-post-post w user p
can-read-post-at-just w user pid p pst
  with World.post-at w pid | pst
... | just .p | refl = refl
... | nothing | ()

can-read-post-post-true :
  (w : World) (sid : SessionId) (pid : PostId)
  (acc : Account) (user : String) (vs : ValidSession w sid acc user)
  (p : Post) →
  World.post-at w pid ≡ just p →
  can-read-post-post w user p ≡ true →
  CanReadPost w sid pid
can-read-post-post-true w sid pid acc user vs
    (post author text everyone live likes replies parent) pst eq =
  post-is-public vs pst refl refl
can-read-post-post-true w sid pid acc user vs
    (post author text everyone deleted likes replies parent) pst eq =
  ⊥-elim (false-not-true eq)
can-read-post-post-true w sid pid acc user vs
    (post author text followers-only live likes replies parent) pst eq =
  post-is-private vs pst refl refl eq
can-read-post-post-true w sid pid acc user vs
    (post author text followers-only deleted likes replies parent) pst eq =
  ⊥-elim (false-not-true eq)

can-read-post-at-true→CanReadPost :
  (w : World) (sid : SessionId) (pid : PostId)
  (acc : Account) (user : String) (vs : ValidSession w sid acc user) →
  can-read-post-at w user pid ≡ true →
  CanReadPost w sid pid
can-read-post-at-true→CanReadPost w sid pid acc user vs eq
  with World.post-at w pid in pst | eq
... | nothing | ()
... | just p | eqp =
  can-read-post-post-true w sid pid acc user vs p pst eqp

can-read-post-mirror-true→CanReadPost :
  (w : World) (sid : SessionId) (pid : PostId) →
  can-read-post-mirror w sid pid ≡ true →
  CanReadPost w sid pid
can-read-post-mirror-true→CanReadPost w sid pid eq
  with can-have-valid-session-mirror w sid in m
... | nothing = ⊥-elim (false-not-true eq)
... | just (acc , user , vs) =
  can-read-post-at-true→CanReadPost w sid pid acc user vs eq

can-read-post-at-public :
  (w : World) (user : String) (pid : PostId) (p : Post) →
  World.post-at w pid ≡ just p →
  Post.visibility p ≡ everyone →
  Post.status p ≡ live →
  can-read-post-at w user pid ≡ true
can-read-post-at-public w user pid
    p@(post author text everyone live likes replies parent) pst refl refl =
  can-read-post-at-just w user pid p pst
can-read-post-at-public w user pid
    (post author text everyone deleted likes replies parent) pst refl ()
can-read-post-at-public w user pid
    (post author text followers-only live likes replies parent) pst () refl
can-read-post-at-public w user pid
    (post author text followers-only deleted likes replies parent) pst () ()

can-read-post-at-private :
  (w : World) (user : String) (pid : PostId) (p : Post) →
  World.post-at w pid ≡ just p →
  Post.visibility p ≡ followers-only →
  Post.status p ≡ live →
  World.follows w user (Post.author p) ≡ true →
  can-read-post-at w user pid ≡ true
can-read-post-at-private w user pid
    p@(post author text followers-only live likes replies parent)
    pst refl refl follows =
  trans (can-read-post-at-just w user pid p pst) follows
can-read-post-at-private w user pid
    (post author text followers-only deleted likes replies parent)
    pst refl () follows
can-read-post-at-private w user pid
    (post author text everyone live likes replies parent)
    pst () refl follows
can-read-post-at-private w user pid
    (post author text everyone deleted likes replies parent)
    pst () () follows

active-user-unique :
  (w : World) (sid : SessionId) (u v : String) →
  World.session-at w sid ≡ active u →
  World.session-at w sid ≡ active v →
  u ≡ v
active-user-unique w sid u v p q = active-injective (trans (sym p) q)

can-read-post-mirror-complete-result :
  (w : World) (sid : SessionId) (pid : PostId)
  (m : Maybe (CanHaveResult w sid)) →
  m ≡ can-have-valid-session-mirror w sid →
  CanReadPost w sid pid →
  can-read-post-mirror w sid pid ≡ true
can-read-post-mirror-complete-result w sid pid nothing eqm
    (post-is-public {acc} {user} vs _ _ _) =
  let not-valid = subst (λ x → maybe-true x ≡ true) (sym eqm)
        (mirror-succeeds-of-valid w sid acc user vs)
  in ⊥-elim (false-not-true not-valid)
can-read-post-mirror-complete-result w sid pid nothing eqm
    (post-is-private {acc} {user} vs _ _ _ _) =
  let not-valid = subst (λ x → maybe-true x ≡ true) (sym eqm)
        (mirror-succeeds-of-valid w sid acc user vs)
  in ⊥-elim (false-not-true not-valid)
can-read-post-mirror-complete-result w sid pid (just r) eqm
    (post-is-public {acc} {user} {p} vs pst vis sts) =
  trans (can-read-post-mirror-just w sid pid r (sym eqm))
    (can-read-post-at-public w (proj₁ (proj₂ r)) pid p pst vis sts)
can-read-post-mirror-complete-result w sid pid (just r) eqm
    (post-is-private {acc} {user} {p} vs pst vis sts follows) =
  let reader = proj₁ (proj₂ r)
      eqm' = sym eqm
      same-user : reader ≡ user
      same-user = active-user-unique w sid reader user
        (proj₁ (successful-result-returns-active-username w sid r eqm'))
        (ValidSession.session-unchanged vs)
      follows-reader : World.follows w reader (Post.author p) ≡ true
      follows-reader =
        subst (λ u → World.follows w u (Post.author p) ≡ true)
          (sym same-user) follows
  in trans (can-read-post-mirror-just w sid pid r eqm')
       (can-read-post-at-private w reader pid p pst vis sts follows-reader)

can-read-post-mirror-complete :
  (w : World) (sid : SessionId) (pid : PostId) →
  CanReadPost w sid pid →
  can-read-post-mirror w sid pid ≡ true
can-read-post-mirror-complete w sid pid can-read =
  can-read-post-mirror-complete-result w sid pid
    (can-have-valid-session-mirror w sid) refl can-read


-- Aligns with prop_can_read_post_iff_valid_live_and_public_or_followed.
can-read-post-iff-valid-live-and-readable :
  (w : World) (sid : SessionId) (pid : PostId) →
  (can-read-post-mirror w sid pid ≡ true → CanReadPost w sid pid)
  ×ₛ (CanReadPost w sid pid → can-read-post-mirror w sid pid ≡ true)
can-read-post-iff-valid-live-and-readable w sid pid =
  can-read-post-mirror-true→CanReadPost w sid pid ,
  can-read-post-mirror-complete w sid pid

-- Bridges the executable mirror to the spec's can-read-post:
-- readable exactly when the spec decision is `yes`.
can-read-post-mirror-spec-agrees :
  (w : World) (sid : SessionId) (pid : PostId) →
  can-read-post-mirror w sid pid
  ≡ dec-true (can-read-post w sid pid)
can-read-post-mirror-spec-agrees w sid pid
  with can-read-post w sid pid
... | yes can-read = can-read-post-mirror-complete w sid pid can-read
... | no ¬can-read
  with can-read-post-mirror w sid pid in b
...   | true = ⊥-elim
        (¬can-read (can-read-post-mirror-true→CanReadPost w sid pid b))
...   | false = refl

is-post-public-post-true :
  (p : Post) →
  is-post-public-post p ≡ true →
  Post.visibility p ≡ everyone ×ₛ Post.status p ≡ live
is-post-public-post-true (post _ _ everyone live _ _ _) _ = refl , refl
is-post-public-post-true (post _ _ everyone deleted _ _ _) ()
is-post-public-post-true (post _ _ followers-only _ _ _ _) ()

is-post-public-post-eq :
  (p : Post) →
  Post.visibility p ≡ everyone →
  Post.status p ≡ live →
  is-post-public-post p ≡ true
is-post-public-post-eq (post _ _ everyone live _ _ _) refl refl = refl
is-post-public-post-eq (post _ _ everyone deleted _ _ _) refl ()
is-post-public-post-eq (post _ _ followers-only live _ _ _) () refl
is-post-public-post-eq (post _ _ followers-only deleted _ _ _) () ()

is-post-public-mirror-just :
  (w : World) (pid : PostId) (p : Post) →
  World.post-at w pid ≡ just p →
  is-post-public-mirror w pid ≡ is-post-public-post p
is-post-public-mirror-just w pid p pst
  with World.post-at w pid | pst
... | just .p | refl = refl
... | nothing | ()

is-post-public-mirror-true→public :
  (w : World) (pid : PostId) →
  is-post-public-mirror w pid ≡ true →
  Σ Post (λ post →
    World.post-at w pid ≡ just post
    ×ₛ Post.visibility post ≡ everyone
    ×ₛ Post.status post ≡ live)
is-post-public-mirror-true→public w pid eq
  with World.post-at w pid in pst | eq
... | nothing | ()
... | just p | eqp =
  let vis , sts = is-post-public-post-true p eqp
  in p , refl , vis , sts

is-post-public-mirror-complete :
  (w : World) (pid : PostId) →
  Σ Post (λ post →
    World.post-at w pid ≡ just post
    ×ₛ Post.visibility post ≡ everyone
    ×ₛ Post.status post ≡ live) →
  is-post-public-mirror w pid ≡ true
is-post-public-mirror-complete w pid (p , pst , vis , sts) =
  trans (is-post-public-mirror-just w pid p pst)
    (is-post-public-post-eq p vis sts)

-- Aligns with prop_is_post_public_iff_exists_live_public.
is-post-public-iff-exists-live-public :
  (w : World) (pid : PostId) →
  (is-post-public-mirror w pid ≡ true →
    Σ Post (λ post →
      World.post-at w pid ≡ just post
      ×ₛ Post.visibility post ≡ everyone
      ×ₛ Post.status post ≡ live))
  ×ₛ (Σ Post (λ post →
      World.post-at w pid ≡ just post
      ×ₛ Post.visibility post ≡ everyone
      ×ₛ Post.status post ≡ live) →
    is-post-public-mirror w pid ≡ true)
is-post-public-iff-exists-live-public w pid =
  is-post-public-mirror-true→public w pid ,
  is-post-public-mirror-complete w pid

-- Bridges the executable mirror to the spec's is-post-public:
-- public exactly when the spec decision is `yes`.
is-post-public-mirror-spec-agrees :
  (w : World) (pid : PostId) →
  is-post-public-mirror w pid
  ≡ dec-true (is-post-public w pid)
is-post-public-mirror-spec-agrees w pid
  with is-post-public w pid
... | yes is-public = is-post-public-mirror-complete w pid is-public
... | no ¬is-public
  with is-post-public-mirror w pid in b
...   | true = ⊥-elim
        (¬is-public (is-post-public-mirror-true→public w pid b))
...   | false = refl

follows-post-author-mirror-nothing :
  (w : World) (user : String) (pid : PostId) →
  World.post-at w pid ≡ nothing →
  follows-post-author-mirror w user pid ≡ false
follows-post-author-mirror-nothing w user pid pst
  with World.post-at w pid | pst
... | nothing | refl = refl
... | just p  | ()

follows-post-author-mirror-just :
  (w : World) (user : String) (pid : PostId) (p : Post) →
  World.post-at w pid ≡ just p →
  follows-post-author-mirror w user pid
  ≡ World.follows w user (Post.author p)
follows-post-author-mirror-just w user pid p pst
  with World.post-at w pid | pst
... | just .p | refl = refl
... | nothing | ()

-- Aligns with prop_follows_post_author_missing_and_equals_follows.
follows-post-author-missing-and-equals-follows :
  (w : World) (user : String) (pid : PostId) →
  ((World.post-at w pid ≡ nothing) →
    follows-post-author-mirror w user pid ≡ false)
  ×ₛ ((p : Post) → World.post-at w pid ≡ just p →
      follows-post-author-mirror w user pid
      ≡ World.follows w user (Post.author p))
follows-post-author-missing-and-equals-follows w user pid =
  (λ pst → follows-post-author-mirror-nothing w user pid pst) ,
  (λ p pst → follows-post-author-mirror-just w user pid p pst)

-- Bridges the executable mirror to the spec's follows-post-author.
follows-post-author-mirror-spec-agrees :
  (w : World) (user : String) (pid : PostId) →
  follows-post-author-mirror w user pid
  ≡ follows-post-author w user pid
follows-post-author-mirror-spec-agrees w user pid
  with World.post-at w pid
... | just p = refl
... | nothing = refl

filter-readable-mirror :
  (w : World) (sid : SessionId) (ids : List PostId) → List PostId
filter-readable-mirror w sid ids = filterᵇ (can-read-post-mirror w sid) ids

filter-public-mirror :
  (w : World) (ids : List PostId) → List PostId
filter-public-mirror w ids = filterᵇ (is-post-public-mirror w) ids

filter-followed-authors-mirror :
  (w : World) (user : String) (ids : List PostId) → List PostId
filter-followed-authors-mirror w user ids =
  filterᵇ (follows-post-author-mirror w user) ids

take-first-mirror : Nat → List PostId → List PostId
take-first-mirror limit ids = take limit ids

filterᵇ-cong :
  {A : Set} {p q : A → Bool} →
  (∀ x → p x ≡ q x) →
  (xs : List A) →
  filterᵇ p xs ≡ filterᵇ q xs
filterᵇ-cong {p = p} {q = q} h [] = refl
filterᵇ-cong {p = p} {q = q} h (x ∷ xs)
  with p x | q x | h x
... | true  | true  | _ = cong (x ∷_) (filterᵇ-cong h xs)
... | false | false | _ = filterᵇ-cong h xs
... | true  | false | ()
... | false | true  | ()

filterᵇ-dec-true :
  {ℓ : Level} {A : Set} (P : A → Set ℓ) (P? : (x : A) → Dec (P x))
  (xs : List A) →
  filterᵇ (λ x → dec-true (P? x)) xs ≡ filter P? xs
filterᵇ-dec-true P P? [] = refl
filterᵇ-dec-true P P? (x ∷ xs)
  with P? x | filterᵇ-dec-true P P? xs
... | yes _ | ih = cong (x ∷_) ih
... | no _  | ih = ih

filter-readable-mirror-spec :
  (w : World) (sid : SessionId) (ids : List PostId) →
  filter-readable-mirror w sid ids ≡ filter (can-read-post w sid) ids
filter-readable-mirror-spec w sid ids =
  trans (filterᵇ-cong (can-read-post-mirror-spec-agrees w sid) ids)
    (filterᵇ-dec-true (λ pid → CanReadPost w sid pid)
      (can-read-post w sid) ids)

filter-public-mirror-spec :
  (w : World) (ids : List PostId) →
  filter-public-mirror w ids ≡ filter (is-post-public w) ids
filter-public-mirror-spec w ids =
  trans (filterᵇ-cong (is-post-public-mirror-spec-agrees w) ids)
    (filterᵇ-dec-true
      (λ pid → Σ Post (λ post →
        World.post-at w pid ≡ just post
        ×ₛ Post.visibility post ≡ everyone
        ×ₛ Post.status post ≡ live))
      (is-post-public w) ids)

filter-followed-authors-mirror-spec :
  (w : World) (user : String) (ids : List PostId) →
  filter-followed-authors-mirror w user ids
  ≡ filterᵇ (follows-post-author w user) ids
filter-followed-authors-mirror-spec w user ids =
  filterᵇ-cong (follows-post-author-mirror-spec-agrees w user) ids

-- Aligns with prop_filters_retain_matching_ids_in_order.
filters-retain-matching :
  (w : World) (sid : SessionId) (user : String) (ids : List PostId) →
  filter-readable-mirror w sid ids ≡ filter (can-read-post w sid) ids
  ×ₛ filter-public-mirror w ids ≡ filter (is-post-public w) ids
  ×ₛ filter-followed-authors-mirror w user ids
      ≡ filterᵇ (follows-post-author w user) ids
filters-retain-matching w sid user ids =
  filter-readable-mirror-spec w sid ids ,
  filter-public-mirror-spec w ids ,
  filter-followed-authors-mirror-spec w user ids

take-length≤n :
  (n : Nat) {A : Set} (xs : List A) → length (take n xs) ≤ n
take-length≤n zero xs = z≤n
take-length≤n (suc n) [] = z≤n
take-length≤n (suc n) (x ∷ xs) = s≤s (take-length≤n n xs)


--------------------------------------------------------------------------------
--                            TIMELINE SELECTION                              --
--------------------------------------------------------------------------------

authenticated-result :
  (w : World) (sid : SessionId) →
  Maybe (CanHaveResult w sid) → Nat → List PostId → Result
authenticated-result w sid nothing _ _ = expired
authenticated-result w sid (just _) limit ids =
  returned-timeline (take-first-mirror limit ids)

public-selection-mirror : World → Nat → Result
public-selection-mirror w limit =
  returned-timeline
    (take-first-mirror limit
      (filter-public-mirror w (World.newest-first w)))

authenticated-selection-mirror : World → SessionId → Nat → Result
authenticated-selection-mirror w sid limit =
  authenticated-result w sid
    (can-have-valid-session-mirror w sid)
    limit
    (filter-readable-mirror w sid (World.newest-first w))

personal-result :
  (w : World) (sid : SessionId) →
  Maybe (CanHaveResult w sid) → Nat → List PostId → Result
personal-result w sid nothing _ _ = expired
personal-result w sid (just (_ , user , _)) limit ids =
  returned-timeline
    (take-first-mirror limit
      (filter-followed-authors-mirror w user ids))

personal-selection-mirror : World → SessionId → Nat → Result
personal-selection-mirror w sid limit =
  personal-result w sid
    (can-have-valid-session-mirror w sid)
    limit
    (filter-readable-mirror w sid (World.newest-first w))

authenticated-spec-result :
  (w : World) (sid : SessionId) (limit : Nat) →
  Dec (CanHaveResult w sid) →
  Result
authenticated-spec-result w sid limit (no _) = expired
authenticated-spec-result w sid limit (yes _) =
  returned-timeline
    (take limit
      (filter (can-read-post w sid) (World.newest-first w)))

personal-spec-result :
  (w : World) (sid : SessionId) (limit : Nat) →
  Dec (CanHaveResult w sid) →
  Result
personal-spec-result w sid limit (no _) = expired
personal-spec-result w sid limit (yes (_ , user , _)) =
  returned-timeline
    (take limit
      (filterᵇ (follows-post-author w user)
        (filter (can-read-post w sid) (World.newest-first w))))

-- Aligns with prop_public_selection_matches_spec.
public-selection-spec :
  (w : World) (limit : Nat) →
  public-selection-mirror w limit
  ≡ returned-timeline
      (take limit (filter (is-post-public w) (World.newest-first w)))
public-selection-spec w limit =
  cong (λ xs → returned-timeline (take limit xs))
    (filter-public-mirror-spec w (World.newest-first w))

mirror-nothing-from-no :
  (w : World) (sid : SessionId) →
  ¬ CanHaveResult w sid →
  can-have-valid-session-mirror w sid ≡ nothing
mirror-nothing-from-no w sid ¬r
  with can-have-valid-session-mirror w sid in m
... | nothing = refl
... | just r = ⊥-elim (¬r r)

mirror-just-from-valid :
  (w : World) (sid : SessionId) (acc : Account) (user : String) →
  ValidSession w sid acc user →
  Σ (CanHaveResult w sid)
    (λ r → can-have-valid-session-mirror w sid ≡ just r)
mirror-just-from-valid w sid acc user vs
  with can-have-valid-session-mirror w sid in m
... | just r = r , refl
... | nothing =
  ⊥-elim (false-not-true
    (trans (sym (cong maybe-true m))
      (mirror-succeeds-of-valid w sid acc user vs)))

authenticated-selection-nothing :
  (w : World) (sid : SessionId) (limit : Nat) →
  can-have-valid-session-mirror w sid ≡ nothing →
  authenticated-selection-mirror w sid limit ≡ expired
authenticated-selection-nothing w sid limit eqm =
  subst
    (λ m → authenticated-result w sid m limit
             (filter-readable-mirror w sid (World.newest-first w))
           ≡ expired)
    (sym eqm)
    refl

authenticated-selection-just :
  (w : World) (sid : SessionId) (limit : Nat)
  (r : CanHaveResult w sid) →
  can-have-valid-session-mirror w sid ≡ just r →
  authenticated-selection-mirror w sid limit
  ≡ returned-timeline
      (take-first-mirror limit
        (filter-readable-mirror w sid (World.newest-first w)))
authenticated-selection-just w sid limit r eqm =
  subst
    (λ m → authenticated-result w sid m limit
             (filter-readable-mirror w sid (World.newest-first w))
           ≡ returned-timeline
               (take-first-mirror limit
                 (filter-readable-mirror w sid (World.newest-first w))))
    (sym eqm)
    refl

-- Aligns with prop_authenticated_selection_matches_spec.
authenticated-selection-spec :
  (w : World) (sid : SessionId) (limit : Nat) →
  authenticated-selection-mirror w sid limit
  ≡ authenticated-spec-result w sid limit (can-have-valid-session w sid)
authenticated-selection-spec w sid limit
  with can-have-valid-session w sid
... | no ¬r =
  trans
    (authenticated-selection-nothing w sid limit
      (mirror-nothing-from-no w sid ¬r))
    refl
... | yes (acc , user , vs) =
  let r' , eqm = mirror-just-from-valid w sid acc user vs
  in trans
      (authenticated-selection-just w sid limit r' eqm)
      (cong (λ xs → returned-timeline (take limit xs))
        (filter-readable-mirror-spec w sid (World.newest-first w)))

personal-selection-nothing :
  (w : World) (sid : SessionId) (limit : Nat) →
  can-have-valid-session-mirror w sid ≡ nothing →
  personal-selection-mirror w sid limit ≡ expired
personal-selection-nothing w sid limit eqm =
  subst
    (λ m → personal-result w sid m limit
             (filter-readable-mirror w sid (World.newest-first w))
           ≡ expired)
    (sym eqm)
    refl

personal-selection-just :
  (w : World) (sid : SessionId) (limit : Nat)
  (r : CanHaveResult w sid) →
  can-have-valid-session-mirror w sid ≡ just r →
  personal-selection-mirror w sid limit
  ≡ returned-timeline
      (take-first-mirror limit
        (filter-followed-authors-mirror w (proj₁ (proj₂ r))
          (filter-readable-mirror w sid (World.newest-first w))))
personal-selection-just w sid limit r eqm =
  subst
    (λ m → personal-result w sid m limit
             (filter-readable-mirror w sid (World.newest-first w))
           ≡ returned-timeline
               (take-first-mirror limit
                 (filter-followed-authors-mirror w (proj₁ (proj₂ r))
                   (filter-readable-mirror w sid (World.newest-first w)))))
    (sym eqm)
    refl

-- Aligns with prop_personal_selection_matches_spec.
personal-selection-spec :
  (w : World) (sid : SessionId) (limit : Nat) →
  personal-selection-mirror w sid limit
  ≡ personal-spec-result w sid limit (can-have-valid-session w sid)
personal-selection-spec w sid limit
  with can-have-valid-session w sid
... | no ¬r =
  trans
    (personal-selection-nothing w sid limit
      (mirror-nothing-from-no w sid ¬r))
    refl
... | yes (acc , user , vs) =
  let r' , eqm = mirror-just-from-valid w sid acc user vs
      user' = proj₁ (proj₂ r')
      same-user : user ≡ user'
      same-user = active-injective
        (trans (sym (ValidSession.session-unchanged vs))
          (proj₁ (successful-result-returns-active-username w sid r' eqm)))
      ids = World.newest-first w
      raw-readable = filter-readable-mirror w sid ids
      raw-readable-spec = filter (can-read-post w sid) ids
      followed-user' = filter-followed-authors-mirror w user' raw-readable
      followed-user = filter-followed-authors-mirror w user raw-readable
      followed-user-spec =
        filter-followed-authors-mirror w user raw-readable-spec
      goal-spec =
        filterᵇ (follows-post-author w user) raw-readable-spec
      step1 : followed-user' ≡ followed-user
      step1 = sym
        (cong (λ u → filter-followed-authors-mirror w u raw-readable)
          same-user)
      step2 : followed-user ≡ followed-user-spec
      step2 = cong (filter-followed-authors-mirror w user)
        (filter-readable-mirror-spec w sid ids)
      step3 : followed-user-spec ≡ goal-spec
      step3 = filter-followed-authors-mirror-spec w user raw-readable-spec
  in trans
      (personal-selection-just w sid limit r' eqm)
      (cong (λ xs → returned-timeline (take limit xs))
        (trans step1 (trans step2 step3)))

returned-timeline-injective :
  ∀ {xs ys : List PostId} →
  returned-timeline xs ≡ returned-timeline ys → xs ≡ ys
returned-timeline-injective refl = refl

data Subseq {A : Set} : List A → List A → Set where
  subseq-nil : ∀ {xs} → Subseq [] xs
  subseq-keep : ∀ {x xs ys} → Subseq xs ys → Subseq (x ∷ xs) (x ∷ ys)
  subseq-skip : ∀ {x xs ys} → Subseq xs ys → Subseq xs (x ∷ ys)

subseq-trans :
  {A : Set} {xs ys zs : List A} →
  Subseq xs ys → Subseq ys zs → Subseq xs zs
subseq-trans subseq-nil _ = subseq-nil
subseq-trans p (subseq-skip q) = subseq-skip (subseq-trans p q)
subseq-trans (subseq-keep p) (subseq-keep q) =
  subseq-keep (subseq-trans p q)
subseq-trans (subseq-skip p) (subseq-keep q) =
  subseq-skip (subseq-trans p q)

filter-subseq :
  {A : Set} (p : A → Bool) (xs : List A) →
  Subseq (filterᵇ p xs) xs
filter-subseq p [] = subseq-nil
filter-subseq p (x ∷ xs) with p x
... | true = subseq-keep (filter-subseq p xs)
... | false = subseq-skip (filter-subseq p xs)

take-subseq :
  {A : Set} (n : Nat) (xs : List A) → Subseq (take n xs) xs
take-subseq zero xs = subseq-nil
take-subseq (suc n) [] = subseq-nil
take-subseq (suc n) (x ∷ xs) = subseq-keep (take-subseq n xs)

take-filter-subseq :
  {A : Set} (p : A → Bool) (n : Nat) (xs : List A) →
  Subseq (take n (filterᵇ p xs)) xs
take-filter-subseq p n xs =
  subseq-trans
    (take-subseq n (filterᵇ p xs))
    (filter-subseq p xs)

take-filter-filter-subseq :
  {A : Set} (p q : A → Bool) (n : Nat) (xs : List A) →
  Subseq (take n (filterᵇ q (filterᵇ p xs))) xs
take-filter-filter-subseq p q n xs =
  subseq-trans
    (take-filter-subseq q n (filterᵇ p xs))
    (filter-subseq p xs)

≤-suc : ∀ {m n : Nat} → m ≤ n → m ≤ suc n
≤-suc z≤n = z≤n
≤-suc (s≤s p) = s≤s (≤-suc p)

length-take-filter≤length :
  {A : Set} (p : A → Bool) (n : Nat) (xs : List A) →
  length (take n (filterᵇ p xs)) ≤ length xs
length-take-filter≤length p zero xs = z≤n
length-take-filter≤length p (suc n) [] = z≤n
length-take-filter≤length p (suc n) (x ∷ xs) with p x
... | true = s≤s (length-take-filter≤length p n xs)
... | false = ≤-suc (length-take-filter≤length p (suc n) xs)

length-take-filter-filter≤length :
  {A : Set} (p q : A → Bool) (n : Nat) (xs : List A) →
  length (take n (filterᵇ q (filterᵇ p xs))) ≤ length xs
length-take-filter-filter≤length p q zero xs = z≤n
length-take-filter-filter≤length p q (suc n) [] = z≤n
length-take-filter-filter≤length p q (suc n) (x ∷ xs) with p x
... | false =
  ≤-suc (length-take-filter-filter≤length p q (suc n) xs)
... | true with q x
...   | false =
  ≤-suc (length-take-filter-filter≤length p q (suc n) xs)
...   | true =
  s≤s (length-take-filter-filter≤length p q n xs)

BoundedSubseq : List PostId → List PostId → Nat → Set
BoundedSubseq selected newest limit =
  Subseq selected newest
  ×ₛ length selected ≤ limit
  ×ₛ length selected ≤ length newest

public-selection-bounded :
  (w : World) (limit : Nat) (ids : List PostId) →
  public-selection-mirror w limit ≡ returned-timeline ids →
  BoundedSubseq ids (World.newest-first w) limit
public-selection-bounded w limit ids eq =
  let p = is-post-public-mirror w
      xs = World.newest-first w
      selected = take limit (filterᵇ p xs)
      eq' : returned-timeline selected ≡ returned-timeline ids
      eq' = eq
      selected≡ids = returned-timeline-injective eq'
  in subst
       (λ z → BoundedSubseq z xs limit)
       selected≡ids
       (take-filter-subseq p limit xs
        , take-length≤n limit (filterᵇ p xs)
        , length-take-filter≤length p limit xs)

authenticated-result-bounded :
  (w : World) (sid : SessionId)
  (m : Maybe (CanHaveResult w sid)) (limit : Nat) (ids : List PostId) →
  authenticated-result w sid m limit
    (filter-readable-mirror w sid (World.newest-first w))
  ≡ returned-timeline ids →
  BoundedSubseq ids (World.newest-first w) limit
authenticated-result-bounded w sid nothing limit ids ()
authenticated-result-bounded w sid (just _) limit ids eq =
  let p = can-read-post-mirror w sid
      xs = World.newest-first w
      selected = take limit (filterᵇ p xs)
      eq' : returned-timeline selected ≡ returned-timeline ids
      eq' = eq
      selected≡ids = returned-timeline-injective eq'
  in subst
       (λ z → BoundedSubseq z xs limit)
       selected≡ids
       (take-filter-subseq p limit xs
        , take-length≤n limit (filterᵇ p xs)
        , length-take-filter≤length p limit xs)

personal-result-bounded :
  (w : World) (sid : SessionId)
  (m : Maybe (CanHaveResult w sid)) (limit : Nat) (ids : List PostId) →
  personal-result w sid m limit
    (filter-readable-mirror w sid (World.newest-first w))
  ≡ returned-timeline ids →
  BoundedSubseq ids (World.newest-first w) limit
personal-result-bounded w sid nothing limit ids ()
personal-result-bounded w sid (just (_ , user , _)) limit ids eq =
  let p = can-read-post-mirror w sid
      q = follows-post-author-mirror w user
      xs = World.newest-first w
      selected = take limit (filterᵇ q (filterᵇ p xs))
      eq' : returned-timeline selected ≡ returned-timeline ids
      eq' = eq
      selected≡ids = returned-timeline-injective eq'
  in subst
       (λ z → BoundedSubseq z xs limit)
       selected≡ids
       (take-filter-filter-subseq p q limit xs
       , take-length≤n limit (filterᵇ q (filterᵇ p xs))
       , length-take-filter-filter≤length p q limit xs)

--------------------------------------------------------------------------------
--                  POST / REPLY / DELETE VALIDATION                         --
--------------------------------------------------------------------------------

data Decision (A : Set) : Set where
  accepted         : A → Decision A
  expired-decision : Decision A
  denied-decision  : Decision A

post-decision-from :
  (w : World) (sid : SessionId) → Maybe (CanHaveResult w sid) → String →
  Decision (String ×ₛ String)
post-decision-from w sid nothing txt = expired-decision
post-decision-from w sid (just (acc , user , vs)) txt = accepted (user , txt)

post-decision : World → SessionId → String → Decision (String ×ₛ String)
post-decision w sid txt =
  post-decision-from w sid (can-have-valid-session-mirror w sid) txt

reply-decision-from :
  (w : World) (sid : SessionId) → Maybe (CanHaveResult w sid) →
  String → PostId → Bool → Decision (String ×ₛ String ×ₛ PostId)
reply-decision-from w sid nothing txt ppid readable = expired-decision
reply-decision-from w sid (just (acc , user , vs)) txt ppid true =
  accepted (user , txt , ppid)
reply-decision-from w sid (just (acc , user , vs)) txt ppid false =
  denied-decision

reply-decision : World → SessionId → String → PostId →
  Decision (String ×ₛ String ×ₛ PostId)
reply-decision w sid txt ppid =
  reply-decision-from w sid (can-have-valid-session-mirror w sid)
    txt ppid (can-read-post-mirror w sid ppid)

delete-decision-from :
  (w : World) (sid : SessionId) → Maybe (CanHaveResult w sid) →
  PostId → Decision PostId
delete-decision-from w sid nothing pid = expired-decision
delete-decision-from w sid (just (acc , user , vs)) pid
  with World.post-at w pid
... | nothing = denied-decision
... | just target with Post.author target ≟ₛ user
...   | yes _ = accepted pid
...   | no _ = denied-decision

delete-decision : World → SessionId → PostId → Decision PostId
delete-decision w sid pid =
  delete-decision-from w sid (can-have-valid-session-mirror w sid) pid

maybe-true-true→just :
  {A : Set} (m : Maybe A) → maybe-true m ≡ true →
  Σ A (λ a → m ≡ just a)
maybe-true-true→just nothing ()
maybe-true-true→just (just a) _ = a , refl

no-valid→mirror-nothing :
  (w : World) (sid : SessionId) →
  ¬ (Σ Account (λ acc → Σ String (λ user → ValidSession w sid acc user))) →
  can-have-valid-session-mirror w sid ≡ nothing
no-valid→mirror-nothing w sid ¬valid
  with can-have-valid-session-mirror w sid
... | nothing = refl
... | just (acc , user , vs) = ⊥-elim (¬valid (acc , user , vs))

valid→mirror-just :
  (w : World) (sid : SessionId) (acc : Account) (user : String)
  (vs : ValidSession w sid acc user) →
  Σ (CanHaveResult w sid) (λ r → can-have-valid-session-mirror w sid ≡ just r)
valid→mirror-just w sid acc user vs =
  maybe-true-true→just (can-have-valid-session-mirror w sid)
    (mirror-succeeds-of-valid w sid acc user vs)

any-valid→mirror-just :
  (w : World) (sid : SessionId) →
  Σ Account (λ acc → Σ String (λ user → ValidSession w sid acc user)) →
  Σ (CanHaveResult w sid) (λ r → can-have-valid-session-mirror w sid ≡ just r)
any-valid→mirror-just w sid (acc , user , vs) =
  valid→mirror-just w sid acc user vs

mirror-just-user≡ :
  (w : World) (sid : SessionId) (acc : Account) (user : String)
  (vs : ValidSession w sid acc user) (r : CanHaveResult w sid) →
  can-have-valid-session-mirror w sid ≡ just r →
  proj₁ (proj₂ r) ≡ user
mirror-just-user≡ w sid acc user vs r eq =
  active-injective
    (trans (sym (proj₁ (successful-result-returns-active-username w sid r eq)))
      (ValidSession.session-unchanged vs))

not-can-read→mirror-false :
  (w : World) (sid : SessionId) (pid : PostId) →
  ¬ CanReadPost w sid pid →
  can-read-post-mirror w sid pid ≡ false
not-can-read→mirror-false w sid pid ¬cr
  with can-read-post-mirror w sid pid in b
... | true = ⊥-elim (¬cr (can-read-post-mirror-true→CanReadPost w sid pid b))
... | false = refl

post-decision-nothing :
  (w : World) (sid : SessionId) (txt : String) →
  can-have-valid-session-mirror w sid ≡ nothing →
  post-decision w sid txt ≡ expired-decision
post-decision-nothing w sid txt eq =
  cong (λ m → post-decision-from w sid m txt) eq

post-decision-just :
  (w : World) (sid : SessionId) (txt : String)
  (acc : Account) (user : String) (vs : ValidSession w sid acc user) →
  can-have-valid-session-mirror w sid ≡ just (acc , user , vs) →
  post-decision w sid txt ≡ accepted (user , txt)
post-decision-just w sid txt acc user vs eq =
  cong (λ m → post-decision-from w sid m txt) eq

reply-decision-nothing :
  (w : World) (sid : SessionId) (txt : String) (ppid : PostId) →
  can-have-valid-session-mirror w sid ≡ nothing →
  reply-decision w sid txt ppid ≡ expired-decision
reply-decision-nothing w sid txt ppid eq =
  cong
    (λ m → reply-decision-from w sid m txt ppid
      (can-read-post-mirror w sid ppid))
    eq

reply-decision-just-readable :
  (w : World) (sid : SessionId) (txt : String) (ppid : PostId)
  (acc : Account) (user : String) (vs : ValidSession w sid acc user) →
  can-have-valid-session-mirror w sid ≡ just (acc , user , vs) →
  can-read-post-mirror w sid ppid ≡ true →
  reply-decision w sid txt ppid ≡ accepted (user , txt , ppid)
reply-decision-just-readable w sid txt ppid acc user vs eqm eqr =
  trans
    (cong
      (λ m → reply-decision-from w sid m txt ppid
        (can-read-post-mirror w sid ppid))
      eqm)
    (cong
      (λ readable → reply-decision-from w sid (just (acc , user , vs))
        txt ppid readable)
      eqr)

reply-decision-just-unreadable :
  (w : World) (sid : SessionId) (txt : String) (ppid : PostId)
  (acc : Account) (user : String) (vs : ValidSession w sid acc user) →
  can-have-valid-session-mirror w sid ≡ just (acc , user , vs) →
  can-read-post-mirror w sid ppid ≡ false →
  reply-decision w sid txt ppid ≡ denied-decision
reply-decision-just-unreadable w sid txt ppid acc user vs eqm eqr =
  trans
    (cong
      (λ m → reply-decision-from w sid m txt ppid
        (can-read-post-mirror w sid ppid))
      eqm)
    (cong
      (λ readable → reply-decision-from w sid (just (acc , user , vs))
        txt ppid readable)
      eqr)

delete-decision-nothing :
  (w : World) (sid : SessionId) (pid : PostId) →
  can-have-valid-session-mirror w sid ≡ nothing →
  delete-decision w sid pid ≡ expired-decision
delete-decision-nothing w sid pid eq =
  cong (λ m → delete-decision-from w sid m pid) eq

delete-from-just-missing :
  (w : World) (sid : SessionId) (pid : PostId)
  (acc : Account) (user : String) (vs : ValidSession w sid acc user) →
  World.post-at w pid ≡ nothing →
  delete-decision-from w sid (just (acc , user , vs)) pid
  ≡ denied-decision
delete-from-just-missing w sid pid acc user vs pst
  rewrite pst = refl

delete-decision-just-missing :
  (w : World) (sid : SessionId) (pid : PostId)
  (acc : Account) (user : String) (vs : ValidSession w sid acc user) →
  can-have-valid-session-mirror w sid ≡ just (acc , user , vs) →
  World.post-at w pid ≡ nothing →
  delete-decision w sid pid ≡ denied-decision
delete-decision-just-missing w sid pid acc user vs eqm pst =
  trans
    (cong (λ m → delete-decision-from w sid m pid) eqm)
    (delete-from-just-missing w sid pid acc user vs pst)

delete-from-just-author :
  (w : World) (sid : SessionId) (pid : PostId)
  (acc : Account) (user : String) (vs : ValidSession w sid acc user)
  (target : Post) →
  World.post-at w pid ≡ just target →
  Post.author target ≡ user →
  delete-decision-from w sid (just (acc , user , vs)) pid
  ≡ accepted pid
delete-from-just-author w sid pid acc user vs target pst eqa
  rewrite pst
  with Post.author target ≟ₛ user
... | yes _ = refl
... | no ne = ⊥-elim (ne eqa)

delete-decision-just-author :
  (w : World) (sid : SessionId) (pid : PostId)
  (acc : Account) (user : String) (vs : ValidSession w sid acc user)
  (target : Post) →
  can-have-valid-session-mirror w sid ≡ just (acc , user , vs) →
  World.post-at w pid ≡ just target →
  Post.author target ≡ user →
  delete-decision w sid pid ≡ accepted pid
delete-decision-just-author w sid pid acc user vs target eqm pst eqa =
  trans
    (cong (λ m → delete-decision-from w sid m pid) eqm)
    (delete-from-just-author w sid pid acc user vs target pst eqa)

delete-from-just-not-author :
  (w : World) (sid : SessionId) (pid : PostId)
  (acc : Account) (user : String) (vs : ValidSession w sid acc user)
  (target : Post) →
  World.post-at w pid ≡ just target →
  Post.author target ≢ user →
  delete-decision-from w sid (just (acc , user , vs)) pid
  ≡ denied-decision
delete-from-just-not-author w sid pid acc user vs target pst nea
  rewrite pst
  with Post.author target ≟ₛ user
... | yes eq = ⊥-elim (nea eq)
... | no _ = refl

delete-decision-just-not-author :
  (w : World) (sid : SessionId) (pid : PostId)
  (acc : Account) (user : String) (vs : ValidSession w sid acc user)
  (target : Post) →
  can-have-valid-session-mirror w sid ≡ just (acc , user , vs) →
  World.post-at w pid ≡ just target →
  Post.author target ≢ user →
  delete-decision w sid pid ≡ denied-decision
delete-decision-just-not-author w sid pid acc user vs target eqm pst nea =
  trans
    (cong (λ m → delete-decision-from w sid m pid) eqm)
    (delete-from-just-not-author w sid pid acc user vs target pst nea)

-- Aligns with prop_selection_ids_are_bounded_order_preserving_subsequence.
selection-bounded-subsequence :
  (w : World) (sid : SessionId) (limit : Nat) →
  ((ids : List PostId) →
    public-selection-mirror w limit ≡ returned-timeline ids →
    BoundedSubseq ids (World.newest-first w) limit)
  ×ₛ ((ids : List PostId) →
    authenticated-selection-mirror w sid limit ≡ returned-timeline ids →
    BoundedSubseq ids (World.newest-first w) limit)
  ×ₛ ((ids : List PostId) →
    personal-selection-mirror w sid limit ≡ returned-timeline ids →
    BoundedSubseq ids (World.newest-first w) limit)
selection-bounded-subsequence w sid limit =
  public-selection-bounded w limit
  , (λ ids eq →
      authenticated-result-bounded w sid
        (can-have-valid-session-mirror w sid) limit ids eq)
  , (λ ids eq →
      personal-result-bounded w sid
        (can-have-valid-session-mirror w sid) limit ids eq)

no-valid→failed-access :
  (w : World) (sid : SessionId) (cmd : Command) →
  extract-sid cmd ≡ just sid →
  ¬ (Σ Account (λ acc → Σ String (λ user → ValidSession w sid acc user))) →
  Step w cmd w expired
no-valid→failed-access w sid cmd eq ¬valid =
  failed-access λ { {sid'} eq' (acc , user , vs) →
    ¬valid (acc , user ,
      subst (λ s → ValidSession w s acc user)
        (just-injective (trans (sym eq') eq)) vs) }

post-expired-step :
  (w : World) (sid : SessionId) (txt : String) →
  ¬ (Σ Account (λ acc → Σ String (λ user → ValidSession w sid acc user))) →
  Step w (publish sid txt nothing) w expired
post-expired-step w sid txt =
  no-valid→failed-access w sid (publish sid txt nothing) refl

reply-expired-step :
  (w : World) (sid : SessionId) (txt : String) (ppid : PostId) →
  ¬ (Σ Account (λ acc → Σ String (λ user → ValidSession w sid acc user))) →
  Step w (publish sid txt (just ppid)) w expired
reply-expired-step w sid txt ppid =
  no-valid→failed-access w sid (publish sid txt (just ppid)) refl

delete-expired-step :
  (w : World) (sid : SessionId) (pid : PostId) →
  ¬ (Σ Account (λ acc → Σ String (λ user → ValidSession w sid acc user))) →
  Step w (delete sid pid) w expired
delete-expired-step w sid pid =
  no-valid→failed-access w sid (delete sid pid) refl

post-success-step-mirror :
  (w : World) (sid : SessionId) (txt : String) (after : World)
  (p : PostId) →
  Step w (publish sid txt nothing) after (created-post p) →
  Σ (CanHaveResult w sid) (λ r →
    can-have-valid-session-mirror w sid ≡ just r
    ×ₛ post-decision w sid txt
        ≡ accepted (proj₁ (proj₂ r) , txt))
post-success-step-mirror w sid txt after p (successful-post vs _ _ _) =
  let r , eqm = any-valid→mirror-just w sid (_ , _ , vs)
  in r , eqm , post-decision-just w sid txt
       (proj₁ r) (proj₁ (proj₂ r)) (proj₂ (proj₂ r)) eqm

post-expired-step-decision :
  (w : World) (sid : SessionId) (txt : String) (after : World) →
  Step w (publish sid txt nothing) after expired →
  post-decision w sid txt ≡ expired-decision
post-expired-step-decision w sid txt after (failed-access ¬valid) =
  post-decision-nothing w sid txt
    (no-valid→mirror-nothing w sid (¬valid refl))

-- Aligns with prop_post_decision_matches_spec.
post-decision-matches-spec :
  (w : World) (sid : SessionId) (txt : String) →
  (∀ {acc} {user} (vs : ValidSession w sid acc user) →
    Σ (CanHaveResult w sid) (λ r →
      can-have-valid-session-mirror w sid ≡ just r
      ×ₛ proj₁ (proj₂ r) ≡ user
      ×ₛ post-decision w sid txt ≡ accepted (user , txt)))
  ×ₛ
  (¬ (Σ Account (λ acc → Σ String (λ user → ValidSession w sid acc user))) →
    post-decision w sid txt ≡ expired-decision
    ×ₛ Step w (publish sid txt nothing) w expired)
  ×ₛ
  (∀ {after p} →
    Step w (publish sid txt nothing) after (created-post p) →
    Σ (CanHaveResult w sid) (λ r →
      can-have-valid-session-mirror w sid ≡ just r
      ×ₛ post-decision w sid txt
          ≡ accepted (proj₁ (proj₂ r) , txt)))
  ×ₛ
  (∀ {after} →
    Step w (publish sid txt nothing) after expired →
    post-decision w sid txt ≡ expired-decision)
post-decision-matches-spec w sid txt =
  (λ {acc} {user} vs →
    let r , eqm = valid→mirror-just w sid acc user vs
        user-eq = mirror-just-user≡ w sid acc user vs r eqm
        dec-eq = post-decision-just w sid txt
          (proj₁ r) (proj₁ (proj₂ r)) (proj₂ (proj₂ r)) eqm
    in r , eqm , user-eq ,
       trans dec-eq (cong (λ u → accepted (u , txt)) user-eq))
  , (λ ¬valid →
      let eqm = no-valid→mirror-nothing w sid ¬valid
      in post-decision-nothing w sid txt eqm
         , post-expired-step w sid txt ¬valid)
  , (λ {after} {p} step →
      post-success-step-mirror w sid txt after p step)
  , (λ {after} step → post-expired-step-decision w sid txt after step)

reply-success-step-mirror :
  (w : World) (sid : SessionId) (txt : String) (ppid : PostId)
  (after : World) (p : PostId) →
  Step w (publish sid txt (just ppid)) after (created-post p) →
  Σ (CanHaveResult w sid) (λ r →
    can-have-valid-session-mirror w sid ≡ just r
    ×ₛ reply-decision w sid txt ppid
        ≡ accepted (proj₁ (proj₂ r) , txt , ppid))
reply-success-step-mirror w sid txt ppid after p
    (successful-reply vs _ _ cr _ _ _ _ _ _) =
  let r , eqm = any-valid→mirror-just w sid (_ , _ , vs)
      eqr = can-read-post-mirror-complete w sid ppid cr
  in r , eqm , reply-decision-just-readable w sid txt ppid
       (proj₁ r) (proj₁ (proj₂ r)) (proj₂ (proj₂ r)) eqm eqr

reply-expired-step-decision :
  (w : World) (sid : SessionId) (txt : String) (ppid : PostId)
  (after : World) →
  Step w (publish sid txt (just ppid)) after expired →
  reply-decision w sid txt ppid ≡ expired-decision
reply-expired-step-decision w sid txt ppid after (failed-access ¬valid) =
  reply-decision-nothing w sid txt ppid
    (no-valid→mirror-nothing w sid (¬valid refl))

reply-denied-step-decision :
  (w : World) (sid : SessionId) (txt : String) (ppid : PostId)
  (after : World) →
  Step w (publish sid txt (just ppid)) after denied →
  reply-decision w sid txt ppid ≡ denied-decision
reply-denied-step-decision w sid txt ppid after (failed-reply vs ¬cr) =
  let r , eqm = any-valid→mirror-just w sid (_ , _ , vs)
  in reply-decision-just-unreadable w sid txt ppid
       (proj₁ r) (proj₁ (proj₂ r)) (proj₂ (proj₂ r)) eqm
       (not-can-read→mirror-false w sid ppid ¬cr)

-- Aligns with prop_reply_decision_matches_spec.
reply-decision-matches-spec :
  (w : World) (sid : SessionId) (txt : String) (ppid : PostId) →
  (∀ {acc} {user} (vs : ValidSession w sid acc user) →
    CanReadPost w sid ppid →
    Σ (CanHaveResult w sid) (λ r →
      can-have-valid-session-mirror w sid ≡ just r
      ×ₛ proj₁ (proj₂ r) ≡ user
      ×ₛ reply-decision w sid txt ppid
          ≡ accepted (user , txt , ppid)))
  ×ₛ
  (¬ (Σ Account (λ acc → Σ String (λ user → ValidSession w sid acc user))) →
    reply-decision w sid txt ppid ≡ expired-decision)
  ×ₛ
  (∀ {acc} {user} (vs : ValidSession w sid acc user) →
    ¬ CanReadPost w sid ppid →
    reply-decision w sid txt ppid ≡ denied-decision
    ×ₛ Step w (publish sid txt (just ppid)) w denied)
  ×ₛ
  (∀ {after p} →
    Step w (publish sid txt (just ppid)) after (created-post p) →
    Σ (CanHaveResult w sid) (λ r →
      can-have-valid-session-mirror w sid ≡ just r
      ×ₛ reply-decision w sid txt ppid
          ≡ accepted (proj₁ (proj₂ r) , txt , ppid)))
  ×ₛ
  (∀ {after} →
    Step w (publish sid txt (just ppid)) after expired →
    reply-decision w sid txt ppid ≡ expired-decision)
  ×ₛ
  (∀ {after} →
    Step w (publish sid txt (just ppid)) after denied →
    reply-decision w sid txt ppid ≡ denied-decision)
reply-decision-matches-spec w sid txt ppid =
  (λ {acc} {user} vs cr →
    let r , eqm = valid→mirror-just w sid acc user vs
        user-eq = mirror-just-user≡ w sid acc user vs r eqm
        eqr = can-read-post-mirror-complete w sid ppid cr
        dec-eq = reply-decision-just-readable w sid txt ppid
          (proj₁ r) (proj₁ (proj₂ r)) (proj₂ (proj₂ r)) eqm eqr
    in r , eqm , user-eq ,
       trans dec-eq (cong (λ u → accepted (u , txt , ppid)) user-eq))
  , (λ ¬valid →
      reply-decision-nothing w sid txt ppid
        (no-valid→mirror-nothing w sid ¬valid))
  , (λ {acc} {user} vs ¬cr →
      let r , eqm = valid→mirror-just w sid acc user vs
          dec-eq = reply-decision-just-unreadable w sid txt ppid
            (proj₁ r) (proj₁ (proj₂ r)) (proj₂ (proj₂ r)) eqm
            (not-can-read→mirror-false w sid ppid ¬cr)
      in dec-eq , failed-reply vs ¬cr)
  , (λ {after} {p} step →
      reply-success-step-mirror w sid txt ppid after p step)
  , (λ {after} step →
      reply-expired-step-decision w sid txt ppid after step)
  , (λ {after} step →
      reply-denied-step-decision w sid txt ppid after step)

delete-success-step-mirror :
  (w : World) (sid : SessionId) (pid : PostId) (after : World) →
  Step w (delete sid pid) after success →
  Σ (CanHaveResult w sid) (λ r →
    can-have-valid-session-mirror w sid ≡ just r
    ×ₛ delete-decision w sid pid ≡ accepted pid)
delete-success-step-mirror w sid pid after
    (delete-post {post = target} vs pst _ au _ _ _ _ _ _) =
  let r , eqm = any-valid→mirror-just w sid (_ , _ , vs)
      user-eq = active-injective
        (trans
          (sym (proj₁ (successful-result-returns-active-username w sid r eqm)))
          (ValidSession.session-unchanged vs))
      eqa = trans au (sym user-eq)
  in r , eqm , delete-decision-just-author w sid pid
       (proj₁ r) (proj₁ (proj₂ r)) (proj₂ (proj₂ r))
       target eqm pst eqa

delete-denied-step-decision :
  (w : World) (sid : SessionId) (pid : PostId) (after : World) →
  Step w (delete sid pid) after denied →
  delete-decision w sid pid ≡ denied-decision
delete-denied-step-decision w sid pid after
    (failed-delete-non-existant-post vs pst) =
  let r , eqm = any-valid→mirror-just w sid (_ , _ , vs)
  in delete-decision-just-missing w sid pid
       (proj₁ r) (proj₁ (proj₂ r)) (proj₂ (proj₂ r)) eqm pst
delete-denied-step-decision w sid pid after
    (failed-delete-not-author {post = target} vs pst ne) =
  let r , eqm = any-valid→mirror-just w sid (_ , _ , vs)
      user-eq = active-injective
        (trans
          (sym (proj₁ (successful-result-returns-active-username w sid r eqm)))
          (ValidSession.session-unchanged vs))
      ne' = λ eq → ne (trans eq user-eq)
  in delete-decision-just-not-author w sid pid
       (proj₁ r) (proj₁ (proj₂ r)) (proj₂ (proj₂ r))
       target eqm pst ne'

delete-expired-step-decision :
  (w : World) (sid : SessionId) (pid : PostId) (after : World) →
  Step w (delete sid pid) after expired →
  delete-decision w sid pid ≡ expired-decision
delete-expired-step-decision w sid pid after (failed-access ¬valid) =
  delete-decision-nothing w sid pid
    (no-valid→mirror-nothing w sid (¬valid refl))

-- Aligns with prop_delete_decision_matches_spec.
delete-decision-matches-spec :
  (w : World) (sid : SessionId) (pid : PostId) →
  (∀ {acc} {user} (vs : ValidSession w sid acc user) →
    World.post-at w pid ≡ nothing →
    delete-decision w sid pid ≡ denied-decision
    ×ₛ Step w (delete sid pid) w denied)
  ×ₛ
  (∀ {acc} {user} (vs : ValidSession w sid acc user) (target : Post) →
    World.post-at w pid ≡ just target →
    Post.author target ≢ user →
    delete-decision w sid pid ≡ denied-decision
    ×ₛ Step w (delete sid pid) w denied)
  ×ₛ
  (∀ {acc} {user} (vs : ValidSession w sid acc user) (target : Post) →
    World.post-at w pid ≡ just target →
    Post.author target ≡ user →
    delete-decision w sid pid ≡ accepted pid)
  ×ₛ
  (¬ (Σ Account (λ acc → Σ String (λ user → ValidSession w sid acc user))) →
    delete-decision w sid pid ≡ expired-decision
    ×ₛ Step w (delete sid pid) w expired)
  ×ₛ
  (∀ {after} →
    Step w (delete sid pid) after success →
    Σ (CanHaveResult w sid) (λ r →
      can-have-valid-session-mirror w sid ≡ just r
      ×ₛ delete-decision w sid pid ≡ accepted pid))
  ×ₛ
  (∀ {after} →
    Step w (delete sid pid) after denied →
    delete-decision w sid pid ≡ denied-decision)
  ×ₛ
  (∀ {after} →
    Step w (delete sid pid) after expired →
    delete-decision w sid pid ≡ expired-decision)
delete-decision-matches-spec w sid pid =
  (λ {acc} {user} vs pst →
    let r , eqm = valid→mirror-just w sid acc user vs
    in delete-decision-just-missing w sid pid
         (proj₁ r) (proj₁ (proj₂ r)) (proj₂ (proj₂ r)) eqm pst
       , failed-delete-non-existant-post vs pst)
  , (λ {acc} {user} vs target pst ne →
      let r , eqm = valid→mirror-just w sid acc user vs
          user-eq = mirror-just-user≡ w sid acc user vs r eqm
          ne' = λ eq → ne (trans eq user-eq)
      in delete-decision-just-not-author w sid pid
           (proj₁ r) (proj₁ (proj₂ r)) (proj₂ (proj₂ r))
           target eqm pst ne'
         , failed-delete-not-author vs pst ne)
  , (λ {acc} {user} vs target pst eqa →
      let r , eqm = valid→mirror-just w sid acc user vs
          user-eq = mirror-just-user≡ w sid acc user vs r eqm
          eqa' = trans eqa (sym user-eq)
      in delete-decision-just-author w sid pid
           (proj₁ r) (proj₁ (proj₂ r)) (proj₂ (proj₂ r))
           target eqm pst eqa')
  , (λ ¬valid →
      let eqm = no-valid→mirror-nothing w sid ¬valid
      in delete-decision-nothing w sid pid eqm
         , delete-expired-step w sid pid ¬valid)
  , (λ {after} step → delete-success-step-mirror w sid pid after step)
  , (λ {after} step → delete-denied-step-decision w sid pid after step)
  , (λ {after} step → delete-expired-step-decision w sid pid after step)

-- Aligns with prop_expired_dominates_denied.
expired-dominates-denied :
  (w : World) (sid : SessionId) (txt : String) (ppid : PostId)
  (pid : PostId) →
  ¬ (Σ Account (λ acc → Σ String (λ user → ValidSession w sid acc user))) →
  post-decision w sid txt ≡ expired-decision
  ×ₛ reply-decision w sid txt ppid ≡ expired-decision
  ×ₛ delete-decision w sid pid ≡ expired-decision
  ×ₛ Step w (publish sid txt nothing) w expired
  ×ₛ Step w (publish sid txt (just ppid)) w expired
  ×ₛ Step w (delete sid pid) w expired
expired-dominates-denied w sid txt ppid pid ¬valid =
  let eqm = no-valid→mirror-nothing w sid ¬valid
  in post-decision-nothing w sid txt eqm
     , reply-decision-nothing w sid txt ppid eqm
     , delete-decision-nothing w sid pid eqm
     , post-expired-step w sid txt ¬valid
     , reply-expired-step w sid txt ppid ¬valid
     , delete-expired-step w sid pid ¬valid

--------------------------------------------------------------------------------
--              LIKE / UNLIKE / FOLLOW / UNFOLLOW VALIDATION                  --
--------------------------------------------------------------------------------

like-decision-from :
  (w : World) (sid : SessionId) → Maybe (CanHaveResult w sid) →
  PostId → Bool → Decision (String ×ₛ PostId)
like-decision-from w sid nothing pid readable = expired-decision
like-decision-from w sid (just (acc , user , vs)) pid true = accepted (user , pid)
like-decision-from w sid (just (acc , user , vs)) pid false = denied-decision

like-decision : World → SessionId → PostId → Decision (String ×ₛ PostId)
like-decision w sid pid =
  like-decision-from w sid (can-have-valid-session-mirror w sid)
    pid (can-read-post-mirror w sid pid)

unlike-decision-from :
  (w : World) (sid : SessionId) → Maybe (CanHaveResult w sid) →
  PostId → Bool → Decision (String ×ₛ PostId)
unlike-decision-from w sid nothing pid readable = expired-decision
unlike-decision-from w sid (just (acc , user , vs)) pid true = accepted (user , pid)
unlike-decision-from w sid (just (acc , user , vs)) pid false = denied-decision

unlike-decision : World → SessionId → PostId → Decision (String ×ₛ PostId)
unlike-decision w sid pid =
  unlike-decision-from w sid (can-have-valid-session-mirror w sid)
    pid (can-read-post-mirror w sid pid)

follow-decision-from :
  (w : World) (sid : SessionId) → Maybe (CanHaveResult w sid) →
  String → Decision (String ×ₛ String)
follow-decision-from w sid nothing followee = expired-decision
follow-decision-from w sid (just (acc , user , vs)) followee =
  accepted (user , followee)

follow-decision : World → SessionId → String → Decision (String ×ₛ String)
follow-decision w sid followee =
  follow-decision-from w sid (can-have-valid-session-mirror w sid) followee

unfollow-decision-from :
  (w : World) (sid : SessionId) → Maybe (CanHaveResult w sid) →
  String → Decision (String ×ₛ String)
unfollow-decision-from w sid nothing followee = expired-decision
unfollow-decision-from w sid (just (acc , user , vs)) followee =
  accepted (user , followee)

unfollow-decision : World → SessionId → String → Decision (String ×ₛ String)
unfollow-decision w sid followee =
  unfollow-decision-from w sid (can-have-valid-session-mirror w sid) followee

like-decision-nothing :
  (w : World) (sid : SessionId) (pid : PostId) →
  can-have-valid-session-mirror w sid ≡ nothing →
  like-decision w sid pid ≡ expired-decision
like-decision-nothing w sid pid eq =
  cong
    (λ m → like-decision-from w sid m pid
      (can-read-post-mirror w sid pid))
    eq

like-decision-just-readable :
  (w : World) (sid : SessionId) (pid : PostId)
  (acc : Account) (user : String) (vs : ValidSession w sid acc user) →
  can-have-valid-session-mirror w sid ≡ just (acc , user , vs) →
  can-read-post-mirror w sid pid ≡ true →
  like-decision w sid pid ≡ accepted (user , pid)
like-decision-just-readable w sid pid acc user vs eqm eqr =
  trans
    (cong
      (λ m → like-decision-from w sid m pid
        (can-read-post-mirror w sid pid))
      eqm)
    (cong
      (λ readable → like-decision-from w sid (just (acc , user , vs))
        pid readable)
      eqr)

like-decision-just-unreadable :
  (w : World) (sid : SessionId) (pid : PostId)
  (acc : Account) (user : String) (vs : ValidSession w sid acc user) →
  can-have-valid-session-mirror w sid ≡ just (acc , user , vs) →
  can-read-post-mirror w sid pid ≡ false →
  like-decision w sid pid ≡ denied-decision
like-decision-just-unreadable w sid pid acc user vs eqm eqr =
  trans
    (cong
      (λ m → like-decision-from w sid m pid
        (can-read-post-mirror w sid pid))
      eqm)
    (cong
      (λ readable → like-decision-from w sid (just (acc , user , vs))
        pid readable)
      eqr)

unlike-decision-nothing :
  (w : World) (sid : SessionId) (pid : PostId) →
  can-have-valid-session-mirror w sid ≡ nothing →
  unlike-decision w sid pid ≡ expired-decision
unlike-decision-nothing w sid pid eq =
  cong
    (λ m → unlike-decision-from w sid m pid
      (can-read-post-mirror w sid pid))
    eq

unlike-decision-just-readable :
  (w : World) (sid : SessionId) (pid : PostId)
  (acc : Account) (user : String) (vs : ValidSession w sid acc user) →
  can-have-valid-session-mirror w sid ≡ just (acc , user , vs) →
  can-read-post-mirror w sid pid ≡ true →
  unlike-decision w sid pid ≡ accepted (user , pid)
unlike-decision-just-readable w sid pid acc user vs eqm eqr =
  trans
    (cong
      (λ m → unlike-decision-from w sid m pid
        (can-read-post-mirror w sid pid))
      eqm)
    (cong
      (λ readable → unlike-decision-from w sid (just (acc , user , vs))
        pid readable)
      eqr)

unlike-decision-just-unreadable :
  (w : World) (sid : SessionId) (pid : PostId)
  (acc : Account) (user : String) (vs : ValidSession w sid acc user) →
  can-have-valid-session-mirror w sid ≡ just (acc , user , vs) →
  can-read-post-mirror w sid pid ≡ false →
  unlike-decision w sid pid ≡ denied-decision
unlike-decision-just-unreadable w sid pid acc user vs eqm eqr =
  trans
    (cong
      (λ m → unlike-decision-from w sid m pid
        (can-read-post-mirror w sid pid))
      eqm)
    (cong
      (λ readable → unlike-decision-from w sid (just (acc , user , vs))
        pid readable)
      eqr)

follow-decision-nothing :
  (w : World) (sid : SessionId) (followee : String) →
  can-have-valid-session-mirror w sid ≡ nothing →
  follow-decision w sid followee ≡ expired-decision
follow-decision-nothing w sid followee eq =
  cong (λ m → follow-decision-from w sid m followee) eq

follow-decision-just :
  (w : World) (sid : SessionId) (followee : String)
  (acc : Account) (user : String) (vs : ValidSession w sid acc user) →
  can-have-valid-session-mirror w sid ≡ just (acc , user , vs) →
  follow-decision w sid followee ≡ accepted (user , followee)
follow-decision-just w sid followee acc user vs eq =
  cong (λ m → follow-decision-from w sid m followee) eq

unfollow-decision-nothing :
  (w : World) (sid : SessionId) (followee : String) →
  can-have-valid-session-mirror w sid ≡ nothing →
  unfollow-decision w sid followee ≡ expired-decision
unfollow-decision-nothing w sid followee eq =
  cong (λ m → unfollow-decision-from w sid m followee) eq

unfollow-decision-just :
  (w : World) (sid : SessionId) (followee : String)
  (acc : Account) (user : String) (vs : ValidSession w sid acc user) →
  can-have-valid-session-mirror w sid ≡ just (acc , user , vs) →
  unfollow-decision w sid followee ≡ accepted (user , followee)
unfollow-decision-just w sid followee acc user vs eq =
  cong (λ m → unfollow-decision-from w sid m followee) eq

like-expired-step :
  (w : World) (sid : SessionId) (pid : PostId) →
  ¬ (Σ Account (λ acc → Σ String (λ user → ValidSession w sid acc user))) →
  Step w (like sid pid) w expired
like-expired-step w sid pid ¬valid =
  no-valid→failed-access w sid (like sid pid) refl ¬valid

unlike-expired-step :
  (w : World) (sid : SessionId) (pid : PostId) →
  ¬ (Σ Account (λ acc → Σ String (λ user → ValidSession w sid acc user))) →
  Step w (unlike sid pid) w expired
unlike-expired-step w sid pid ¬valid =
  no-valid→failed-access w sid (unlike sid pid) refl ¬valid

follow-expired-step :
  (w : World) (sid : SessionId) (followee : String) →
  ¬ (Σ Account (λ acc → Σ String (λ user → ValidSession w sid acc user))) →
  Step w (follow sid followee) w expired
follow-expired-step w sid followee ¬valid =
  no-valid→failed-access w sid (follow sid followee) refl ¬valid

unfollow-expired-step :
  (w : World) (sid : SessionId) (followee : String) →
  ¬ (Σ Account (λ acc → Σ String (λ user → ValidSession w sid acc user))) →
  Step w (unfollow sid followee) w expired
unfollow-expired-step w sid followee ¬valid =
  no-valid→failed-access w sid (unfollow sid followee) refl ¬valid

like-success-step-mirror :
  (w : World) (sid : SessionId) (pid : PostId) (after : World) →
  Step w (like sid pid) after success →
  Σ (CanHaveResult w sid) (λ r →
    can-have-valid-session-mirror w sid ≡ just r
    ×ₛ like-decision w sid pid
        ≡ accepted (proj₁ (proj₂ r) , pid))
like-success-step-mirror w sid pid after
    (like-post vs cr _ _ _ _ _ _ _ _ _ _ _) =
  let r , eqm = any-valid→mirror-just w sid (_ , _ , vs)
      eqr = can-read-post-mirror-complete w sid pid cr
  in r , eqm , like-decision-just-readable w sid pid
       (proj₁ r) (proj₁ (proj₂ r)) (proj₂ (proj₂ r)) eqm eqr

like-expired-step-decision :
  (w : World) (sid : SessionId) (pid : PostId) (after : World) →
  Step w (like sid pid) after expired →
  like-decision w sid pid ≡ expired-decision
like-expired-step-decision w sid pid after (failed-access ¬valid) =
  like-decision-nothing w sid pid
    (no-valid→mirror-nothing w sid (¬valid refl))

like-denied-step-decision :
  (w : World) (sid : SessionId) (pid : PostId) (after : World) →
  Step w (like sid pid) after denied →
  like-decision w sid pid ≡ denied-decision
like-denied-step-decision w sid pid after (failed-like-post vs ¬cr) =
  let r , eqm = any-valid→mirror-just w sid (_ , _ , vs)
  in like-decision-just-unreadable w sid pid
       (proj₁ r) (proj₁ (proj₂ r)) (proj₂ (proj₂ r)) eqm
       (not-can-read→mirror-false w sid pid ¬cr)

-- Aligns with prop_like_decision_matches_spec.
like-decision-matches-spec :
  (w : World) (sid : SessionId) (pid : PostId) →
  (∀ {acc} {user} (vs : ValidSession w sid acc user) →
    CanReadPost w sid pid →
    Σ (CanHaveResult w sid) (λ r →
      can-have-valid-session-mirror w sid ≡ just r
      ×ₛ proj₁ (proj₂ r) ≡ user
      ×ₛ like-decision w sid pid ≡ accepted (user , pid)))
  ×ₛ
  (¬ (Σ Account (λ acc → Σ String (λ user → ValidSession w sid acc user))) →
    like-decision w sid pid ≡ expired-decision
    ×ₛ Step w (like sid pid) w expired)
  ×ₛ
  (∀ {acc} {user} (vs : ValidSession w sid acc user) →
    ¬ CanReadPost w sid pid →
    like-decision w sid pid ≡ denied-decision
    ×ₛ Step w (like sid pid) w denied)
  ×ₛ
  (∀ {after} →
    Step w (like sid pid) after success →
    Σ (CanHaveResult w sid) (λ r →
      can-have-valid-session-mirror w sid ≡ just r
      ×ₛ like-decision w sid pid
          ≡ accepted (proj₁ (proj₂ r) , pid)))
  ×ₛ
  (∀ {after} →
    Step w (like sid pid) after expired →
    like-decision w sid pid ≡ expired-decision)
  ×ₛ
  (∀ {after} →
    Step w (like sid pid) after denied →
    like-decision w sid pid ≡ denied-decision)
like-decision-matches-spec w sid pid =
  (λ {acc} {user} vs cr →
    let r , eqm = valid→mirror-just w sid acc user vs
        user-eq = mirror-just-user≡ w sid acc user vs r eqm
        eqr = can-read-post-mirror-complete w sid pid cr
        dec-eq = like-decision-just-readable w sid pid
          (proj₁ r) (proj₁ (proj₂ r)) (proj₂ (proj₂ r)) eqm eqr
    in r , eqm , user-eq ,
       trans dec-eq (cong (λ u → accepted (u , pid)) user-eq))
  , (λ ¬valid →
      let eqm = no-valid→mirror-nothing w sid ¬valid
      in like-decision-nothing w sid pid eqm
         , like-expired-step w sid pid ¬valid)
  , (λ {acc} {user} vs ¬cr →
      let r , eqm = valid→mirror-just w sid acc user vs
          dec-eq = like-decision-just-unreadable w sid pid
            (proj₁ r) (proj₁ (proj₂ r)) (proj₂ (proj₂ r)) eqm
            (not-can-read→mirror-false w sid pid ¬cr)
      in dec-eq , failed-like-post vs ¬cr)
  , (λ {after} step → like-success-step-mirror w sid pid after step)
  , (λ {after} step → like-expired-step-decision w sid pid after step)
  , (λ {after} step → like-denied-step-decision w sid pid after step)

unlike-success-step-mirror :
  (w : World) (sid : SessionId) (pid : PostId) (after : World) →
  Step w (unlike sid pid) after success →
  Σ (CanHaveResult w sid) (λ r →
    can-have-valid-session-mirror w sid ≡ just r
    ×ₛ unlike-decision w sid pid
        ≡ accepted (proj₁ (proj₂ r) , pid))
unlike-success-step-mirror w sid pid after
    (unlike-post vs cr _ _ _ _ _ _ _ _ _ _ _) =
  let r , eqm = any-valid→mirror-just w sid (_ , _ , vs)
      eqr = can-read-post-mirror-complete w sid pid cr
  in r , eqm , unlike-decision-just-readable w sid pid
       (proj₁ r) (proj₁ (proj₂ r)) (proj₂ (proj₂ r)) eqm eqr

unlike-expired-step-decision :
  (w : World) (sid : SessionId) (pid : PostId) (after : World) →
  Step w (unlike sid pid) after expired →
  unlike-decision w sid pid ≡ expired-decision
unlike-expired-step-decision w sid pid after (failed-access ¬valid) =
  unlike-decision-nothing w sid pid
    (no-valid→mirror-nothing w sid (¬valid refl))

unlike-denied-step-decision :
  (w : World) (sid : SessionId) (pid : PostId) (after : World) →
  Step w (unlike sid pid) after denied →
  unlike-decision w sid pid ≡ denied-decision
unlike-denied-step-decision w sid pid after (failed-unlike-post vs ¬cr) =
  let r , eqm = any-valid→mirror-just w sid (_ , _ , vs)
  in unlike-decision-just-unreadable w sid pid
       (proj₁ r) (proj₁ (proj₂ r)) (proj₂ (proj₂ r)) eqm
       (not-can-read→mirror-false w sid pid ¬cr)

-- Aligns with prop_unlike_decision_matches_spec.
unlike-decision-matches-spec :
  (w : World) (sid : SessionId) (pid : PostId) →
  (∀ {acc} {user} (vs : ValidSession w sid acc user) →
    CanReadPost w sid pid →
    Σ (CanHaveResult w sid) (λ r →
      can-have-valid-session-mirror w sid ≡ just r
      ×ₛ proj₁ (proj₂ r) ≡ user
      ×ₛ unlike-decision w sid pid ≡ accepted (user , pid)))
  ×ₛ
  (¬ (Σ Account (λ acc → Σ String (λ user → ValidSession w sid acc user))) →
    unlike-decision w sid pid ≡ expired-decision
    ×ₛ Step w (unlike sid pid) w expired)
  ×ₛ
  (∀ {acc} {user} (vs : ValidSession w sid acc user) →
    ¬ CanReadPost w sid pid →
    unlike-decision w sid pid ≡ denied-decision
    ×ₛ Step w (unlike sid pid) w denied)
  ×ₛ
  (∀ {after} →
    Step w (unlike sid pid) after success →
    Σ (CanHaveResult w sid) (λ r →
      can-have-valid-session-mirror w sid ≡ just r
      ×ₛ unlike-decision w sid pid
          ≡ accepted (proj₁ (proj₂ r) , pid)))
  ×ₛ
  (∀ {after} →
    Step w (unlike sid pid) after expired →
    unlike-decision w sid pid ≡ expired-decision)
  ×ₛ
  (∀ {after} →
    Step w (unlike sid pid) after denied →
    unlike-decision w sid pid ≡ denied-decision)
unlike-decision-matches-spec w sid pid =
  (λ {acc} {user} vs cr →
    let r , eqm = valid→mirror-just w sid acc user vs
        user-eq = mirror-just-user≡ w sid acc user vs r eqm
        eqr = can-read-post-mirror-complete w sid pid cr
        dec-eq = unlike-decision-just-readable w sid pid
          (proj₁ r) (proj₁ (proj₂ r)) (proj₂ (proj₂ r)) eqm eqr
    in r , eqm , user-eq ,
       trans dec-eq (cong (λ u → accepted (u , pid)) user-eq))
  , (λ ¬valid →
      let eqm = no-valid→mirror-nothing w sid ¬valid
      in unlike-decision-nothing w sid pid eqm
         , unlike-expired-step w sid pid ¬valid)
  , (λ {acc} {user} vs ¬cr →
      let r , eqm = valid→mirror-just w sid acc user vs
          dec-eq = unlike-decision-just-unreadable w sid pid
            (proj₁ r) (proj₁ (proj₂ r)) (proj₂ (proj₂ r)) eqm
            (not-can-read→mirror-false w sid pid ¬cr)
      in dec-eq , failed-unlike-post vs ¬cr)
  , (λ {after} step → unlike-success-step-mirror w sid pid after step)
  , (λ {after} step → unlike-expired-step-decision w sid pid after step)
  , (λ {after} step → unlike-denied-step-decision w sid pid after step)

follow-success-step-mirror :
  (w : World) (sid : SessionId) (followee : String) (after : World) →
  Step w (follow sid followee) after success →
  Σ (CanHaveResult w sid) (λ r →
    can-have-valid-session-mirror w sid ≡ just r
    ×ₛ follow-decision w sid followee
        ≡ accepted (proj₁ (proj₂ r) , followee))
follow-success-step-mirror w sid followee after
    (follow-user vs _ _ _ _ _) =
  let r , eqm = any-valid→mirror-just w sid (_ , _ , vs)
  in r , eqm , follow-decision-just w sid followee
       (proj₁ r) (proj₁ (proj₂ r)) (proj₂ (proj₂ r)) eqm

follow-expired-step-decision :
  (w : World) (sid : SessionId) (followee : String) (after : World) →
  Step w (follow sid followee) after expired →
  follow-decision w sid followee ≡ expired-decision
follow-expired-step-decision w sid followee after (failed-access ¬valid) =
  follow-decision-nothing w sid followee
    (no-valid→mirror-nothing w sid (¬valid refl))

follow-denied-step-impossible :
  (w : World) (sid : SessionId) (followee : String) (after : World) →
  Step w (follow sid followee) after denied → ⊥
follow-denied-step-impossible w sid followee after ()

-- Aligns with prop_follow_decision_matches_spec.
follow-decision-matches-spec :
  (w : World) (sid : SessionId) (followee : String) →
  (∀ {acc} {user} (vs : ValidSession w sid acc user) →
    Σ (CanHaveResult w sid) (λ r →
      can-have-valid-session-mirror w sid ≡ just r
      ×ₛ proj₁ (proj₂ r) ≡ user
      ×ₛ follow-decision w sid followee ≡ accepted (user , followee)))
  ×ₛ
  (¬ (Σ Account (λ acc → Σ String (λ user → ValidSession w sid acc user))) →
    follow-decision w sid followee ≡ expired-decision
    ×ₛ Step w (follow sid followee) w expired)
  ×ₛ
  (∀ {after} →
    Step w (follow sid followee) after success →
    Σ (CanHaveResult w sid) (λ r →
      can-have-valid-session-mirror w sid ≡ just r
      ×ₛ follow-decision w sid followee
          ≡ accepted (proj₁ (proj₂ r) , followee)))
  ×ₛ
  (∀ {after} →
    Step w (follow sid followee) after expired →
    follow-decision w sid followee ≡ expired-decision)
  ×ₛ
  ((after : World) →
    Step w (follow sid followee) after denied → ⊥)
follow-decision-matches-spec w sid followee =
  (λ {acc} {user} vs →
    let r , eqm = valid→mirror-just w sid acc user vs
        user-eq = mirror-just-user≡ w sid acc user vs r eqm
        dec-eq = follow-decision-just w sid followee
          (proj₁ r) (proj₁ (proj₂ r)) (proj₂ (proj₂ r)) eqm
    in r , eqm , user-eq ,
       trans dec-eq (cong (λ u → accepted (u , followee)) user-eq))
  , (λ ¬valid →
      let eqm = no-valid→mirror-nothing w sid ¬valid
      in follow-decision-nothing w sid followee eqm
         , follow-expired-step w sid followee ¬valid)
  , (λ {after} step → follow-success-step-mirror w sid followee after step)
  , (λ {after} step → follow-expired-step-decision w sid followee after step)
  , (λ after step → follow-denied-step-impossible w sid followee after step)

unfollow-success-step-mirror :
  (w : World) (sid : SessionId) (followee : String) (after : World) →
  Step w (unfollow sid followee) after success →
  Σ (CanHaveResult w sid) (λ r →
    can-have-valid-session-mirror w sid ≡ just r
    ×ₛ unfollow-decision w sid followee
        ≡ accepted (proj₁ (proj₂ r) , followee))
unfollow-success-step-mirror w sid followee after
    (unfollow-user vs _ _ _ _ _) =
  let r , eqm = any-valid→mirror-just w sid (_ , _ , vs)
  in r , eqm , unfollow-decision-just w sid followee
       (proj₁ r) (proj₁ (proj₂ r)) (proj₂ (proj₂ r)) eqm

unfollow-expired-step-decision :
  (w : World) (sid : SessionId) (followee : String) (after : World) →
  Step w (unfollow sid followee) after expired →
  unfollow-decision w sid followee ≡ expired-decision
unfollow-expired-step-decision w sid followee after (failed-access ¬valid) =
  unfollow-decision-nothing w sid followee
    (no-valid→mirror-nothing w sid (¬valid refl))

unfollow-denied-step-impossible :
  (w : World) (sid : SessionId) (followee : String) (after : World) →
  Step w (unfollow sid followee) after denied → ⊥
unfollow-denied-step-impossible w sid followee after ()

-- Aligns with prop_unfollow_decision_matches_spec.
unfollow-decision-matches-spec :
  (w : World) (sid : SessionId) (followee : String) →
  (∀ {acc} {user} (vs : ValidSession w sid acc user) →
    Σ (CanHaveResult w sid) (λ r →
      can-have-valid-session-mirror w sid ≡ just r
      ×ₛ proj₁ (proj₂ r) ≡ user
      ×ₛ unfollow-decision w sid followee ≡ accepted (user , followee)))
  ×ₛ
  (¬ (Σ Account (λ acc → Σ String (λ user → ValidSession w sid acc user))) →
    unfollow-decision w sid followee ≡ expired-decision
    ×ₛ Step w (unfollow sid followee) w expired)
  ×ₛ
  (∀ {after} →
    Step w (unfollow sid followee) after success →
    Σ (CanHaveResult w sid) (λ r →
      can-have-valid-session-mirror w sid ≡ just r
      ×ₛ unfollow-decision w sid followee
          ≡ accepted (proj₁ (proj₂ r) , followee)))
  ×ₛ
  (∀ {after} →
    Step w (unfollow sid followee) after expired →
    unfollow-decision w sid followee ≡ expired-decision)
  ×ₛ
  ((after : World) →
    Step w (unfollow sid followee) after denied → ⊥)
unfollow-decision-matches-spec w sid followee =
  (λ {acc} {user} vs →
    let r , eqm = valid→mirror-just w sid acc user vs
        user-eq = mirror-just-user≡ w sid acc user vs r eqm
        dec-eq = unfollow-decision-just w sid followee
          (proj₁ r) (proj₁ (proj₂ r)) (proj₂ (proj₂ r)) eqm
    in r , eqm , user-eq ,
       trans dec-eq (cong (λ u → accepted (u , followee)) user-eq))
  , (λ ¬valid →
      let eqm = no-valid→mirror-nothing w sid ¬valid
      in unfollow-decision-nothing w sid followee eqm
         , unfollow-expired-step w sid followee ¬valid)
  , (λ {after} step → unfollow-success-step-mirror w sid followee after step)
  , (λ {after} step → unfollow-expired-step-decision w sid followee after step)
  , (λ after step → unfollow-denied-step-impossible w sid followee after step)

-- Aligns with prop_interaction_expired_dominates_denied.
interaction-expired-dominates-denied :
  (w : World) (sid : SessionId) (pid : PostId) (followee : String) →
  ¬ (Σ Account (λ acc → Σ String (λ user → ValidSession w sid acc user))) →
  like-decision w sid pid ≡ expired-decision
  ×ₛ unlike-decision w sid pid ≡ expired-decision
  ×ₛ follow-decision w sid followee ≡ expired-decision
  ×ₛ unfollow-decision w sid followee ≡ expired-decision
  ×ₛ Step w (like sid pid) w expired
  ×ₛ Step w (unlike sid pid) w expired
  ×ₛ Step w (follow sid followee) w expired
  ×ₛ Step w (unfollow sid followee) w expired
interaction-expired-dominates-denied w sid pid followee ¬valid =
  let eqm = no-valid→mirror-nothing w sid ¬valid
  in like-decision-nothing w sid pid eqm
     , unlike-decision-nothing w sid pid eqm
     , follow-decision-nothing w sid followee eqm
     , unfollow-decision-nothing w sid followee eqm
     , like-expired-step w sid pid ¬valid
     , unlike-expired-step w sid pid ¬valid
     , follow-expired-step w sid followee ¬valid
     , unfollow-expired-step w sid followee ¬valid

data DenialReason : Set where
  parent-unreadable : DenialReason
  post-missing      : DenialReason
  not-author        : DenialReason
  target-unreadable : DenialReason

data DecisionFailure : Set where
  malformed-failure : DecisionFailure
  expired-failure   : DecisionFailure
  denied-failure    : DenialReason → DecisionFailure

data WireFailure : Set where
  malformed-wire       : WireFailure
  session-expired-wire : WireFailure
  access-denied-wire   : WireFailure

wire-failure : DecisionFailure → WireFailure
wire-failure malformed-failure = malformed-wire
wire-failure expired-failure = session-expired-wire
wire-failure (denied-failure _) = access-denied-wire

failure-result : DecisionFailure → Maybe Result
failure-result malformed-failure = nothing
failure-result expired-failure = just expired
failure-result (denied-failure _) = just denied

-- Aligns with denial_reasons_are_indistinguishable_on_the_wire.
denial-reasons-wire-collapse :
  (r : DenialReason) →
  wire-failure (denied-failure r) ≡ access-denied-wire
  ×ₛ failure-result (denied-failure r) ≡ just denied
denial-reasons-wire-collapse parent-unreadable = refl , refl
denial-reasons-wire-collapse post-missing = refl , refl
denial-reasons-wire-collapse not-author = refl , refl
denial-reasons-wire-collapse target-unreadable = refl , refl

--------------------------------------------------------------------------------
--                 TWEET READ AND TIMELINE VALIDATION                        --
--------------------------------------------------------------------------------

data TimelineSelection : Set where
  selection-public : TimelineSelection
  selection-authenticated-global : TimelineSelection
  selection-personal : TimelineSelection

-- Structural wire model mirroring read_validation::decode_read_request,
-- read_validation::TimelineSelection::from_read_shape, and the structural
-- branch of read_validation::validate_timeline. Concrete ASCII decimal
-- parsing and route/method string comparison are abstracted to WireValue and
-- ReadEndpoint; the Rust structural tests cover those parser inputs, while
-- the proofs below cover the canonical shape decisions the decoder makes from
-- their results.

data ReadEndpoint : Set where
  endpoint-get-tweet : ReadEndpoint
  endpoint-global-timeline : ReadEndpoint
  endpoint-private-timeline : ReadEndpoint

data WireValue : Set where
  wire-parsed : Nat → WireValue
  wire-invalid : WireValue

data MalformedKind : Set where
  unsupported-kind : MalformedKind
  wrong-lines-kind : Nat → Nat → MalformedKind
  invalid-token-kind : MalformedKind
  invalid-tweet-kind : MalformedKind
  invalid-limit-kind : MalformedKind
  invalid-selection-kind : MalformedKind
  contradictory-session-kind : MalformedKind

data ReadRequestModel : Set where
  tweet-model : Maybe Nat → Nat → ReadRequestModel
  timeline-model : TimelineSelection → Maybe Nat → Nat → ReadRequestModel

data ReadOutcome : Set where
  read-ok : ReadRequestModel → ReadOutcome
  read-bad : MalformedKind → ReadOutcome

data FieldResult : Set where
  field-ok : Nat → FieldResult
  field-bad : MalformedKind → FieldResult

decode-field : WireValue → MalformedKind → FieldResult
decode-field (wire-parsed n) _ = field-ok n
decode-field wire-invalid kind = field-bad kind

decode-get-tweet : List WireValue → ReadOutcome
decode-get-tweet [] = read-bad (wrong-lines-kind 1 0)
decode-get-tweet (pid ∷ []) with decode-field pid invalid-tweet-kind
... | field-ok n = read-ok (tweet-model nothing n)
... | field-bad k = read-bad k
decode-get-tweet (tok ∷ pid ∷ []) with decode-field tok invalid-token-kind
... | field-bad k = read-bad k
... | field-ok t with decode-field pid invalid-tweet-kind
...   | field-ok n = read-ok (tweet-model (just t) n)
...   | field-bad k = read-bad k
decode-get-tweet (a ∷ b ∷ c ∷ rest) =
  read-bad (wrong-lines-kind 2 (suc (suc (suc (length rest)))))

decode-global-timeline : List WireValue → ReadOutcome
decode-global-timeline [] = read-bad (wrong-lines-kind 1 0)
decode-global-timeline (limit ∷ []) with decode-field limit invalid-limit-kind
... | field-ok n = read-ok (timeline-model selection-public nothing n)
... | field-bad k = read-bad k
decode-global-timeline (tok ∷ limit ∷ [])
  with decode-field tok invalid-token-kind
... | field-bad k = read-bad k
... | field-ok t with decode-field limit invalid-limit-kind
...   | field-ok n =
        read-ok (timeline-model selection-authenticated-global (just t) n)
...   | field-bad k = read-bad k
decode-global-timeline (a ∷ b ∷ c ∷ rest) =
  read-bad (wrong-lines-kind 2 (suc (suc (suc (length rest)))))

decode-private-timeline : List WireValue → ReadOutcome
decode-private-timeline (tok ∷ limit ∷ [])
  with decode-field tok invalid-token-kind
... | field-bad k = read-bad k
... | field-ok t with decode-field limit invalid-limit-kind
...   | field-ok n = read-ok (timeline-model selection-personal (just t) n)
...   | field-bad k = read-bad k
decode-private-timeline lines = read-bad (wrong-lines-kind 2 (length lines))

decode-read : Maybe ReadEndpoint → Bool → List WireValue → ReadOutcome
decode-read _ false lines = read-bad unsupported-kind
decode-read nothing true lines = read-bad unsupported-kind
decode-read (just endpoint-get-tweet) true lines = decode-get-tweet lines
decode-read (just endpoint-global-timeline) true lines =
  decode-global-timeline lines
decode-read (just endpoint-private-timeline) true lines =
  decode-private-timeline lines

selection-from-read-shape :
  Maybe ReadEndpoint → Nat → Maybe TimelineSelection
selection-from-read-shape (just endpoint-global-timeline) 1 =
  just selection-public
selection-from-read-shape (just endpoint-global-timeline) 2 =
  just selection-authenticated-global
selection-from-read-shape (just endpoint-private-timeline) 2 =
  just selection-personal
selection-from-read-shape _ _ = nothing

data TimelineRequestModel : Set where
  timeline-request : TimelineSelection → Maybe Nat → Nat → TimelineRequestModel

data TimelineValidationOutcome : Set where
  timeline-shape-ok : TimelineSelection → Maybe Nat → Nat → TimelineValidationOutcome
  timeline-shape-bad : MalformedKind → TimelineValidationOutcome

validate-timeline-shape : TimelineRequestModel → TimelineValidationOutcome
validate-timeline-shape (timeline-request selection-public nothing limit) =
  timeline-shape-ok selection-public nothing limit
validate-timeline-shape (timeline-request selection-public (just _) limit) =
  timeline-shape-bad contradictory-session-kind
validate-timeline-shape
    (timeline-request selection-authenticated-global (just sid) limit) =
  timeline-shape-ok selection-authenticated-global (just sid) limit
validate-timeline-shape
    (timeline-request selection-authenticated-global nothing limit) =
  timeline-shape-bad contradictory-session-kind
validate-timeline-shape (timeline-request selection-personal (just sid) limit) =
  timeline-shape-ok selection-personal (just sid) limit
validate-timeline-shape (timeline-request selection-personal nothing limit) =
  timeline-shape-bad contradictory-session-kind

-- Aligns with canonical_constructors_encode_valid_token_presence.
canonical-constructors-encode-valid-token-presence :
  validate-timeline-shape (timeline-request selection-public nothing 0)
    ≡ timeline-shape-ok selection-public nothing 0
  ×ₛ validate-timeline-shape
       (timeline-request selection-authenticated-global (just 9) 12)
    ≡ timeline-shape-ok selection-authenticated-global (just 9) 12
  ×ₛ validate-timeline-shape
       (timeline-request selection-personal (just 9) 34)
    ≡ timeline-shape-ok selection-personal (just 9) 34
canonical-constructors-encode-valid-token-presence = refl , refl , refl

-- Aligns with valid_request_shapes_decode_to_canonical_models.
valid-request-shapes-decode-to-canonical-models :
  decode-read (just endpoint-get-tweet) true (wire-parsed 7 ∷ [])
    ≡ read-ok (tweet-model nothing 7)
  ×ₛ decode-read (just endpoint-get-tweet) true
       (wire-parsed 9 ∷ wire-parsed 7 ∷ [])
    ≡ read-ok (tweet-model (just 9) 7)
  ×ₛ decode-read (just endpoint-global-timeline) true (wire-parsed 0 ∷ [])
    ≡ read-ok (timeline-model selection-public nothing 0)
  ×ₛ decode-read (just endpoint-global-timeline) true
       (wire-parsed 9 ∷ wire-parsed 0 ∷ [])
    ≡ read-ok (timeline-model selection-authenticated-global (just 9) 0)
  ×ₛ decode-read (just endpoint-private-timeline) true
       (wire-parsed 9 ∷ wire-parsed 0 ∷ [])
    ≡ read-ok (timeline-model selection-personal (just 9) 0)
valid-request-shapes-decode-to-canonical-models =
  refl , refl , refl , refl , refl

-- Aligns with leading_zeros_and_type_maxima_are_valid. Leading-zero strings
-- and type maxima parse to wire-parsed values; this decoder imposes no
-- additional length or bound checks.
leading-zeros-and-type-maxima-are-valid :
  (n : Nat) →
  decode-read (just endpoint-get-tweet) true (wire-parsed n ∷ [])
    ≡ read-ok (tweet-model nothing n)
  ×ₛ decode-read (just endpoint-get-tweet) true
       (wire-parsed n ∷ wire-parsed n ∷ [])
    ≡ read-ok (tweet-model (just n) n)
  ×ₛ decode-read (just endpoint-global-timeline) true (wire-parsed n ∷ [])
    ≡ read-ok (timeline-model selection-public nothing n)
  ×ₛ decode-read (just endpoint-private-timeline) true
       (wire-parsed n ∷ wire-parsed n ∷ [])
    ≡ read-ok (timeline-model selection-personal (just n) n)
leading-zeros-and-type-maxima-are-valid n = refl , refl , refl , refl

-- Aligns with unsupported_method_or_route_is_malformed_never_expired_or_denied.
unsupported-method-or-route-is-malformed :
  (ep : Maybe ReadEndpoint) (lines : List WireValue) →
  decode-read ep false lines ≡ read-bad unsupported-kind
  ×ₛ decode-read nothing true lines ≡ read-bad unsupported-kind
unsupported-method-or-route-is-malformed ep lines = refl , refl

-- Aligns with invalid_selection_shapes_are_malformed.
invalid-selection-shapes-are-malformed :
  selection-from-read-shape (just endpoint-get-tweet) 1 ≡ nothing
  ×ₛ selection-from-read-shape (just endpoint-get-tweet) 2 ≡ nothing
  ×ₛ selection-from-read-shape nothing 1 ≡ nothing
  ×ₛ selection-from-read-shape (just endpoint-global-timeline) 0 ≡ nothing
  ×ₛ selection-from-read-shape (just endpoint-global-timeline) 3 ≡ nothing
  ×ₛ selection-from-read-shape (just endpoint-private-timeline) 0 ≡ nothing
  ×ₛ selection-from-read-shape (just endpoint-private-timeline) 1 ≡ nothing
  ×ₛ selection-from-read-shape (just endpoint-private-timeline) 3 ≡ nothing
  ×ₛ selection-from-read-shape (just endpoint-global-timeline) 1
       ≡ just selection-public
  ×ₛ selection-from-read-shape (just endpoint-global-timeline) 2
       ≡ just selection-authenticated-global
  ×ₛ selection-from-read-shape (just endpoint-private-timeline) 2
       ≡ just selection-personal
invalid-selection-shapes-are-malformed =
  refl , refl , refl , refl , refl , refl , refl , refl , refl , refl , refl

-- Aligns with wrong_line_counts_are_malformed.
wrong-line-counts-are-malformed :
  decode-get-tweet [] ≡ read-bad (wrong-lines-kind 1 0)
  ×ₛ decode-get-tweet (wire-parsed 1 ∷ wire-parsed 2 ∷ wire-parsed 3 ∷ [])
       ≡ read-bad (wrong-lines-kind 2 3)
  ×ₛ decode-get-tweet
       (wire-parsed 1 ∷ wire-parsed 2 ∷ wire-parsed 3 ∷ wire-parsed 4 ∷ [])
       ≡ read-bad (wrong-lines-kind 2 4)
  ×ₛ decode-global-timeline [] ≡ read-bad (wrong-lines-kind 1 0)
  ×ₛ decode-global-timeline (wire-parsed 1 ∷ wire-parsed 2 ∷ wire-parsed 3 ∷ [])
       ≡ read-bad (wrong-lines-kind 2 3)
  ×ₛ decode-global-timeline
       (wire-parsed 1 ∷ wire-parsed 2 ∷ wire-parsed 3 ∷ wire-parsed 4 ∷ [])
       ≡ read-bad (wrong-lines-kind 2 4)
  ×ₛ decode-private-timeline [] ≡ read-bad (wrong-lines-kind 2 0)
  ×ₛ decode-private-timeline (wire-parsed 1 ∷ [])
       ≡ read-bad (wrong-lines-kind 2 1)
  ×ₛ decode-private-timeline (wire-parsed 1 ∷ wire-parsed 2 ∷ wire-parsed 3 ∷ [])
       ≡ read-bad (wrong-lines-kind 2 3)
  ×ₛ decode-private-timeline
       (wire-parsed 1 ∷ wire-parsed 2 ∷ wire-parsed 3 ∷ wire-parsed 4 ∷ [])
       ≡ read-bad (wrong-lines-kind 2 4)
wrong-line-counts-are-malformed =
  refl , refl , refl , refl , refl , refl , refl , refl , refl , refl

-- Aligns with invalid_numeric_fields_are_malformed.
invalid-numeric-fields-are-malformed :
  (bad : WireValue) → bad ≡ wire-invalid →
  decode-read (just endpoint-get-tweet) true (bad ∷ [])
    ≡ read-bad invalid-tweet-kind
  ×ₛ decode-read (just endpoint-get-tweet) true (bad ∷ wire-parsed 7 ∷ [])
    ≡ read-bad invalid-token-kind
  ×ₛ decode-read (just endpoint-get-tweet) true (wire-parsed 7 ∷ bad ∷ [])
    ≡ read-bad invalid-tweet-kind
  ×ₛ decode-read (just endpoint-global-timeline) true (bad ∷ [])
    ≡ read-bad invalid-limit-kind
  ×ₛ decode-read (just endpoint-global-timeline) true
       (bad ∷ wire-parsed 0 ∷ [])
    ≡ read-bad invalid-token-kind
  ×ₛ decode-read (just endpoint-global-timeline) true
       (wire-parsed 7 ∷ bad ∷ [])
    ≡ read-bad invalid-limit-kind
  ×ₛ decode-read (just endpoint-private-timeline) true
       (bad ∷ wire-parsed 0 ∷ [])
    ≡ read-bad invalid-token-kind
  ×ₛ decode-read (just endpoint-private-timeline) true
       (wire-parsed 7 ∷ bad ∷ [])
    ≡ read-bad invalid-limit-kind
invalid-numeric-fields-are-malformed wire-invalid refl =
  refl , refl , refl , refl , refl , refl , refl , refl
invalid-numeric-fields-are-malformed (wire-parsed _) ()

-- Aligns with empty_token_line_is_malformed_not_anonymous. The empty token
-- line parses as wire-invalid; an omitted token line is a one-line body.
empty-token-line-is-malformed-not-anonymous :
  decode-read (just endpoint-get-tweet) true
    (wire-invalid ∷ wire-parsed 7 ∷ [])
    ≡ read-bad invalid-token-kind
  ×ₛ decode-read (just endpoint-global-timeline) true
       (wire-invalid ∷ wire-parsed 0 ∷ [])
    ≡ read-bad invalid-token-kind
  ×ₛ decode-read (just endpoint-private-timeline) true
       (wire-invalid ∷ wire-parsed 0 ∷ [])
    ≡ read-bad invalid-token-kind
  ×ₛ decode-read (just endpoint-get-tweet) true (wire-parsed 7 ∷ [])
    ≡ read-ok (tweet-model nothing 7)
empty-token-line-is-malformed-not-anonymous = refl , refl , refl , refl

-- Aligns with contradictory_timeline_selection_and_token_are_malformed.
contradictory-timeline-selection-and-token-are-malformed :
  validate-timeline-shape (timeline-request selection-public (just 1) 0)
    ≡ timeline-shape-bad contradictory-session-kind
  ×ₛ validate-timeline-shape
       (timeline-request selection-authenticated-global nothing 10)
    ≡ timeline-shape-bad contradictory-session-kind
  ×ₛ validate-timeline-shape
       (timeline-request selection-personal nothing 10)
    ≡ timeline-shape-bad contradictory-session-kind
contradictory-timeline-selection-and-token-are-malformed = refl , refl , refl

data ReadDecision (A : Set) : Set where
  read-accepted : A → ReadDecision A
  read-expired  : ReadDecision A
  read-denied   : DenialReason → ReadDecision A

read-tweet-anonymous-decision-from :
  PostId → Bool → ReadDecision (PostId ×ₛ Maybe String)
read-tweet-anonymous-decision-from pid true = read-accepted (pid , nothing)
read-tweet-anonymous-decision-from pid false = read-expired

read-tweet-anonymous-decision :
  (w : World) (pid : PostId) → ReadDecision (PostId ×ₛ Maybe String)
read-tweet-anonymous-decision w pid =
  read-tweet-anonymous-decision-from pid (is-post-public-mirror w pid)

-- Aligns with anonymous_public_read_succeeds_without_session_lookup and
-- anonymous_reads_ignore_session_state.
read-tweet-anonymous-decision-true :
  (w : World) (pid : PostId) →
  is-post-public-mirror w pid ≡ true →
  read-tweet-anonymous-decision w pid ≡ read-accepted (pid , nothing)
read-tweet-anonymous-decision-true w pid eq =
  cong (read-tweet-anonymous-decision-from pid) eq

read-tweet-anonymous-decision-false :
  (w : World) (pid : PostId) →
  is-post-public-mirror w pid ≡ false →
  read-tweet-anonymous-decision w pid ≡ read-expired
read-tweet-anonymous-decision-false w pid eq =
  cong (read-tweet-anonymous-decision-from pid) eq

read-not-public→mirror-false :
  (w : World) (pid : PostId) →
  ¬ (Σ Post (λ p →
      World.post-at w pid ≡ just p
      ×ₛ Post.visibility p ≡ everyone
      ×ₛ Post.status p ≡ live)) →
  is-post-public-mirror w pid ≡ false
read-not-public→mirror-false w pid ¬pub
  with is-post-public-mirror w pid in b
... | true = ⊥-elim (¬pub (is-post-public-mirror-true→public w pid b))
... | false = refl

read-nothing-not-just : ∀ {A : Set} {x : A} → nothing ≡ just x → ⊥
read-nothing-not-just ()

read-post-anonymous-expired :
  (w : World) (pid : PostId) →
  Step w (read-post nothing pid) w expired
read-post-anonymous-expired w pid =
  failed-access λ { {sid} eq → ⊥-elim (read-nothing-not-just eq) }

-- Aligns with anonymous_private_deleted_and_missing_reads_expire.
anonymous-non-public-reads-expire :
  (w : World) (pid : PostId) →
  ¬ (Σ Post (λ p →
      World.post-at w pid ≡ just p
      ×ₛ Post.visibility p ≡ everyone
      ×ₛ Post.status p ≡ live)) →
  read-tweet-anonymous-decision w pid ≡ read-expired
  ×ₛ Step w (read-post nothing pid) w expired
anonymous-non-public-reads-expire w pid ¬pub =
  let not-public = read-not-public→mirror-false w pid ¬pub
  in read-tweet-anonymous-decision-false w pid not-public
     , read-post-anonymous-expired w pid

read-tweet-authenticated-decision-from :
  (w : World) (sid : SessionId) (pid : PostId) →
  Maybe (CanHaveResult w sid) → Bool →
  ReadDecision (PostId ×ₛ Maybe String)
read-tweet-authenticated-decision-from w sid pid nothing readable =
  read-expired
read-tweet-authenticated-decision-from w sid pid (just r) true =
  read-accepted (pid , just (proj₁ (proj₂ r)))
read-tweet-authenticated-decision-from w sid pid (just r) false =
  read-denied target-unreadable

read-tweet-authenticated-decision :
  (w : World) (sid : SessionId) (pid : PostId) →
  ReadDecision (PostId ×ₛ Maybe String)
read-tweet-authenticated-decision w sid pid =
  read-tweet-authenticated-decision-from w sid pid
    (can-have-valid-session-mirror w sid)
    (can-read-post-mirror w sid pid)

read-tweet-authenticated-decision-nothing :
  (w : World) (sid : SessionId) (pid : PostId) →
  can-have-valid-session-mirror w sid ≡ nothing →
  read-tweet-authenticated-decision w sid pid ≡ read-expired
read-tweet-authenticated-decision-nothing w sid pid eqm =
  subst
    (λ m → read-tweet-authenticated-decision-from w sid pid m
             (can-read-post-mirror w sid pid) ≡ read-expired)
    (sym eqm)
    refl

read-tweet-authenticated-decision-just-readable :
  (w : World) (sid : SessionId) (pid : PostId)
  (r : CanHaveResult w sid) →
  can-have-valid-session-mirror w sid ≡ just r →
  can-read-post-mirror w sid pid ≡ true →
  read-tweet-authenticated-decision w sid pid
    ≡ read-accepted (pid , just (proj₁ (proj₂ r)))
read-tweet-authenticated-decision-just-readable w sid pid r eqm eqr =
  trans
    (cong
      (λ m → read-tweet-authenticated-decision-from w sid pid m
        (can-read-post-mirror w sid pid))
      eqm)
    (cong
      (λ b → read-tweet-authenticated-decision-from w sid pid (just r) b)
      eqr)

read-tweet-authenticated-decision-just-unreadable :
  (w : World) (sid : SessionId) (pid : PostId)
  (r : CanHaveResult w sid) →
  can-have-valid-session-mirror w sid ≡ just r →
  can-read-post-mirror w sid pid ≡ false →
  read-tweet-authenticated-decision w sid pid ≡ read-denied target-unreadable
read-tweet-authenticated-decision-just-unreadable w sid pid r eqm eqr =
  trans
    (cong
      (λ m → read-tweet-authenticated-decision-from w sid pid m
        (can-read-post-mirror w sid pid))
      eqm)
    (cong
      (λ b → read-tweet-authenticated-decision-from w sid pid (just r) b)
      eqr)

can-read-post-at-missing :
  (w : World) (user : String) (pid : PostId) →
  World.post-at w pid ≡ nothing →
  can-read-post-at w user pid ≡ false
can-read-post-at-missing w user pid pst
  with World.post-at w pid | pst
... | nothing | refl = refl
... | just p  | ()

read-can-read-post-post-deleted :
  (w : World) (user : String) (p : Post) →
  Post.status p ≡ deleted →
  can-read-post-post w user p ≡ false
read-can-read-post-post-deleted w user
    (post _ _ everyone deleted _ _ _) refl = refl
read-can-read-post-post-deleted w user
    (post _ _ followers-only deleted _ _ _) refl = refl

read-can-read-post-post-private-unfollowed :
  (w : World) (user : String) (p : Post) →
  Post.visibility p ≡ followers-only →
  Post.status p ≡ live →
  World.follows w user (Post.author p) ≡ false →
  can-read-post-post w user p ≡ false
read-can-read-post-post-private-unfollowed w user
    (post author text followers-only live likes replies parent) refl refl fq =
  fq

read-mirror-false-missing :
  (w : World) (sid : SessionId) (pid : PostId)
  (r : CanHaveResult w sid) →
  can-have-valid-session-mirror w sid ≡ just r →
  World.post-at w pid ≡ nothing →
  can-read-post-mirror w sid pid ≡ false
read-mirror-false-missing w sid pid r eqm pst =
  trans
    (can-read-post-mirror-just w sid pid r eqm)
    (can-read-post-at-missing w (proj₁ (proj₂ r)) pid pst)

read-mirror-false-deleted :
  (w : World) (sid : SessionId) (pid : PostId)
  (r : CanHaveResult w sid) →
  can-have-valid-session-mirror w sid ≡ just r →
  (p : Post) → World.post-at w pid ≡ just p →
  Post.status p ≡ deleted →
  can-read-post-mirror w sid pid ≡ false
read-mirror-false-deleted w sid pid r eqm p pst st =
  trans
    (can-read-post-mirror-just w sid pid r eqm)
    (trans
      (can-read-post-at-just w (proj₁ (proj₂ r)) pid p pst)
      (read-can-read-post-post-deleted w (proj₁ (proj₂ r)) p st))

read-mirror-false-private-unfollowed :
  (w : World) (sid : SessionId) (pid : PostId)
  (r : CanHaveResult w sid) →
  can-have-valid-session-mirror w sid ≡ just r →
  (user : String) →
  proj₁ (proj₂ r) ≡ user →
  (p : Post) → World.post-at w pid ≡ just p →
  Post.visibility p ≡ followers-only →
  Post.status p ≡ live →
  World.follows w user (Post.author p) ≡ false →
  can-read-post-mirror w sid pid ≡ false
read-mirror-false-private-unfollowed w sid pid r eqm user user-eq p pst vis sts fq =
  let reader = proj₁ (proj₂ r)
      reader-follows =
        subst (λ u → World.follows w u (Post.author p) ≡ false)
          (sym user-eq) fq
  in trans
       (can-read-post-mirror-just w sid pid r eqm)
       (trans
         (can-read-post-at-just w reader pid p pst)
         (read-can-read-post-post-private-unfollowed w reader p vis sts
           reader-follows))

-- Aligns with prop_read_tweet_anonymous_matches_spec.
read-tweet-anonymous-matches-spec :
  (w : World) (pid : PostId) →
  ((p : Post) → World.post-at w pid ≡ just p →
    Post.visibility p ≡ everyone → Post.status p ≡ live →
    read-tweet-anonymous-decision w pid ≡ read-accepted (pid , nothing)
    ×ₛ Step w (read-post nothing pid) w (return-post p))
  ×ₛ
  (¬ (Σ Post (λ p →
      World.post-at w pid ≡ just p
      ×ₛ Post.visibility p ≡ everyone
      ×ₛ Post.status p ≡ live)) →
    read-tweet-anonymous-decision w pid ≡ read-expired
    ×ₛ Step w (read-post nothing pid) w expired)
read-tweet-anonymous-matches-spec w pid =
  (λ p pst vis sts →
    let pub = is-post-public-mirror-complete w pid (p , pst , vis , sts)
    in read-tweet-anonymous-decision-true w pid pub
       , read-post-anonymously pst vis sts)
  , (λ ¬pub →
      let not-public = read-not-public→mirror-false w pid ¬pub
      in read-tweet-anonymous-decision-false w pid not-public
         , read-post-anonymous-expired w pid)

-- Aligns with prop_read_tweet_authenticated_matches_spec.
read-tweet-authenticated-matches-spec :
  (w : World) (sid : SessionId) (pid : PostId) →
  (∀ {acc} {user} (vs : ValidSession w sid acc user)
    (p : Post) → World.post-at w pid ≡ just p →
    CanReadPost w sid pid →
    read-tweet-authenticated-decision w sid pid ≡ read-accepted (pid , just user)
    ×ₛ Step w (read-post (just sid) pid) w
         (returned-post (Post.author p) (Post.text p)
           (length (Post.likes p)) (Post.replies p)))
  ×ₛ
  (∀ {acc} {user} (vs : ValidSession w sid acc user) →
    World.post-at w pid ≡ nothing →
    read-tweet-authenticated-decision w sid pid ≡ read-denied target-unreadable
    ×ₛ Step w (read-post (just sid) pid) w denied)
  ×ₛ
  (∀ {acc} {user} (vs : ValidSession w sid acc user)
    (p : Post) → World.post-at w pid ≡ just p →
    Post.status p ≡ deleted →
    read-tweet-authenticated-decision w sid pid ≡ read-denied target-unreadable
    ×ₛ Step w (read-post (just sid) pid) w denied)
  ×ₛ
  (∀ {acc} {user} (vs : ValidSession w sid acc user)
    (p : Post) → World.post-at w pid ≡ just p →
    Post.visibility p ≡ followers-only →
    Post.status p ≡ live →
    World.follows w user (Post.author p) ≡ false →
    read-tweet-authenticated-decision w sid pid ≡ read-denied target-unreadable
    ×ₛ Step w (read-post (just sid) pid) w denied)
  ×ₛ
  (¬ (Σ Account (λ acc → Σ String (λ user → ValidSession w sid acc user))) →
    read-tweet-authenticated-decision w sid pid ≡ read-expired
    ×ₛ Step w (read-post (just sid) pid) w expired)
read-tweet-authenticated-matches-spec w sid pid =
  (λ {acc} {user} vs p pst cr →
    let r , eqm = valid→mirror-just w sid acc user vs
        user-eq = mirror-just-user≡ w sid acc user vs r eqm
        eqr = can-read-post-mirror-complete w sid pid cr
        dec-eq = read-tweet-authenticated-decision-just-readable w sid pid r eqm eqr
    in trans dec-eq (cong (λ u → read-accepted (pid , just u)) user-eq)
       , read-post-logged-in cr pst refl refl refl refl)
  , (λ {acc} {user} vs pst →
      let r , eqm = valid→mirror-just w sid acc user vs
          unreadable = read-mirror-false-missing w sid pid r eqm pst
          dec-eq =
            read-tweet-authenticated-decision-just-unreadable w sid pid r eqm
              unreadable
      in dec-eq , cant-read-post-public vs pst)
  , (λ {acc} {user} vs p pst st →
      let r , eqm = valid→mirror-just w sid acc user vs
          unreadable = read-mirror-false-deleted w sid pid r eqm p pst st
          dec-eq =
            read-tweet-authenticated-decision-just-unreadable w sid pid r eqm
              unreadable
      in dec-eq , cant-read-post-private-deleted vs pst st)
  , (λ {acc} {user} vs p pst vis sts fq →
      let r , eqm = valid→mirror-just w sid acc user vs
          user-eq = mirror-just-user≡ w sid acc user vs r eqm
          unreadable =
            read-mirror-false-private-unfollowed w sid pid r eqm user user-eq
              p pst vis sts fq
          dec-eq =
            read-tweet-authenticated-decision-just-unreadable w sid pid r eqm
              unreadable
      in dec-eq , cant-read-post-private vs pst vis refl fq)
  , (λ ¬valid →
      let eqm = no-valid→mirror-nothing w sid ¬valid
      in read-tweet-authenticated-decision-nothing w sid pid eqm
         , no-valid→failed-access w sid (read-post (just sid) pid) refl ¬valid)

-- Aligns with prop_read_tweet_expired_dominates_denied and
-- authenticated_invalid_sessions_expire_for_readable_and_unreadable_tweets.
read-tweet-expired-dominates-denied :
  (w : World) (sid : SessionId) (pid : PostId) →
  ¬ (Σ Account (λ acc → Σ String (λ user → ValidSession w sid acc user))) →
  read-tweet-authenticated-decision w sid pid ≡ read-expired
  ×ₛ Step w (read-post (just sid) pid) w expired
read-tweet-expired-dominates-denied w sid pid ¬valid =
  let eqm = no-valid→mirror-nothing w sid ¬valid
  in read-tweet-authenticated-decision-nothing w sid pid eqm
     , no-valid→failed-access w sid (read-post (just sid) pid) refl ¬valid

-- Aligns with authenticated_readable_public_and_followed_private_succeed.
authenticated-readable-reads-succeed :
  (w : World) (sid : SessionId) (pid : PostId)
  {acc : Account} {user : String} →
  ValidSession w sid acc user →
  CanReadPost w sid pid →
  read-tweet-authenticated-decision w sid pid
    ≡ read-accepted (pid , just user)
authenticated-readable-reads-succeed w sid pid {acc} {user} vs cr =
  let r , eqm = valid→mirror-just w sid acc user vs
      user-eq = mirror-just-user≡ w sid acc user vs r eqm
      eqr = can-read-post-mirror-complete w sid pid cr
      dec-eq =
        read-tweet-authenticated-decision-just-readable w sid pid r eqm eqr
  in trans dec-eq (cong (λ u → read-accepted (pid , just u)) user-eq)

-- Aligns with authenticated_unreadable_reads_deny.
authenticated-unreadable-reads-deny :
  (w : World) (sid : SessionId) (pid : PostId)
  {acc : Account} {user : String} →
  ValidSession w sid acc user →
  ¬ CanReadPost w sid pid →
  read-tweet-authenticated-decision w sid pid
    ≡ read-denied target-unreadable
authenticated-unreadable-reads-deny w sid pid {acc} {user} vs ¬cr =
  let r , eqm = valid→mirror-just w sid acc user vs
      eqr = not-can-read→mirror-false w sid pid ¬cr
  in read-tweet-authenticated-decision-just-unreadable w sid pid r eqm eqr

-- Aligns with public_timeline_validation_ignores_sessions_and_never_reads_posts_or_follows.
public-timeline-validation :
  World → Nat → Decision (TimelineSelection ×ₛ Maybe SessionId ×ₛ Nat)
public-timeline-validation w limit =
  accepted (selection-public , nothing , limit)

authenticated-global-validation-from :
  (w : World) (sid : SessionId) (limit : Nat) →
  Maybe (CanHaveResult w sid) →
  Decision (TimelineSelection ×ₛ Maybe SessionId ×ₛ Nat)
authenticated-global-validation-from w sid limit nothing = expired-decision
authenticated-global-validation-from w sid limit (just _) =
  accepted (selection-authenticated-global , just sid , limit)

authenticated-global-validation :
  World → SessionId → Nat → Decision (TimelineSelection ×ₛ Maybe SessionId ×ₛ Nat)
authenticated-global-validation w sid limit =
  authenticated-global-validation-from w sid limit
    (can-have-valid-session-mirror w sid)

authenticated-global-validation-nothing :
  (w : World) (sid : SessionId) (limit : Nat) →
  can-have-valid-session-mirror w sid ≡ nothing →
  authenticated-global-validation w sid limit ≡ expired-decision
authenticated-global-validation-nothing w sid limit eqm =
  subst
    (λ m → authenticated-global-validation-from w sid limit m
             ≡ expired-decision)
    (sym eqm)
    refl

authenticated-global-validation-just :
  (w : World) (sid : SessionId) (limit : Nat)
  (r : CanHaveResult w sid) →
  can-have-valid-session-mirror w sid ≡ just r →
  authenticated-global-validation w sid limit
    ≡ accepted (selection-authenticated-global , just sid , limit)
authenticated-global-validation-just w sid limit r eqm =
  subst
    (λ m → authenticated-global-validation-from w sid limit m
             ≡ accepted (selection-authenticated-global , just sid , limit))
    (sym eqm)
    refl

personal-timeline-validation-from :
  (w : World) (sid : SessionId) (limit : Nat) →
  Maybe (CanHaveResult w sid) →
  Decision (TimelineSelection ×ₛ Maybe SessionId ×ₛ Nat)
personal-timeline-validation-from w sid limit nothing = expired-decision
personal-timeline-validation-from w sid limit (just _) =
  accepted (selection-personal , just sid , limit)

personal-timeline-validation :
  World → SessionId → Nat → Decision (TimelineSelection ×ₛ Maybe SessionId ×ₛ Nat)
personal-timeline-validation w sid limit =
  personal-timeline-validation-from w sid limit
    (can-have-valid-session-mirror w sid)

personal-timeline-validation-nothing :
  (w : World) (sid : SessionId) (limit : Nat) →
  can-have-valid-session-mirror w sid ≡ nothing →
  personal-timeline-validation w sid limit ≡ expired-decision
personal-timeline-validation-nothing w sid limit eqm =
  subst
    (λ m → personal-timeline-validation-from w sid limit m
             ≡ expired-decision)
    (sym eqm)
    refl

personal-timeline-validation-just :
  (w : World) (sid : SessionId) (limit : Nat)
  (r : CanHaveResult w sid) →
  can-have-valid-session-mirror w sid ≡ just r →
  personal-timeline-validation w sid limit
    ≡ accepted (selection-personal , just sid , limit)
personal-timeline-validation-just w sid limit r eqm =
  subst
    (λ m → personal-timeline-validation-from w sid limit m
             ≡ accepted (selection-personal , just sid , limit))
    (sym eqm)
    refl

-- Aligns with prop_timeline_validation_matches_spec.
timeline-validation-matches-spec :
  (w : World) (sid : SessionId) (limit : Nat) →
  (public-timeline-validation w limit
      ≡ accepted (selection-public , nothing , limit)
    ×ₛ Step w (read-global-timeline nothing limit) w
         (returned-timeline
           (take limit (filter (is-post-public w) (World.newest-first w)))))
  ×ₛ
  (∀ {acc} {user} (vs : ValidSession w sid acc user) →
    authenticated-global-validation w sid limit
      ≡ accepted (selection-authenticated-global , just sid , limit)
    ×ₛ Step w (read-global-timeline (just sid) limit) w
         (returned-timeline
           (take limit (filter (can-read-post w sid) (World.newest-first w)))))
  ×ₛ
  (¬ (Σ Account (λ acc → Σ String (λ user → ValidSession w sid acc user))) →
    authenticated-global-validation w sid limit ≡ expired-decision
    ×ₛ personal-timeline-validation w sid limit ≡ expired-decision
    ×ₛ Step w (read-global-timeline (just sid) limit) w expired
    ×ₛ Step w (read-personal-timeline sid limit) w expired)
  ×ₛ
  (∀ {acc} {user} (vs : ValidSession w sid acc user) →
    personal-timeline-validation w sid limit
      ≡ accepted (selection-personal , just sid , limit)
    ×ₛ Step w (read-personal-timeline sid limit) w
         (returned-timeline
           (take limit
             (filterᵇ (follows-post-author w user)
               (filter (can-read-post w sid) (World.newest-first w))))))
timeline-validation-matches-spec w sid limit =
  (refl , get-public-global-timeline)
  , (λ {acc} {user} vs →
      let r , eqm = valid→mirror-just w sid acc user vs
      in authenticated-global-validation-just w sid limit r eqm
         , get-private-global-timeline vs)
  , (λ ¬valid →
      let eqm = no-valid→mirror-nothing w sid ¬valid
      in authenticated-global-validation-nothing w sid limit eqm
         , personal-timeline-validation-nothing w sid limit eqm
         , no-valid→failed-access w sid
             (read-global-timeline (just sid) limit) refl ¬valid
         , no-valid→failed-access w sid
             (read-personal-timeline sid limit) refl ¬valid)
  , (λ {acc} {user} vs →
      let r , eqm = valid→mirror-just w sid acc user vs
      in personal-timeline-validation-just w sid limit r eqm
         , get-personal-timeline vs)

-- Aligns with authenticated_timeline_validation_gates_on_session_before_candidate_reads
-- and timeline_validation_agrees_with_timeline_selection_expiry.
timeline-validation-session-gating :
  (w : World) (sid : SessionId) (limit : Nat) →
  (¬ (Σ Account (λ acc → Σ String (λ user → ValidSession w sid acc user))) →
    authenticated-global-validation w sid limit ≡ expired-decision
    ×ₛ personal-timeline-validation w sid limit ≡ expired-decision)
  ×ₛ
  (Σ Account (λ acc → Σ String (λ user → ValidSession w sid acc user)) →
    authenticated-global-validation w sid limit
      ≡ accepted (selection-authenticated-global , just sid , limit)
    ×ₛ personal-timeline-validation w sid limit
      ≡ accepted (selection-personal , just sid , limit))
  ×ₛ
  (public-timeline-validation w limit
    ≡ accepted (selection-public , nothing , limit))
timeline-validation-session-gating w sid limit =
  (λ ¬valid →
    let eqm = no-valid→mirror-nothing w sid ¬valid
    in authenticated-global-validation-nothing w sid limit eqm
       , personal-timeline-validation-nothing w sid limit eqm)
  , (λ (acc , user , vs) →
      let r , eqm = valid→mirror-just w sid acc user vs
      in authenticated-global-validation-just w sid limit r eqm
         , personal-timeline-validation-just w sid limit r eqm)
  , refl

data TimelineError : Set where
  timeline-expired-error : TimelineError

timeline-error-to-validation : TimelineError → DecisionFailure
timeline-error-to-validation timeline-expired-error = expired-failure

-- Aligns with timeline_expired_error_maps_to_validation_expired.
timeline-expired-error-maps-to-validation-expired :
  timeline-error-to-validation timeline-expired-error ≡ expired-failure
timeline-expired-error-maps-to-validation-expired = refl

malformed-wire-not-session-expired :
  malformed-wire ≡ session-expired-wire → ⊥
malformed-wire-not-session-expired ()

malformed-wire-not-access-denied :
  malformed-wire ≡ access-denied-wire → ⊥
malformed-wire-not-access-denied ()

session-expired-wire-not-access-denied :
  session-expired-wire ≡ access-denied-wire → ⊥
session-expired-wire-not-access-denied ()

malformed-kind-to-failure : MalformedKind → DecisionFailure
malformed-kind-to-failure _ = malformed-failure

-- Aligns with read_errors_map_to_shared_wire_classes and
-- prop_read_validation_error_mapping for every structural malformed kind,
-- including InvalidSelection.
structural-malformed-wire-mapping :
  (k : MalformedKind) →
  wire-failure (malformed-kind-to-failure k) ≡ malformed-wire
  ×ₛ (wire-failure (malformed-kind-to-failure k)
        ≡ session-expired-wire → ⊥)
  ×ₛ (wire-failure (malformed-kind-to-failure k)
        ≡ access-denied-wire → ⊥)
structural-malformed-wire-mapping k =
  refl
  , (λ ne → malformed-wire-not-session-expired ne)
  , (λ ne → malformed-wire-not-access-denied ne)

-- Aligns with prop_read_validation_error_mapping and
-- read_errors_map_to_shared_wire_classes.
read-validation-wire-mapping :
  ((r : DenialReason) →
    wire-failure (denied-failure r) ≡ access-denied-wire
    ×ₛ (wire-failure (denied-failure r) ≡ malformed-wire → ⊥)
    ×ₛ (wire-failure (denied-failure r) ≡ session-expired-wire → ⊥))
  ×ₛ
  (wire-failure malformed-failure ≡ malformed-wire
    ×ₛ (wire-failure malformed-failure ≡ session-expired-wire → ⊥)
    ×ₛ (wire-failure malformed-failure ≡ access-denied-wire → ⊥))
  ×ₛ
  (wire-failure expired-failure ≡ session-expired-wire
    ×ₛ (wire-failure expired-failure ≡ malformed-wire → ⊥)
    ×ₛ (wire-failure expired-failure ≡ access-denied-wire → ⊥))
read-validation-wire-mapping =
  (λ r →
    proj₁ (denial-reasons-wire-collapse r)
    , (λ ne → malformed-wire-not-access-denied (sym ne))
    , (λ ne → session-expired-wire-not-access-denied (sym ne)))
  , (refl
     , (λ ne → malformed-wire-not-session-expired ne)
     , (λ ne → malformed-wire-not-access-denied ne))
  , (refl
     , (λ ne → malformed-wire-not-session-expired (sym ne))
     , (λ ne → session-expired-wire-not-access-denied ne))
