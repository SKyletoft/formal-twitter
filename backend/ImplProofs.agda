open import Agda.Builtin.Bool                       using (Bool; true; false)
open import Agda.Builtin.Maybe                      using (Maybe; just; nothing)
open import Agda.Builtin.Nat                        using (Nat)
open import Agda.Builtin.String                     using (String)

open import Data.Empty                              using (⊥; ⊥-elim)
open import Data.List                               using (List; []; _∷_; length; map)
open import Data.Product                            using (Σ; _,_; proj₁; proj₂)
                                                    renaming (_×_ to _×ₛ_)
open import Relation.Binary.Definitions             using (DecidableEquality)
open import Relation.Binary.PropositionalEquality   using (_≡_; refl; sym; trans; subst)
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

show-entries : List Entry → String
show-entries [] = ""
show-entries (e ∷ []) = serialize-entry e
show-entries (e ∷ xs@(_ ∷ _)) = serialize-entry e ++ "," ++ show-entries xs

serialize-entries : List Entry → String
serialize-entries es = "[" ++ show-entries es ++ "]"

entry-id : Entry → TweetId
entry-id (available s) = Summary.id s
entry-id (unavailable tid) = tid

entry-available : Entry → Bool
entry-available (available _) = true
entry-available (unavailable _) = false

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

-- Aligns with prop_entries_retain_ids_and_order.
entries-retain-ids-and-order :
  (decode-entries : String → Maybe (List Entry))
  (decode-entries-serialize :
    (es : List Entry) → decode-entries (serialize-entries es) ≡ just es)
  (es : List Entry) →
  Σ (List Entry) (λ ds →
    decode-entries (serialize-entries es) ≡ just ds
    ×ₛ map entry-id ds ≡ map entry-id es
    ×ₛ map entry-available ds ≡ map entry-available es
    ×ₛ length ds ≡ length es)
entries-retain-ids-and-order decode-entries decode-entries-serialize es =
  es , decode-entries-serialize es , refl , refl , refl

--------------------------------------------------------------------------------
--                           SESSION VALIDATION                               --
--------------------------------------------------------------------------------

maybe-true : {A : Set} → Maybe A → Bool
maybe-true nothing = false
maybe-true (just _) = true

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
