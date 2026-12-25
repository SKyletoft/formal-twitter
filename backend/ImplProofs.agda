open import Agda.Builtin.Bool                       using (Bool; true; false)
open import Agda.Builtin.Maybe                      using (Maybe; just; nothing)
open import Agda.Builtin.Nat                        using (Nat)
open import Agda.Builtin.String                     using (String)

open import Data.Empty                              using (⊥; ⊥-elim)
open import Data.Nat.Base                           using (zero; suc; _≤_; z≤n; s≤s)
open import Level                                  using (Level)
open import Data.List                               using (List; []; _∷_; length; map;
                                                          filter; filterᵇ; take)
open import Data.Product                            using (Σ; _,_; proj₁; proj₂)
                                                    renaming (_×_ to _×ₛ_)
open import Relation.Binary.Definitions             using (DecidableEquality)
open import Relation.Binary.PropositionalEquality   using (_≡_; refl; sym; trans; subst; cong)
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

take-length≤length :
  (n : Nat) {A : Set} (xs : List A) →
  length (take n xs) ≤ length xs
take-length≤length zero xs = z≤n
take-length≤length (suc n) [] = z≤n
take-length≤length (suc n) (x ∷ xs) =
  s≤s (take-length≤length n xs)

-- Aligns with prop_take_first_returns_prefix_within_bounds.
take-first-returns-prefix-and-bounded :
  (limit : Nat) (ids : List PostId) →
  take-first-mirror limit ids ≡ take limit ids
  ×ₛ length (take-first-mirror limit ids) ≤ limit
  ×ₛ length (take-first-mirror limit ids) ≤ length ids
take-first-returns-prefix-and-bounded limit ids =
  refl , take-length≤n limit ids , take-length≤length limit ids
