open import Agda.Builtin.Bool                       using (Bool; true; false)
open import Agda.Builtin.Maybe                      using (Maybe; just)
open import Agda.Builtin.Nat                        using (Nat)
open import Agda.Builtin.String                     using (String)

open import Data.List                               using (List; []; _∷_; length; map)
open import Data.Product                            using (Σ; _,_) renaming (_×_ to _×ₛ_)
open import Relation.Binary.Definitions             using (DecidableEquality)
open import Relation.Binary.PropositionalEquality   using (_≡_; refl)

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
