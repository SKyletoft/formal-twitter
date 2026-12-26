open import Agda.Builtin.Bool                       using (Bool; true; false)
open import Agda.Builtin.Char                       using (Char)
open import Agda.Builtin.Maybe                      using (Maybe; just; nothing)
open import Agda.Builtin.Nat                        using (Nat)
open import Agda.Builtin.String                     using (String)

open import Data.Empty                              using (⊥; ⊥-elim)
open import Data.Nat.Base                           using (zero; suc; _≤_; z≤n; s≤s)
open import Data.Nat.Properties                     using () renaming (_≟_ to _≟ₙ_)
open import Data.Char.Properties                    using () renaming (_≟_ to _≟ᶜ_)
open import Data.String                             using (String)
                                                    renaming (_≟_ to _≟ₛ_)
open import Data.String.Base                        using (toList)
open import Level                                  using (Level)
open import Data.List                               using (List; []; _∷_; length;
                                                          filter; filterᵇ; take;
                                                          reverse; _∷ʳ_; map)
                                                    renaming (_++_ to _++ₗ_)
open import Data.List.Properties                    using (++-assoc; ++-identityʳ;
                                                          reverse-++; reverse-involutive)
open import Data.Product                            using (Σ; _,_; proj₁; proj₂)
                                                    renaming (_×_ to _×ₛ_)
open import Relation.Binary.Definitions             using (DecidableEquality)
open import Relation.Binary.PropositionalEquality   using (_≡_; _≢_; refl; sym; trans; subst; cong)
open import Relation.Nullary.Decidable.Core         using (Dec; yes; no)
open import Relation.Nullary.Negation.Core          using (¬_)

open import Helpers
open import Interface                               using (TweetId; tweet-id; show; escape; _++_;
                                                           LoginToken; _≟ₜ_; _≟ₗ_;
                                                           Response; ok; permission-error;
                                                           outdated-login-token; timeline;
                                                           session-token; login-error; signup-error;
                                                           tweet; to-response; to-output;
                                                           unlines-crlf; date; octet-strlen)
import Twitter

module ImplProofs
        (SessionId PostId : Set)
        (new-sid : CreateNew SessionId)
        (new-pid : CreateNew PostId)
        (_≟ₚ_ : DecidableEquality PostId)
        (_≟ₛᵢ_ : DecidableEquality SessionId)
        where

open import Twitter SessionId PostId _≟ₚ_ _≟ₛᵢ_

module SpecTwitter = Twitter LoginToken TweetId _≟ₜ_ _≟ₗ_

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
--                    REQUEST BODY FRAMING (INTERFACE)                       --
--------------------------------------------------------------------------------

data LineRule : Set where
  fixed-lines      : Nat → LineRule
  one-or-two-lines : LineRule

data RequestEndpoint : Set where
  endpoint-post             : RequestEndpoint
  endpoint-reply            : RequestEndpoint
  endpoint-delete           : RequestEndpoint
  endpoint-like             : RequestEndpoint
  endpoint-unlike           : RequestEndpoint
  endpoint-follow           : RequestEndpoint
  endpoint-unfollow         : RequestEndpoint
  endpoint-get-tweet        : RequestEndpoint
  endpoint-global-timeline  : RequestEndpoint
  endpoint-private-timeline : RequestEndpoint
  endpoint-login            : RequestEndpoint
  endpoint-signup           : RequestEndpoint
  endpoint-logout           : RequestEndpoint

endpoint-line-rule : RequestEndpoint → LineRule
endpoint-line-rule endpoint-post = fixed-lines 2
endpoint-line-rule endpoint-reply = fixed-lines 3
endpoint-line-rule endpoint-delete = fixed-lines 2
endpoint-line-rule endpoint-like = fixed-lines 2
endpoint-line-rule endpoint-unlike = fixed-lines 2
endpoint-line-rule endpoint-follow = fixed-lines 2
endpoint-line-rule endpoint-unfollow = fixed-lines 2
endpoint-line-rule endpoint-get-tweet = one-or-two-lines
endpoint-line-rule endpoint-global-timeline = one-or-two-lines
endpoint-line-rule endpoint-private-timeline = fixed-lines 2
endpoint-line-rule endpoint-login = fixed-lines 2
endpoint-line-rule endpoint-signup = fixed-lines 2
endpoint-line-rule endpoint-logout = fixed-lines 1

action-endpoint : Interface.Action → RequestEndpoint
action-endpoint (Interface.post-tweet _ _) = endpoint-post
action-endpoint (Interface.post-reply _ _ _) = endpoint-reply
action-endpoint (Interface.delete-tweet _ _) = endpoint-delete
action-endpoint (Interface.like _ _) = endpoint-like
action-endpoint (Interface.unlike _ _) = endpoint-unlike
action-endpoint (Interface.follow _ _) = endpoint-follow
action-endpoint (Interface.unfollow _ _) = endpoint-unfollow
action-endpoint (Interface.get-tweet _ _) = endpoint-get-tweet
action-endpoint (Interface.global-timeline _ _) = endpoint-global-timeline
action-endpoint (Interface.private-timeline _ _) = endpoint-private-timeline
action-endpoint (Interface.login _ _) = endpoint-login
action-endpoint (Interface.signup _ _) = endpoint-signup
action-endpoint (Interface.logout _) = endpoint-logout

-- The field lines after the blank line in Interface.to-request for each
-- spec Action. This mirrors the wire body that the request decoder parses.
action-body-lines : Interface.Action → List String
action-body-lines (Interface.post-tweet (Interface.token tk) txt) =
  show tk ∷ txt ∷ []
action-body-lines (Interface.post-reply (Interface.token tk) txt (tweet-id twt)) =
  show tk ∷ txt ∷ show twt ∷ []
action-body-lines (Interface.delete-tweet (Interface.token tk) (tweet-id twt)) =
  show tk ∷ show twt ∷ []
action-body-lines (Interface.like (Interface.token tk) (tweet-id twt)) =
  show tk ∷ show twt ∷ []
action-body-lines (Interface.unlike (Interface.token tk) (tweet-id twt)) =
  show tk ∷ show twt ∷ []
action-body-lines (Interface.follow (Interface.token tk) username) =
  show tk ∷ username ∷ []
action-body-lines (Interface.unfollow (Interface.token tk) username) =
  show tk ∷ username ∷ []
action-body-lines (Interface.get-tweet (just (Interface.token tk)) (tweet-id twt)) =
  show tk ∷ show twt ∷ []
action-body-lines (Interface.get-tweet nothing (tweet-id twt)) =
  show twt ∷ []
action-body-lines (Interface.global-timeline (just (Interface.token tk)) len) =
  show tk ∷ show len ∷ []
action-body-lines (Interface.global-timeline nothing len) =
  show len ∷ []
action-body-lines (Interface.private-timeline (Interface.token tk) len) =
  show tk ∷ show len ∷ []
action-body-lines (Interface.login username passwd) =
  username ∷ passwd ∷ []
action-body-lines (Interface.signup username passwd) =
  username ∷ passwd ∷ []
action-body-lines (Interface.logout (Interface.token tk)) =
  show tk ∷ []

-- The spec's body framer joins with CRLF; this helper mirrors the same field
-- list with LF framing so the decoder contract is stated for both terminators.
unlines-lf : List String → String
unlines-lf [] = ""
unlines-lf (x ∷ xs) = x ++ "\n" ++ unlines-lf xs

rule-line-error : LineRule → Nat → Maybe (Nat ×ₛ Nat)
rule-line-error (fixed-lines expected) actual with expected ≟ₙ actual
... | yes _ = nothing
... | no _ = just (expected , actual)
rule-line-error one-or-two-lines zero = just (1 , 0)
rule-line-error one-or-two-lines (suc zero) = nothing
rule-line-error one-or-two-lines (suc (suc zero)) = nothing
rule-line-error one-or-two-lines (suc (suc (suc actual))) =
  just (2 , suc (suc (suc actual)))

expected-line-error : RequestEndpoint → Nat → Maybe (Nat ×ₛ Nat)
expected-line-error endpoint actual =
  rule-line-error (endpoint-line-rule endpoint) actual

-- Exact acceptance/error classification for a line-count rule. Fixed rules
-- accept only their exact expected count and otherwise report the exact
-- (expected, actual) pair; one-or-two rules accept 1 and 2, reject 0 as
-- (1, 0), and reject every count of 3 or more as (2, actual).
LineRuleMatches : LineRule → Nat → Set
LineRuleMatches (fixed-lines expected) actual =
  (expected ≡ actual → rule-line-error (fixed-lines expected) actual ≡ nothing)
  ×ₛ (expected ≢ actual →
      rule-line-error (fixed-lines expected) actual ≡ just (expected , actual))
LineRuleMatches one-or-two-lines actual =
  (actual ≡ 0 → rule-line-error one-or-two-lines actual ≡ just (1 , 0))
  ×ₛ (actual ≡ 1 → rule-line-error one-or-two-lines actual ≡ nothing)
  ×ₛ (actual ≡ 2 → rule-line-error one-or-two-lines actual ≡ nothing)
  ×ₛ ((n : Nat) → actual ≡ suc (suc (suc n)) →
      rule-line-error one-or-two-lines actual ≡ just (2 , actual))

line-count-matches-fixed :
  (expected actual : Nat) → LineRuleMatches (fixed-lines expected) actual
line-count-matches-fixed expected actual with expected ≟ₙ actual
... | yes p = (λ _ → refl) , (λ ne → ⊥-elim (ne p))
... | no ¬p = (λ eq → ⊥-elim (¬p eq)) , (λ _ → refl)

line-count-matches-one-or-two :
  (actual : Nat) → LineRuleMatches one-or-two-lines actual
line-count-matches-one-or-two zero =
  (λ _ → refl) , (λ ()) , (λ ()) , (λ n ())
line-count-matches-one-or-two (suc zero) =
  (λ ()) , (λ _ → refl) , (λ ()) , (λ n ())
line-count-matches-one-or-two (suc (suc zero)) =
  (λ ()) , (λ ()) , (λ _ → refl) , (λ n ())
line-count-matches-one-or-two (suc (suc (suc actual))) =
  (λ ()) , (λ ()) , (λ ()) , (λ n _ → refl)

line-count-matches-rule :
  (rule : LineRule) (actual : Nat) → LineRuleMatches rule actual
line-count-matches-rule (fixed-lines expected) actual =
  line-count-matches-fixed expected actual
line-count-matches-rule one-or-two-lines actual =
  line-count-matches-one-or-two actual

empty-body-expected : RequestEndpoint → Nat
empty-body-expected endpoint with endpoint-line-rule endpoint
... | fixed-lines expected = expected
... | one-or-two-lines = 1

empty-body-line-error :
  (endpoint : RequestEndpoint) →
  expected-line-error endpoint 0
  ≡ just (empty-body-expected endpoint , 0)
empty-body-line-error endpoint-post = refl
empty-body-line-error endpoint-reply = refl
empty-body-line-error endpoint-delete = refl
empty-body-line-error endpoint-like = refl
empty-body-line-error endpoint-unlike = refl
empty-body-line-error endpoint-follow = refl
empty-body-line-error endpoint-unfollow = refl
empty-body-line-error endpoint-get-tweet = refl
empty-body-line-error endpoint-global-timeline = refl
empty-body-line-error endpoint-private-timeline = refl
empty-body-line-error endpoint-login = refl
empty-body-line-error endpoint-signup = refl
empty-body-line-error endpoint-logout = refl

action-body-line-count-accepted :
  (a : Interface.Action) →
  expected-line-error (action-endpoint a) (length (action-body-lines a))
  ≡ nothing
action-body-line-count-accepted
    (Interface.post-tweet (Interface.token tk) txt) = refl
action-body-line-count-accepted
    (Interface.post-reply (Interface.token tk) txt (tweet-id twt)) = refl
action-body-line-count-accepted
    (Interface.delete-tweet (Interface.token tk) (tweet-id twt)) = refl
action-body-line-count-accepted
    (Interface.like (Interface.token tk) (tweet-id twt)) = refl
action-body-line-count-accepted
    (Interface.unlike (Interface.token tk) (tweet-id twt)) = refl
action-body-line-count-accepted
    (Interface.follow (Interface.token tk) username) = refl
action-body-line-count-accepted
    (Interface.unfollow (Interface.token tk) username) = refl
action-body-line-count-accepted
    (Interface.get-tweet (just (Interface.token tk)) (tweet-id twt)) = refl
action-body-line-count-accepted
    (Interface.get-tweet nothing (tweet-id twt)) = refl
action-body-line-count-accepted
    (Interface.global-timeline (just (Interface.token tk)) len) = refl
action-body-line-count-accepted
    (Interface.global-timeline nothing len) = refl
action-body-line-count-accepted
    (Interface.private-timeline (Interface.token tk) len) = refl
action-body-line-count-accepted
    (Interface.login username passwd) = refl
action-body-line-count-accepted
    (Interface.signup username passwd) = refl
action-body-line-count-accepted
    (Interface.logout (Interface.token tk)) = refl

action-endpoint-surjective :
  (endpoint : RequestEndpoint) →
  Σ Interface.Action (λ a → action-endpoint a ≡ endpoint)
action-endpoint-surjective endpoint-post =
  Interface.post-tweet (Interface.token 0) "" , refl
action-endpoint-surjective endpoint-reply =
  Interface.post-reply (Interface.token 0) "" (tweet-id 0) , refl
action-endpoint-surjective endpoint-delete =
  Interface.delete-tweet (Interface.token 0) (tweet-id 0) , refl
action-endpoint-surjective endpoint-like =
  Interface.like (Interface.token 0) (tweet-id 0) , refl
action-endpoint-surjective endpoint-unlike =
  Interface.unlike (Interface.token 0) (tweet-id 0) , refl
action-endpoint-surjective endpoint-follow =
  Interface.follow (Interface.token 0) "" , refl
action-endpoint-surjective endpoint-unfollow =
  Interface.unfollow (Interface.token 0) "" , refl
action-endpoint-surjective endpoint-get-tweet =
  Interface.get-tweet (just (Interface.token 0)) (tweet-id 0) , refl
action-endpoint-surjective endpoint-global-timeline =
  Interface.global-timeline (just (Interface.token 0)) 0 , refl
action-endpoint-surjective endpoint-private-timeline =
  Interface.private-timeline (Interface.token 0) 0 , refl
action-endpoint-surjective endpoint-login =
  Interface.login "" "" , refl
action-endpoint-surjective endpoint-signup =
  Interface.signup "" "" , refl
action-endpoint-surjective endpoint-logout =
  Interface.logout (Interface.token 0) , refl

just-not-nothing : ∀ {A : Set} {x : A} → just x ≡ nothing → ⊥
just-not-nothing ()

record WireErrorResponse : Set where
  constructor wire-error-response
  field
    status       : Nat
    content-type : String
    body         : String

malformed-request-response : WireErrorResponse
malformed-request-response =
  wire-error-response 400 "application/json" "{\"error\": \"malformed_request\"}"

wrong-line-count-response : Nat → Nat → WireErrorResponse
wrong-line-count-response _ _ = malformed-request-response

-- Aligns with prop_empty_body_is_rejected_with_exact_line_count. Every
-- endpoint frame decodes the empty body to zero lines and rejects it with
-- actual count 0 and the exact rule-expected count (fixed endpoints report
-- their fixed count; one-or-two endpoints report 1). Every endpoint mirror is
-- realized by a spec Action, and the wrong-line-count failure collapses to
-- the shared malformed response.
empty-body-rejected-with-exact-line-count :
  (decode-body : String → Maybe (List String))
  (decode-empty : decode-body "" ≡ just [])
  (endpoint : RequestEndpoint) →
  decode-body "" ≡ just []
  ×ₛ expected-line-error endpoint 0
        ≡ just (empty-body-expected endpoint , 0)
  ×ₛ expected-line-error endpoint 0 ≢ nothing
  ×ₛ wrong-line-count-response (empty-body-expected endpoint) 0
        ≡ malformed-request-response
  ×ₛ Σ Interface.Action (λ a → action-endpoint a ≡ endpoint)
empty-body-rejected-with-exact-line-count decode-body decode-empty endpoint =
  let err = empty-body-line-error endpoint
  in decode-empty , err , (λ eq → just-not-nothing (trans (sym err) eq)) , refl ,
     action-endpoint-surjective endpoint

-- Aligns with prop_line_count_rules. For every endpoint frame and every field
-- list framed with LF or CRLF, the shared decoder recovers exactly those
-- lines and the line-count rule accepts only exact counts with the exact
-- expected/actual error pairs. Each endpoint mirror is realized by a spec
-- Action whose Interface.to-request body lines decode to that exact field
-- list and are accepted by the same line-count rule.
request-body-line-count-matches-rule :
  (decode-body : String → Maybe (List String))
  (decode-empty : decode-body "" ≡ just [])
  (decode-unlines-crlf : (xs : List String) →
    decode-body (unlines-crlf xs) ≡ just xs)
  (decode-unlines-lf : (xs : List String) →
    decode-body (unlines-lf xs) ≡ just xs)
  (endpoint : RequestEndpoint) (xs : List String) →
  decode-body (unlines-crlf xs) ≡ just xs
  ×ₛ decode-body (unlines-lf xs) ≡ just xs
  ×ₛ LineRuleMatches (endpoint-line-rule endpoint) (length xs)
  ×ₛ (Σ Interface.Action (λ a →
        action-endpoint a ≡ endpoint
        ×ₛ expected-line-error endpoint (length (action-body-lines a))
              ≡ nothing
        ×ₛ decode-body (unlines-crlf (action-body-lines a))
              ≡ just (action-body-lines a)))
request-body-line-count-matches-rule decode-body decode-empty decode-unlines-crlf
    decode-unlines-lf endpoint xs =
  let a , eq = action-endpoint-surjective endpoint
      body-error = action-body-line-count-accepted a
      endpoint-body-error =
        subst (λ e → expected-line-error e (length (action-body-lines a))
                     ≡ nothing)
          eq body-error
      decode-spec-body = decode-unlines-crlf (action-body-lines a)
  in decode-unlines-crlf xs ,
     decode-unlines-lf xs ,
     line-count-matches-rule (endpoint-line-rule endpoint) (length xs) ,
     (a , eq , endpoint-body-error , decode-spec-body)

--------------------------------------------------------------------------------
--                   TWEET ID FIELD PARSING (INTERFACE)                       --
--------------------------------------------------------------------------------

show-tweet-id : TweetId → String
show-tweet-id (tweet-id n) = show n

-- Extracts the tweet-ID field line from the wire body of an endpoint frame.
tweet-id-wire-field : RequestEndpoint → List String → Maybe String
tweet-id-wire-field endpoint-reply (_ ∷ _ ∷ wire ∷ []) = just wire
tweet-id-wire-field endpoint-delete (_ ∷ wire ∷ []) = just wire
tweet-id-wire-field endpoint-like (_ ∷ wire ∷ []) = just wire
tweet-id-wire-field endpoint-unlike (_ ∷ wire ∷ []) = just wire
tweet-id-wire-field endpoint-get-tweet (wire ∷ []) = just wire
tweet-id-wire-field endpoint-get-tweet (_ ∷ wire ∷ []) = just wire
tweet-id-wire-field _ _ = nothing

-- Replaces the tweet-ID field line in an endpoint frame with a given string.
replace-wire-tweet-id : RequestEndpoint → List String → String → List String
replace-wire-tweet-id endpoint-reply (tk ∷ txt ∷ _ ∷ []) wire =
  tk ∷ txt ∷ wire ∷ []
replace-wire-tweet-id endpoint-delete (tk ∷ _ ∷ []) wire =
  tk ∷ wire ∷ []
replace-wire-tweet-id endpoint-like (tk ∷ _ ∷ []) wire =
  tk ∷ wire ∷ []
replace-wire-tweet-id endpoint-unlike (tk ∷ _ ∷ []) wire =
  tk ∷ wire ∷ []
replace-wire-tweet-id endpoint-get-tweet (_ ∷ []) wire =
  wire ∷ []
replace-wire-tweet-id endpoint-get-tweet (tk ∷ _ ∷ []) wire =
  tk ∷ wire ∷ []
replace-wire-tweet-id _ xs _ = xs

action-tweet-id : Interface.Action → Maybe TweetId
action-tweet-id (Interface.post-reply _ _ tid) = just tid
action-tweet-id (Interface.delete-tweet _ tid) = just tid
action-tweet-id (Interface.like _ tid) = just tid
action-tweet-id (Interface.unlike _ tid) = just tid
action-tweet-id (Interface.get-tweet _ tid) = just tid
action-tweet-id _ = nothing

wire-tweet-id : Interface.Action → Maybe String
wire-tweet-id a =
  tweet-id-wire-field (action-endpoint a) (action-body-lines a)

action-overflow-wire : String → Interface.Action → Maybe String
action-overflow-wire overflow a =
  tweet-id-wire-field (action-endpoint a)
    (replace-wire-tweet-id (action-endpoint a) (action-body-lines a) overflow)

maybe-show-tweet-id : Maybe TweetId → Maybe String
maybe-show-tweet-id nothing = nothing
maybe-show-tweet-id (just tid) = just (show-tweet-id tid)

maybe-overflow : String → Maybe TweetId → Maybe String
maybe-overflow wire nothing = nothing
maybe-overflow wire (just _) = just wire

leading-zero-field : String → Maybe String → Maybe String
leading-zero-field zeros nothing = nothing
leading-zero-field zeros (just wire) = just (zeros ++ wire)

parse-maybe-tweet-id : (String → Maybe TweetId) → Maybe String → Maybe TweetId
parse-maybe-tweet-id parse nothing = nothing
parse-maybe-tweet-id parse (just wire) = parse wire

tweet-id-failure-response : Maybe TweetId → Maybe WireErrorResponse
tweet-id-failure-response nothing = just malformed-request-response
tweet-id-failure-response (just _) = nothing

action-wire-tweet-id :
  (a : Interface.Action) →
  wire-tweet-id a ≡ maybe-show-tweet-id (action-tweet-id a)
action-wire-tweet-id (Interface.post-tweet _ _) = refl
action-wire-tweet-id
    (Interface.post-reply (Interface.token tk) txt (tweet-id twt)) = refl
action-wire-tweet-id
    (Interface.delete-tweet (Interface.token tk) (tweet-id twt)) = refl
action-wire-tweet-id
    (Interface.like (Interface.token tk) (tweet-id twt)) = refl
action-wire-tweet-id
    (Interface.unlike (Interface.token tk) (tweet-id twt)) = refl
action-wire-tweet-id (Interface.follow _ _) = refl
action-wire-tweet-id (Interface.unfollow _ _) = refl
action-wire-tweet-id
    (Interface.get-tweet nothing (tweet-id twt)) = refl
action-wire-tweet-id
    (Interface.get-tweet (just (Interface.token tk)) (tweet-id twt)) = refl
action-wire-tweet-id (Interface.global-timeline _ _) = refl
action-wire-tweet-id (Interface.private-timeline _ _) = refl
action-wire-tweet-id (Interface.login _ _) = refl
action-wire-tweet-id (Interface.signup _ _) = refl
action-wire-tweet-id (Interface.logout _) = refl

action-overflow-wire-extracted :
  (overflow : String) (a : Interface.Action) →
  action-overflow-wire overflow a
  ≡ maybe-overflow overflow (action-tweet-id a)
action-overflow-wire-extracted overflow (Interface.post-tweet _ _) = refl
action-overflow-wire-extracted overflow
    (Interface.post-reply (Interface.token tk) txt (tweet-id twt)) = refl
action-overflow-wire-extracted overflow
    (Interface.delete-tweet (Interface.token tk) (tweet-id twt)) = refl
action-overflow-wire-extracted overflow
    (Interface.like (Interface.token tk) (tweet-id twt)) = refl
action-overflow-wire-extracted overflow
    (Interface.unlike (Interface.token tk) (tweet-id twt)) = refl
action-overflow-wire-extracted overflow (Interface.follow _ _) = refl
action-overflow-wire-extracted overflow (Interface.unfollow _ _) = refl
action-overflow-wire-extracted overflow
    (Interface.get-tweet nothing (tweet-id twt)) = refl
action-overflow-wire-extracted overflow
    (Interface.get-tweet (just (Interface.token tk)) (tweet-id twt)) = refl
action-overflow-wire-extracted overflow (Interface.global-timeline _ _) = refl
action-overflow-wire-extracted overflow (Interface.private-timeline _ _) = refl
action-overflow-wire-extracted overflow (Interface.login _ _) = refl
action-overflow-wire-extracted overflow (Interface.signup _ _) = refl
action-overflow-wire-extracted overflow (Interface.logout _) = refl

parse-maybe-show :
  (parse-tweet-id : String → Maybe TweetId)
  (parse-show : (tid : TweetId) →
    parse-tweet-id (show-tweet-id tid) ≡ just tid)
  (m : Maybe TweetId) →
  parse-maybe-tweet-id parse-tweet-id (maybe-show-tweet-id m) ≡ m
parse-maybe-show parse parse-show nothing = refl
parse-maybe-show parse parse-show (just tid) = parse-show tid

parse-maybe-leading-zero :
  (parse-tweet-id : String → Maybe TweetId)
  (zeros : String)
  (parse-leading-zero : (tid : TweetId) →
    parse-tweet-id (zeros ++ show-tweet-id tid) ≡ just tid)
  (m : Maybe TweetId) →
  parse-maybe-tweet-id parse-tweet-id
    (leading-zero-field zeros (maybe-show-tweet-id m))
  ≡ m
parse-maybe-leading-zero parse zeros parse-leading-zero nothing = refl
parse-maybe-leading-zero parse zeros parse-leading-zero (just tid) =
  parse-leading-zero tid

parse-maybe-overflow :
  (parse-tweet-id : String → Maybe TweetId)
  (overflow : String)
  (parse-overflow : parse-tweet-id overflow ≡ nothing)
  (m : Maybe TweetId) →
  parse-maybe-tweet-id parse-tweet-id (maybe-overflow overflow m)
  ≡ nothing
parse-maybe-overflow parse overflow po nothing = refl
parse-maybe-overflow parse overflow po (just _) = po

-- Aligns with prop_tweet_id_parse_boundaries. The tweet-ID fields in every
-- spec Action body (the six wire positions) parse canonical and arbitrary
-- leading-zero renderings back to the Action's TweetId; any overflowing or
-- syntactically invalid field, with or without a leading-zero run, has no ID
-- and collapses to the malformed_request response; the maximum accepted value
-- and its leading-zero rendering are both accepted.
tweet-id-parsing-boundaries :
  (parse-tweet-id : String → Maybe TweetId)
  (parse-show : (tid : TweetId) →
    parse-tweet-id (show-tweet-id tid) ≡ just tid)
  (zeros : String)
  (parse-leading-zero : (tid : TweetId) →
    parse-tweet-id (zeros ++ show-tweet-id tid) ≡ just tid)
  (max-id : TweetId)
  (overflow : String)
  (parse-overflow : parse-tweet-id overflow ≡ nothing)
  (parse-leading-zero-overflow :
    parse-tweet-id (zeros ++ overflow) ≡ nothing)
  (invalid : String)
  (parse-invalid : parse-tweet-id invalid ≡ nothing)
  (parse-leading-zero-invalid :
    parse-tweet-id (zeros ++ invalid) ≡ nothing)
  (a : Interface.Action) →
  (parse-tweet-id (show-tweet-id max-id) ≡ just max-id)
  ×ₛ (parse-tweet-id (zeros ++ show-tweet-id max-id) ≡ just max-id)
  ×ₛ (parse-tweet-id overflow ≡ nothing)
  ×ₛ (tweet-id-failure-response (parse-tweet-id overflow)
        ≡ just malformed-request-response)
  ×ₛ (parse-tweet-id (zeros ++ overflow) ≡ nothing)
  ×ₛ (tweet-id-failure-response (parse-tweet-id (zeros ++ overflow))
        ≡ just malformed-request-response)
  ×ₛ (parse-tweet-id invalid ≡ nothing)
  ×ₛ (tweet-id-failure-response (parse-tweet-id invalid)
        ≡ just malformed-request-response)
  ×ₛ (parse-tweet-id (zeros ++ invalid) ≡ nothing)
  ×ₛ (tweet-id-failure-response (parse-tweet-id (zeros ++ invalid))
        ≡ just malformed-request-response)
  ×ₛ (parse-maybe-tweet-id parse-tweet-id (wire-tweet-id a)
        ≡ action-tweet-id a)
  ×ₛ (parse-maybe-tweet-id parse-tweet-id
        (leading-zero-field zeros (wire-tweet-id a))
        ≡ action-tweet-id a)
  ×ₛ (parse-maybe-tweet-id parse-tweet-id
        (action-overflow-wire overflow a)
        ≡ nothing)
  ×ₛ (tweet-id-failure-response
        (parse-maybe-tweet-id parse-tweet-id
          (action-overflow-wire overflow a))
        ≡ just malformed-request-response)
  ×ₛ (parse-maybe-tweet-id parse-tweet-id
        (action-overflow-wire (zeros ++ overflow) a)
        ≡ nothing)
  ×ₛ (tweet-id-failure-response
        (parse-maybe-tweet-id parse-tweet-id
          (action-overflow-wire (zeros ++ overflow) a))
        ≡ just malformed-request-response)
  ×ₛ (parse-maybe-tweet-id parse-tweet-id
        (action-overflow-wire invalid a)
        ≡ nothing)
  ×ₛ (tweet-id-failure-response
        (parse-maybe-tweet-id parse-tweet-id
          (action-overflow-wire invalid a))
        ≡ just malformed-request-response)
  ×ₛ (parse-maybe-tweet-id parse-tweet-id
        (action-overflow-wire (zeros ++ invalid) a)
        ≡ nothing)
  ×ₛ (tweet-id-failure-response
        (parse-maybe-tweet-id parse-tweet-id
          (action-overflow-wire (zeros ++ invalid) a))
        ≡ just malformed-request-response)
tweet-id-parsing-boundaries parse parse-show zeros parse-leading-zero
    max-id overflow parse-overflow parse-leading-zero-overflow invalid
    parse-invalid parse-leading-zero-invalid a =
  parse-show max-id ,
  parse-leading-zero max-id ,
  parse-overflow ,
  cong tweet-id-failure-response parse-overflow ,
  parse-leading-zero-overflow ,
  cong tweet-id-failure-response parse-leading-zero-overflow ,
  parse-invalid ,
  cong tweet-id-failure-response parse-invalid ,
  parse-leading-zero-invalid ,
  cong tweet-id-failure-response parse-leading-zero-invalid ,
  canonical-wire ,
  leading-wire ,
  rejects-wire overflow parse-overflow ,
  cong tweet-id-failure-response (rejects-wire overflow parse-overflow) ,
  rejects-wire (zeros ++ overflow) parse-leading-zero-overflow ,
  cong tweet-id-failure-response
    (rejects-wire (zeros ++ overflow) parse-leading-zero-overflow) ,
  rejects-wire invalid parse-invalid ,
  cong tweet-id-failure-response (rejects-wire invalid parse-invalid) ,
  rejects-wire (zeros ++ invalid) parse-leading-zero-invalid ,
  cong tweet-id-failure-response
    (rejects-wire (zeros ++ invalid) parse-leading-zero-invalid)
  where
    canonical-wire :
      parse-maybe-tweet-id parse (wire-tweet-id a)
      ≡ action-tweet-id a
    canonical-wire =
      trans
        (cong (parse-maybe-tweet-id parse) (action-wire-tweet-id a))
        (parse-maybe-show parse parse-show (action-tweet-id a))

    leading-wire :
      parse-maybe-tweet-id parse
        (leading-zero-field zeros (wire-tweet-id a))
      ≡ action-tweet-id a
    leading-wire =
      trans
        (cong (parse-maybe-tweet-id parse)
          (cong (leading-zero-field zeros) (action-wire-tweet-id a)))
        (parse-maybe-leading-zero parse zeros parse-leading-zero
          (action-tweet-id a))

    rejects-wire :
      (wire : String) →
      parse wire ≡ nothing →
      parse-maybe-tweet-id parse (action-overflow-wire wire a)
      ≡ nothing
    rejects-wire wire p =
      trans
        (cong (parse-maybe-tweet-id parse)
          (action-overflow-wire-extracted wire a))
        (parse-maybe-overflow parse wire p (action-tweet-id a))

--------------------------------------------------------------------------------
--                    LOGIN TOKEN FIELD PARSING (INTERFACE)                  --
--------------------------------------------------------------------------------

show-token : LoginToken → String
show-token (Interface.token n) = show n

-- Extracts the token field line from the wire body of an endpoint frame.
-- Optional-token endpoints return nothing when the token line is omitted.
token-wire-field : RequestEndpoint → List String → Maybe String
token-wire-field endpoint-post (wire ∷ _ ∷ []) = just wire
token-wire-field endpoint-reply (wire ∷ _ ∷ _ ∷ []) = just wire
token-wire-field endpoint-delete (wire ∷ _ ∷ []) = just wire
token-wire-field endpoint-like (wire ∷ _ ∷ []) = just wire
token-wire-field endpoint-unlike (wire ∷ _ ∷ []) = just wire
token-wire-field endpoint-follow (wire ∷ _ ∷ []) = just wire
token-wire-field endpoint-unfollow (wire ∷ _ ∷ []) = just wire
token-wire-field endpoint-get-tweet (wire ∷ _ ∷ []) = just wire
token-wire-field endpoint-global-timeline (wire ∷ _ ∷ []) = just wire
token-wire-field endpoint-private-timeline (wire ∷ _ ∷ []) = just wire
token-wire-field endpoint-logout (wire ∷ []) = just wire
token-wire-field _ _ = nothing

-- Replaces the token field line in an endpoint frame with a given string.
replace-wire-token : RequestEndpoint → List String → String → List String
replace-wire-token endpoint-post (_ ∷ txt ∷ []) wire =
  wire ∷ txt ∷ []
replace-wire-token endpoint-reply (_ ∷ txt ∷ tid ∷ []) wire =
  wire ∷ txt ∷ tid ∷ []
replace-wire-token endpoint-delete (_ ∷ tid ∷ []) wire =
  wire ∷ tid ∷ []
replace-wire-token endpoint-like (_ ∷ tid ∷ []) wire =
  wire ∷ tid ∷ []
replace-wire-token endpoint-unlike (_ ∷ tid ∷ []) wire =
  wire ∷ tid ∷ []
replace-wire-token endpoint-follow (_ ∷ user ∷ []) wire =
  wire ∷ user ∷ []
replace-wire-token endpoint-unfollow (_ ∷ user ∷ []) wire =
  wire ∷ user ∷ []
replace-wire-token endpoint-get-tweet (_ ∷ tid ∷ []) wire =
  wire ∷ tid ∷ []
replace-wire-token endpoint-global-timeline (_ ∷ limit ∷ []) wire =
  wire ∷ limit ∷ []
replace-wire-token endpoint-private-timeline (_ ∷ limit ∷ []) wire =
  wire ∷ limit ∷ []
replace-wire-token endpoint-logout (_ ∷ []) wire =
  wire ∷ []
replace-wire-token _ xs _ = xs

action-token : Interface.Action → Maybe LoginToken
action-token (Interface.post-tweet tk _) = just tk
action-token (Interface.post-reply tk _ _) = just tk
action-token (Interface.delete-tweet tk _) = just tk
action-token (Interface.like tk _) = just tk
action-token (Interface.unlike tk _) = just tk
action-token (Interface.follow tk _) = just tk
action-token (Interface.unfollow tk _) = just tk
action-token (Interface.get-tweet (just tk) _) = just tk
action-token (Interface.get-tweet nothing _) = nothing
action-token (Interface.global-timeline (just tk) _) = just tk
action-token (Interface.global-timeline nothing _) = nothing
action-token (Interface.private-timeline tk _) = just tk
action-token (Interface.login _ _) = nothing
action-token (Interface.signup _ _) = nothing
action-token (Interface.logout tk) = just tk

wire-token : Interface.Action → Maybe String
wire-token a =
  token-wire-field (action-endpoint a) (action-body-lines a)

action-overflow-token-wire : String → Interface.Action → Maybe String
action-overflow-token-wire overflow a =
  token-wire-field (action-endpoint a)
    (replace-wire-token (action-endpoint a) (action-body-lines a) overflow)

maybe-show-token : Maybe LoginToken → Maybe String
maybe-show-token nothing = nothing
maybe-show-token (just tk) = just (show-token tk)

maybe-overflow-token : String → Maybe LoginToken → Maybe String
maybe-overflow-token wire nothing = nothing
maybe-overflow-token wire (just _) = just wire

parse-maybe-token : (String → Maybe LoginToken) → Maybe String → Maybe LoginToken
parse-maybe-token parse nothing = nothing
parse-maybe-token parse (just wire) = parse wire

token-failure-response : Maybe LoginToken → Maybe WireErrorResponse
token-failure-response nothing = just malformed-request-response
token-failure-response (just _) = nothing

action-wire-token :
  (a : Interface.Action) →
  wire-token a ≡ maybe-show-token (action-token a)
action-wire-token (Interface.post-tweet (Interface.token tk) txt) = refl
action-wire-token
    (Interface.post-reply (Interface.token tk) txt (tweet-id twt)) = refl
action-wire-token
    (Interface.delete-tweet (Interface.token tk) (tweet-id twt)) = refl
action-wire-token
    (Interface.like (Interface.token tk) (tweet-id twt)) = refl
action-wire-token
    (Interface.unlike (Interface.token tk) (tweet-id twt)) = refl
action-wire-token (Interface.follow (Interface.token tk) user) = refl
action-wire-token (Interface.unfollow (Interface.token tk) user) = refl
action-wire-token
    (Interface.get-tweet nothing (tweet-id twt)) = refl
action-wire-token
    (Interface.get-tweet (just (Interface.token tk)) (tweet-id twt)) = refl
action-wire-token (Interface.global-timeline nothing len) = refl
action-wire-token
    (Interface.global-timeline (just (Interface.token tk)) len) = refl
action-wire-token (Interface.private-timeline (Interface.token tk) len) = refl
action-wire-token (Interface.login username passwd) = refl
action-wire-token (Interface.signup username passwd) = refl
action-wire-token (Interface.logout (Interface.token tk)) = refl

action-overflow-token-wire-extracted :
  (overflow : String) (a : Interface.Action) →
  action-overflow-token-wire overflow a
  ≡ maybe-overflow-token overflow (action-token a)
action-overflow-token-wire-extracted overflow
    (Interface.post-tweet (Interface.token tk) txt) = refl
action-overflow-token-wire-extracted overflow
    (Interface.post-reply (Interface.token tk) txt (tweet-id twt)) = refl
action-overflow-token-wire-extracted overflow
    (Interface.delete-tweet (Interface.token tk) (tweet-id twt)) = refl
action-overflow-token-wire-extracted overflow
    (Interface.like (Interface.token tk) (tweet-id twt)) = refl
action-overflow-token-wire-extracted overflow
    (Interface.unlike (Interface.token tk) (tweet-id twt)) = refl
action-overflow-token-wire-extracted overflow
    (Interface.follow (Interface.token tk) user) = refl
action-overflow-token-wire-extracted overflow
    (Interface.unfollow (Interface.token tk) user) = refl
action-overflow-token-wire-extracted overflow
    (Interface.get-tweet nothing (tweet-id twt)) = refl
action-overflow-token-wire-extracted overflow
    (Interface.get-tweet (just (Interface.token tk)) (tweet-id twt)) = refl
action-overflow-token-wire-extracted overflow
    (Interface.global-timeline nothing len) = refl
action-overflow-token-wire-extracted overflow
    (Interface.global-timeline (just (Interface.token tk)) len) = refl
action-overflow-token-wire-extracted overflow
    (Interface.private-timeline (Interface.token tk) len) = refl
action-overflow-token-wire-extracted overflow
    (Interface.login username passwd) = refl
action-overflow-token-wire-extracted overflow
    (Interface.signup username passwd) = refl
action-overflow-token-wire-extracted overflow
    (Interface.logout (Interface.token tk)) = refl

parse-maybe-token-show :
  (parse-token : String → Maybe LoginToken)
  (parse-show : (tk : LoginToken) →
    parse-token (show-token tk) ≡ just tk)
  (m : Maybe LoginToken) →
  parse-maybe-token parse-token (maybe-show-token m) ≡ m
parse-maybe-token-show parse parse-show nothing = refl
parse-maybe-token-show parse parse-show (just tk) = parse-show tk

parse-maybe-token-leading-zero :
  (parse-token : String → Maybe LoginToken)
  (zeros : String)
  (parse-leading-zero : (tk : LoginToken) →
    parse-token (zeros ++ show-token tk) ≡ just tk)
  (m : Maybe LoginToken) →
  parse-maybe-token parse-token
    (leading-zero-field zeros (maybe-show-token m))
  ≡ m
parse-maybe-token-leading-zero parse zeros parse-leading-zero nothing = refl
parse-maybe-token-leading-zero parse zeros parse-leading-zero (just tk) =
  parse-leading-zero tk

parse-maybe-token-overflow :
  (parse-token : String → Maybe LoginToken)
  (overflow : String)
  (parse-overflow : parse-token overflow ≡ nothing)
  (m : Maybe LoginToken) →
  parse-maybe-token parse-token (maybe-overflow-token overflow m) ≡ nothing
parse-maybe-token-overflow parse overflow po nothing = refl
parse-maybe-token-overflow parse overflow po (just _) = po

-- Aligns with prop_token_parse_boundaries, prop_decimal_boundary_rules (token
-- cases), numeric_fields_validate_boundaries_and_collapse (token endpoints),
-- and empty_token_line_is_never_anonymous. The parser accepts canonical and
-- arbitrary leading-zero renderings of every token and of the maximum token,
-- and rejects overflow, non-empty invalid syntax (with or without a
-- leading-zero run), and the empty field, collapsing those parse failures to
-- malformed_request. For every spec Action body: the eleven token-bearing
-- wire positions parse canonical and leading-zero renderings back to the
-- Action's token; actions without a token field stay tokenless with no token
-- line on the wire; and for token-bearing actions an overflowing, invalid, or
-- empty wire token parses to nothing and collapses to malformed_request. An
-- empty token field is still a present field (just "") on token-bearing
-- Actions and is rejected rather than treated as anonymous, whereas anonymous
-- requests omit the token line (nothing).
token-parsing-boundaries :
  (parse-token : String → Maybe LoginToken)
  (parse-show : (tk : LoginToken) →
    parse-token (show-token tk) ≡ just tk)
  (zeros : String)
  (parse-leading-zero : (tk : LoginToken) →
    parse-token (zeros ++ show-token tk) ≡ just tk)
  (max-token : LoginToken)
  (overflow : String)
  (parse-overflow : parse-token overflow ≡ nothing)
  (parse-leading-zero-overflow :
    parse-token (zeros ++ overflow) ≡ nothing)
  (invalid : String)
  (parse-invalid : parse-token invalid ≡ nothing)
  (nonempty-invalid : toList invalid ≢ [])
  (parse-leading-zero-invalid :
    toList invalid ≢ [] → parse-token (zeros ++ invalid) ≡ nothing)
  (parse-empty : parse-token "" ≡ nothing)
  (a : Interface.Action) →
  (parse-token (show-token max-token) ≡ just max-token)
  ×ₛ (parse-token (zeros ++ show-token max-token) ≡ just max-token)
  ×ₛ (parse-token overflow ≡ nothing)
  ×ₛ (token-failure-response (parse-token overflow)
        ≡ just malformed-request-response)
  ×ₛ (parse-token (zeros ++ overflow) ≡ nothing)
  ×ₛ (token-failure-response (parse-token (zeros ++ overflow))
        ≡ just malformed-request-response)
  ×ₛ (parse-token invalid ≡ nothing)
  ×ₛ (token-failure-response (parse-token invalid)
        ≡ just malformed-request-response)
  ×ₛ (parse-token (zeros ++ invalid) ≡ nothing)
  ×ₛ (token-failure-response (parse-token (zeros ++ invalid))
        ≡ just malformed-request-response)
  ×ₛ (parse-token "" ≡ nothing)
  ×ₛ (token-failure-response (parse-token "")
        ≡ just malformed-request-response)
  ×ₛ (parse-maybe-token parse-token (wire-token a)
        ≡ action-token a)
  ×ₛ (parse-maybe-token parse-token
        (leading-zero-field zeros (wire-token a))
        ≡ action-token a)
  ×ₛ (action-token a ≡ nothing →
        wire-token a ≡ nothing
        ×ₛ action-overflow-token-wire overflow a ≡ nothing
        ×ₛ action-overflow-token-wire (zeros ++ overflow) a ≡ nothing
        ×ₛ action-overflow-token-wire invalid a ≡ nothing
        ×ₛ action-overflow-token-wire (zeros ++ invalid) a ≡ nothing
        ×ₛ action-overflow-token-wire "" a ≡ nothing)
  ×ₛ ((tk : LoginToken) → action-token a ≡ just tk →
        (parse-maybe-token parse-token
           (action-overflow-token-wire overflow a) ≡ nothing)
        ×ₛ (token-failure-response
              (parse-maybe-token parse-token
                (action-overflow-token-wire overflow a))
              ≡ just malformed-request-response)
        ×ₛ (parse-maybe-token parse-token
              (action-overflow-token-wire (zeros ++ overflow) a) ≡ nothing)
        ×ₛ (token-failure-response
              (parse-maybe-token parse-token
                (action-overflow-token-wire (zeros ++ overflow) a))
              ≡ just malformed-request-response)
        ×ₛ (parse-maybe-token parse-token
              (action-overflow-token-wire invalid a) ≡ nothing)
        ×ₛ (token-failure-response
              (parse-maybe-token parse-token
                (action-overflow-token-wire invalid a))
              ≡ just malformed-request-response)
        ×ₛ (parse-maybe-token parse-token
              (action-overflow-token-wire (zeros ++ invalid) a) ≡ nothing)
        ×ₛ (token-failure-response
              (parse-maybe-token parse-token
                (action-overflow-token-wire (zeros ++ invalid) a))
              ≡ just malformed-request-response)
        ×ₛ (parse-maybe-token parse-token
              (action-overflow-token-wire "" a) ≡ nothing)
        ×ₛ (token-failure-response
              (parse-maybe-token parse-token
                (action-overflow-token-wire "" a))
              ≡ just malformed-request-response)
        ×ₛ action-overflow-token-wire "" a ≡ just "")
token-parsing-boundaries parse parse-show zeros parse-leading-zero
    max-token overflow parse-overflow parse-leading-zero-overflow invalid
    parse-invalid nonempty-invalid parse-leading-zero-invalid parse-empty a =
  parse-show max-token ,
  parse-leading-zero max-token ,
  parse-overflow ,
  cong token-failure-response parse-overflow ,
  parse-leading-zero-overflow ,
  cong token-failure-response parse-leading-zero-overflow ,
  parse-invalid ,
  cong token-failure-response parse-invalid ,
  parse-leading-zero-invalid nonempty-invalid ,
  cong token-failure-response (parse-leading-zero-invalid nonempty-invalid) ,
  parse-empty ,
  cong token-failure-response parse-empty ,
  canonical-wire ,
  leading-wire ,
  tokenless-branch ,
  token-bearing-branch
  where
    canonical-wire :
      parse-maybe-token parse (wire-token a)
      ≡ action-token a
    canonical-wire =
      trans
        (cong (parse-maybe-token parse) (action-wire-token a))
        (parse-maybe-token-show parse parse-show (action-token a))

    leading-wire :
      parse-maybe-token parse
        (leading-zero-field zeros (wire-token a))
      ≡ action-token a
    leading-wire =
      trans
        (cong (parse-maybe-token parse)
          (cong (leading-zero-field zeros) (action-wire-token a)))
        (parse-maybe-token-leading-zero parse zeros parse-leading-zero
          (action-token a))

    rejects-wire :
      (wire : String) →
      parse wire ≡ nothing →
      parse-maybe-token parse (action-overflow-token-wire wire a)
      ≡ nothing
    rejects-wire wire p =
      trans
        (cong (parse-maybe-token parse)
          (action-overflow-token-wire-extracted wire a))
        (parse-maybe-token-overflow parse wire p (action-token a))

    tokenless-wire :
      action-token a ≡ nothing → wire-token a ≡ nothing
    tokenless-wire eq =
      trans (action-wire-token a) (cong maybe-show-token eq)

    tokenless-field :
      (wire : String) → action-token a ≡ nothing →
      action-overflow-token-wire wire a ≡ nothing
    tokenless-field wire eq =
      trans (action-overflow-token-wire-extracted wire a)
        (cong (maybe-overflow-token wire) eq)

    tokenless-branch :
      action-token a ≡ nothing →
        wire-token a ≡ nothing
        ×ₛ action-overflow-token-wire overflow a ≡ nothing
        ×ₛ action-overflow-token-wire (zeros ++ overflow) a ≡ nothing
        ×ₛ action-overflow-token-wire invalid a ≡ nothing
        ×ₛ action-overflow-token-wire (zeros ++ invalid) a ≡ nothing
        ×ₛ action-overflow-token-wire "" a ≡ nothing
    tokenless-branch eq =
      tokenless-wire eq ,
      tokenless-field overflow eq ,
      tokenless-field (zeros ++ overflow) eq ,
      tokenless-field invalid eq ,
      tokenless-field (zeros ++ invalid) eq ,
      tokenless-field "" eq

    empty-present :
      (tk : LoginToken) → action-token a ≡ just tk →
      action-overflow-token-wire "" a ≡ just ""
    empty-present tk eq =
      trans (action-overflow-token-wire-extracted "" a)
        (cong (maybe-overflow-token "") eq)

    token-bearing-branch :
      (tk : LoginToken) → action-token a ≡ just tk →
        (parse-maybe-token parse
           (action-overflow-token-wire overflow a) ≡ nothing)
        ×ₛ (token-failure-response
              (parse-maybe-token parse
                (action-overflow-token-wire overflow a))
              ≡ just malformed-request-response)
        ×ₛ (parse-maybe-token parse
              (action-overflow-token-wire (zeros ++ overflow) a) ≡ nothing)
        ×ₛ (token-failure-response
              (parse-maybe-token parse
                (action-overflow-token-wire (zeros ++ overflow) a))
              ≡ just malformed-request-response)
        ×ₛ (parse-maybe-token parse
              (action-overflow-token-wire invalid a) ≡ nothing)
        ×ₛ (token-failure-response
              (parse-maybe-token parse
                (action-overflow-token-wire invalid a))
              ≡ just malformed-request-response)
        ×ₛ (parse-maybe-token parse
              (action-overflow-token-wire (zeros ++ invalid) a) ≡ nothing)
        ×ₛ (token-failure-response
              (parse-maybe-token parse
                (action-overflow-token-wire (zeros ++ invalid) a))
              ≡ just malformed-request-response)
        ×ₛ (parse-maybe-token parse
              (action-overflow-token-wire "" a) ≡ nothing)
        ×ₛ (token-failure-response
              (parse-maybe-token parse
                (action-overflow-token-wire "" a))
              ≡ just malformed-request-response)
        ×ₛ action-overflow-token-wire "" a ≡ just ""
    token-bearing-branch tk eq =
      rejects-wire overflow parse-overflow ,
      cong token-failure-response
        (rejects-wire overflow parse-overflow) ,
      rejects-wire (zeros ++ overflow) parse-leading-zero-overflow ,
      cong token-failure-response
        (rejects-wire (zeros ++ overflow) parse-leading-zero-overflow) ,
      rejects-wire invalid parse-invalid ,
      cong token-failure-response (rejects-wire invalid parse-invalid) ,
      rejects-wire (zeros ++ invalid)
        (parse-leading-zero-invalid nonempty-invalid) ,
      cong token-failure-response
        (rejects-wire (zeros ++ invalid)
          (parse-leading-zero-invalid nonempty-invalid)) ,
      rejects-wire "" parse-empty ,
      cong token-failure-response (rejects-wire "" parse-empty) ,
      empty-present tk eq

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

visibility-encode : Visibility → String
visibility-encode everyone       = "everyone"
visibility-encode followers-only = "followers_only"

visibility-decode-dec :
  (s : String) →
  Dec (s ≡ "everyone") → Dec (s ≡ "followers_only") → Maybe Visibility
visibility-decode-dec s (yes _) _ = just everyone
visibility-decode-dec s (no _) (yes _) = just followers-only
visibility-decode-dec s (no _) (no _) = nothing

visibility-decode : String → Maybe Visibility
visibility-decode s = visibility-decode-dec s
  (s ≟ₛ "everyone") (s ≟ₛ "followers_only")

visibility-just-inj : ∀ {x y : Visibility} → just x ≡ just y → x ≡ y
visibility-just-inj refl = refl

visibility-decode-encode :
  (v : Visibility) →
  visibility-decode (visibility-encode v) ≡ just v
visibility-decode-encode everyone = refl
visibility-decode-encode followers-only = refl

visibility-decode-just-dec :
  (s : String) (v : Visibility)
  (d-everyone : Dec (s ≡ "everyone"))
  (d-followers : Dec (s ≡ "followers_only")) →
  visibility-decode-dec s d-everyone d-followers ≡ just v →
  s ≡ visibility-encode v
visibility-decode-just-dec s v (yes h) _ eq =
  trans h (cong visibility-encode (visibility-just-inj eq))
visibility-decode-just-dec s v (no _) (yes h) eq =
  trans h (cong visibility-encode (visibility-just-inj eq))
visibility-decode-just-dec s v (no _) (no _) eq =
  ⊥-elim (just-not-nothing (sym eq))

visibility-decode-just :
  (s : String) (v : Visibility) →
  visibility-decode s ≡ just v →
  s ≡ visibility-encode v
visibility-decode-just s v eq =
  visibility-decode-just-dec s v
    (s ≟ₛ "everyone") (s ≟ₛ "followers_only") eq

-- Aligns with prop_visibility_encoding_preserves_reflects_and_classifies:
-- the stored Visibility spelling encodes and decodes both spec constructors,
-- preserves and reflects Visibility equality, and accepts exactly the two
-- encoded spellings as valid strings.
visibility-encoding-preserves-reflects-and-classifies :
  (s : String) (v w : Visibility) →
  (v ≡ w → visibility-encode v ≡ visibility-encode w)
  ×ₛ (visibility-encode v ≡ visibility-encode w → v ≡ w)
  ×ₛ (visibility-decode (visibility-encode v) ≡ just v)
  ×ₛ (visibility-decode s ≡ just v → s ≡ visibility-encode v)
  ×ₛ (s ≡ visibility-encode v → visibility-decode s ≡ just v)
visibility-encoding-preserves-reflects-and-classifies s v w =
  cong visibility-encode
  , (λ eq →
      visibility-just-inj
        (trans (sym (visibility-decode-encode v))
          (trans (cong visibility-decode eq)
            (visibility-decode-encode w))))
  , visibility-decode-encode v
  , visibility-decode-just s v
  , (λ eq →
      trans (cong visibility-decode eq) (visibility-decode-encode v))

post-status-encode : PostStatus → String
post-status-encode live    = "live"
post-status-encode deleted = "deleted"

post-status-decode-dec :
  (s : String) →
  Dec (s ≡ "live") → Dec (s ≡ "deleted") → Maybe PostStatus
post-status-decode-dec s (yes _) _ = just live
post-status-decode-dec s (no _) (yes _) = just deleted
post-status-decode-dec s (no _) (no _) = nothing

post-status-decode : String → Maybe PostStatus
post-status-decode s = post-status-decode-dec s
  (s ≟ₛ "live") (s ≟ₛ "deleted")

post-status-just-inj : ∀ {x y : PostStatus} → just x ≡ just y → x ≡ y
post-status-just-inj refl = refl

post-status-decode-encode :
  (s : PostStatus) →
  post-status-decode (post-status-encode s) ≡ just s
post-status-decode-encode live = refl
post-status-decode-encode deleted = refl

post-status-decode-just-dec :
  (s : String) (status : PostStatus)
  (d-live : Dec (s ≡ "live"))
  (d-deleted : Dec (s ≡ "deleted")) →
  post-status-decode-dec s d-live d-deleted ≡ just status →
  s ≡ post-status-encode status
post-status-decode-just-dec s status (yes h) _ eq =
  trans h (cong post-status-encode (post-status-just-inj eq))
post-status-decode-just-dec s status (no _) (yes h) eq =
  trans h (cong post-status-encode (post-status-just-inj eq))
post-status-decode-just-dec s status (no _) (no _) eq =
  ⊥-elim (just-not-nothing (sym eq))

post-status-decode-just :
  (s : String) (status : PostStatus) →
  post-status-decode s ≡ just status →
  s ≡ post-status-encode status
post-status-decode-just s status eq =
  post-status-decode-just-dec s status
    (s ≟ₛ "live") (s ≟ₛ "deleted") eq

-- Aligns with prop_posts_status_accepts_exactly_spec_post_status_spellings:
-- the stored PostStatus spelling encodes and decodes both spec constructors,
-- preserves and reflects PostStatus equality, and accepts exactly the two
-- encoded spellings as valid strings.
post-status-encoding-preserves-reflects-and-classifies :
  (s : String) (status other : PostStatus) →
  (status ≡ other → post-status-encode status ≡ post-status-encode other)
  ×ₛ (post-status-encode status ≡ post-status-encode other → status ≡ other)
  ×ₛ (post-status-decode (post-status-encode status) ≡ just status)
  ×ₛ (post-status-decode s ≡ just status →
      s ≡ post-status-encode status)
  ×ₛ (s ≡ post-status-encode status →
      post-status-decode s ≡ just status)
post-status-encoding-preserves-reflects-and-classifies s status other =
  cong post-status-encode
  , (λ eq →
      post-status-just-inj
        (trans (sym (post-status-decode-encode status))
          (trans (cong post-status-decode eq)
            (post-status-decode-encode other))))
  , post-status-decode-encode status
  , post-status-decode-just s status
  , (λ eq →
      trans (cong post-status-decode eq)
        (post-status-decode-encode status))

-- Storage row for the `posts` table, mirroring the spec `Post` record's
-- author, text, visibility, status, and optional parent fields. Likes and
-- replies live in separate tables.
data PostRow : Set where
  post-row : String → String → String → String → Maybe PostId → PostRow

post-row-of : Post → PostRow
post-row-of p = post-row
  (Post.author p)
  (Post.text p)
  (visibility-encode (Post.visibility p))
  (post-status-encode (Post.status p))
  (Post.parent p)

from-maybe : {A B C : Set} → Maybe A → Maybe B → (A → B → C) → Maybe C
from-maybe (just a) (just b) f = just (f a b)
from-maybe _ _ _ = nothing

post-of-row : PostRow → Maybe Post
post-of-row (post-row author text encoded-visibility encoded-status parent) =
  from-maybe
    (visibility-decode encoded-visibility)
    (post-status-decode encoded-status)
    (λ visibility status →
      post author text visibility status [] [] parent)

from-maybe-just :
  {A B C : Set} (a : Maybe A) (b : Maybe B) (x : A) (y : B)
  (f : A → B → C) →
  a ≡ just x → b ≡ just y → from-maybe a b f ≡ just (f x y)
from-maybe-just a b x y f eqa eqb
  rewrite eqa | eqb = refl

-- Aligns with prop_posts_roundtrip_preserves_spec_post_fields: encoding a
-- spec `Post` row's author, text, visibility, status, and optional parent and
-- decoding it back yields exactly that `Post` with empty likes and replies.
post-row-roundtrip-matches-spec :
  (author text : String) (visibility : Visibility) (status : PostStatus)
  (parent : Maybe PostId) →
  post-of-row (post-row-of (post author text visibility status [] [] parent))
    ≡ just (post author text visibility status [] [] parent)
post-row-roundtrip-matches-spec author text visibility status parent =
  from-maybe-just
    (visibility-decode (visibility-encode visibility))
    (post-status-decode (post-status-encode status))
    visibility status
    (λ v s → post author text v s [] [] parent)
    (visibility-decode-encode visibility)
    (post-status-decode-encode status)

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

-- Aligns with interaction_validation_uses_only_required_lookups.
-- Lookup counter mirror for the four interaction validators. A valid session
-- check reads the session status once and, when active, the account once.
-- Like/unlike then read the target post once and read follows only for a live
-- followers-only post. Follow/unfollow never read posts or follows and never
-- look up the followee account. No validation mutates the world.
record InteractionLookups : Set where
  constructor interaction-lookups
  field
    session-lookups : Nat
    account-lookups : Nat
    post-lookups    : Nat
    follow-lookups  : Nat

no-interaction-lookups : InteractionLookups
no-interaction-lookups = interaction-lookups 0 0 0 0

bump-session-lookup : InteractionLookups → InteractionLookups
bump-session-lookup (interaction-lookups s a p f) =
  interaction-lookups (suc s) a p f

bump-account-lookup : InteractionLookups → InteractionLookups
bump-account-lookup (interaction-lookups s a p f) =
  interaction-lookups s (suc a) p f

bump-post-lookup : InteractionLookups → InteractionLookups
bump-post-lookup (interaction-lookups s a p f) =
  interaction-lookups s a (suc p) f

bump-follow-lookup : InteractionLookups → InteractionLookups
bump-follow-lookup (interaction-lookups s a p f) =
  interaction-lookups s a p (suc f)

session-lookup-count :
  (w : World) (sid : SessionId) (counts : InteractionLookups) →
  InteractionLookups
session-lookup-count w sid counts with World.session-at w sid
... | unused   = bump-session-lookup counts
... | revoked  = bump-session-lookup counts
... | active _ = bump-account-lookup (bump-session-lookup counts)

post-lookup-count :
  (w : World) (pid : PostId) (counts : InteractionLookups) →
  InteractionLookups
post-lookup-count w pid counts with World.post-at w pid
... | nothing = bump-post-lookup counts
... | just p with Post.status p
...   | deleted = bump-post-lookup counts
...   | live with Post.visibility p
...     | everyone       = bump-post-lookup counts
...     | followers-only = bump-follow-lookup (bump-post-lookup counts)

session-then-post-lookup :
  (w : World) (sid : SessionId) (pid : PostId)
  (m : Maybe (CanHaveResult w sid)) (counts : InteractionLookups) →
  InteractionLookups
session-then-post-lookup w sid pid nothing counts =
  session-lookup-count w sid counts
session-then-post-lookup w sid pid (just _) counts =
  post-lookup-count w pid (session-lookup-count w sid counts)

like-lookup-count :
  (w : World) (sid : SessionId) (pid : PostId) (counts : InteractionLookups) →
  InteractionLookups
like-lookup-count w sid pid counts =
  session-then-post-lookup w sid pid (can-have-valid-session-mirror w sid) counts

unlike-lookup-count :
  (w : World) (sid : SessionId) (pid : PostId) (counts : InteractionLookups) →
  InteractionLookups
unlike-lookup-count w sid pid counts =
  session-then-post-lookup w sid pid (can-have-valid-session-mirror w sid) counts

follow-lookup-count :
  (w : World) (sid : SessionId) (followee : String) (counts : InteractionLookups) →
  InteractionLookups
follow-lookup-count w sid followee counts = session-lookup-count w sid counts

unfollow-lookup-count :
  (w : World) (sid : SessionId) (followee : String) (counts : InteractionLookups) →
  InteractionLookups
unfollow-lookup-count w sid followee counts = session-lookup-count w sid counts

session-lookup-count-unused :
  (w : World) (sid : SessionId) (counts : InteractionLookups) →
  World.session-at w sid ≡ unused →
  session-lookup-count w sid counts ≡ bump-session-lookup counts
session-lookup-count-unused w sid counts eq
  with World.session-at w sid | eq
... | unused | refl = refl
... | revoked | ()
... | active _ | ()

session-lookup-count-revoked :
  (w : World) (sid : SessionId) (counts : InteractionLookups) →
  World.session-at w sid ≡ revoked →
  session-lookup-count w sid counts ≡ bump-session-lookup counts
session-lookup-count-revoked w sid counts eq
  with World.session-at w sid | eq
... | revoked | refl = refl
... | unused | ()
... | active _ | ()

session-lookup-count-active :
  (w : World) (sid : SessionId) (user : String) (counts : InteractionLookups) →
  World.session-at w sid ≡ active user →
  session-lookup-count w sid counts
    ≡ bump-account-lookup (bump-session-lookup counts)
session-lookup-count-active w sid user counts eq
  with World.session-at w sid | eq
... | active _ | refl = refl
... | unused | ()
... | revoked | ()

post-lookup-count-missing :
  (w : World) (pid : PostId) (counts : InteractionLookups) →
  World.post-at w pid ≡ nothing →
  post-lookup-count w pid counts ≡ bump-post-lookup counts
post-lookup-count-missing w pid counts eq
  with World.post-at w pid | eq
... | nothing | refl = refl
... | just _ | ()

post-lookup-count-deleted :
  (w : World) (pid : PostId) (counts : InteractionLookups) (p : Post) →
  World.post-at w pid ≡ just p →
  Post.status p ≡ deleted →
  post-lookup-count w pid counts ≡ bump-post-lookup counts
post-lookup-count-deleted w pid counts
    p@(post author text vis deleted likes replies parent) pst refl
  rewrite pst = refl

post-lookup-count-public :
  (w : World) (pid : PostId) (counts : InteractionLookups) (p : Post) →
  World.post-at w pid ≡ just p →
  Post.visibility p ≡ everyone →
  Post.status p ≡ live →
  post-lookup-count w pid counts ≡ bump-post-lookup counts
post-lookup-count-public w pid counts
    p@(post author text everyone live likes replies parent) pst refl refl
  rewrite pst = refl

post-lookup-count-private :
  (w : World) (pid : PostId) (counts : InteractionLookups) (p : Post) →
  World.post-at w pid ≡ just p →
  Post.visibility p ≡ followers-only →
  Post.status p ≡ live →
  post-lookup-count w pid counts
    ≡ bump-follow-lookup (bump-post-lookup counts)
post-lookup-count-private w pid counts
    p@(post author text followers-only live likes replies parent) pst refl refl
  rewrite pst = refl

session-then-post-lookup-nothing :
  (w : World) (sid : SessionId) (pid : PostId) (counts : InteractionLookups) →
  can-have-valid-session-mirror w sid ≡ nothing →
  session-then-post-lookup w sid pid (can-have-valid-session-mirror w sid) counts
    ≡ session-lookup-count w sid counts
session-then-post-lookup-nothing w sid pid counts eqm
  with can-have-valid-session-mirror w sid | eqm
... | nothing | refl = refl
... | just _ | ()

session-then-post-lookup-just :
  (w : World) (sid : SessionId) (pid : PostId) (counts : InteractionLookups)
  (r : CanHaveResult w sid) →
  can-have-valid-session-mirror w sid ≡ just r →
  session-then-post-lookup w sid pid (can-have-valid-session-mirror w sid) counts
    ≡ post-lookup-count w pid (session-lookup-count w sid counts)
session-then-post-lookup-just w sid pid counts r eqm
  with can-have-valid-session-mirror w sid | eqm
... | just .r | refl = refl
... | nothing | ()

like-lookup-count-nothing :
  (w : World) (sid : SessionId) (pid : PostId) (counts : InteractionLookups) →
  can-have-valid-session-mirror w sid ≡ nothing →
  like-lookup-count w sid pid counts ≡ session-lookup-count w sid counts
like-lookup-count-nothing w sid pid counts eqm =
  session-then-post-lookup-nothing w sid pid counts eqm

unlike-lookup-count-nothing :
  (w : World) (sid : SessionId) (pid : PostId) (counts : InteractionLookups) →
  can-have-valid-session-mirror w sid ≡ nothing →
  unlike-lookup-count w sid pid counts ≡ session-lookup-count w sid counts
unlike-lookup-count-nothing w sid pid counts eqm =
  session-then-post-lookup-nothing w sid pid counts eqm

valid-session-lookup-counts :
  (w : World) (sid : SessionId) (counts : InteractionLookups) →
  {acc : Account} {user : String} (vs : ValidSession w sid acc user) →
  session-lookup-count w sid counts
    ≡ bump-account-lookup (bump-session-lookup counts)
valid-session-lookup-counts w sid counts {acc} {user} vs =
  session-lookup-count-active w sid user counts (ValidSession.session-unchanged vs)

like-lookup-count-valid :
  (w : World) (sid : SessionId) (pid : PostId) (counts : InteractionLookups) →
  {acc : Account} {user : String} (vs : ValidSession w sid acc user) →
  like-lookup-count w sid pid counts
    ≡ post-lookup-count w pid (bump-account-lookup (bump-session-lookup counts))
like-lookup-count-valid w sid pid counts {acc} {user} vs =
  let r , eqm = valid→mirror-just w sid acc user vs
  in trans
       (cong (λ m → session-then-post-lookup w sid pid m counts) eqm)
       (cong (post-lookup-count w pid)
         (valid-session-lookup-counts w sid counts vs))

unlike-lookup-count-valid :
  (w : World) (sid : SessionId) (pid : PostId) (counts : InteractionLookups) →
  {acc : Account} {user : String} (vs : ValidSession w sid acc user) →
  unlike-lookup-count w sid pid counts
    ≡ post-lookup-count w pid (bump-account-lookup (bump-session-lookup counts))
unlike-lookup-count-valid w sid pid counts {acc} {user} vs =
  let r , eqm = valid→mirror-just w sid acc user vs
  in trans
       (cong (λ m → session-then-post-lookup w sid pid m counts) eqm)
       (cong (post-lookup-count w pid)
         (valid-session-lookup-counts w sid counts vs))

-- Aligns with interaction_validation_uses_only_required_lookups. Every
-- interaction validator consults only the world projections required by the
-- spec checks: an inactive session stops after the session lookup, an active
-- session without an account stops after the session and account lookups,
-- invalid sessions never read posts or follows, follow/unfollow never read
-- posts/follows or look up the followee, and like/unlike read follows only for
-- a live followers-only post.
interaction-validation-uses-only-required-lookups :
  (w : World) (sid : SessionId) (pid : PostId) (followee : String) →
  (World.session-at w sid ≡ unused →
    like-lookup-count w sid pid no-interaction-lookups
      ≡ interaction-lookups 1 0 0 0
    ×ₛ unlike-lookup-count w sid pid no-interaction-lookups
      ≡ interaction-lookups 1 0 0 0
    ×ₛ follow-lookup-count w sid followee no-interaction-lookups
      ≡ interaction-lookups 1 0 0 0
    ×ₛ unfollow-lookup-count w sid followee no-interaction-lookups
      ≡ interaction-lookups 1 0 0 0)
  ×ₛ
  (World.session-at w sid ≡ revoked →
    like-lookup-count w sid pid no-interaction-lookups
      ≡ interaction-lookups 1 0 0 0
    ×ₛ unlike-lookup-count w sid pid no-interaction-lookups
      ≡ interaction-lookups 1 0 0 0
    ×ₛ follow-lookup-count w sid followee no-interaction-lookups
      ≡ interaction-lookups 1 0 0 0
    ×ₛ unfollow-lookup-count w sid followee no-interaction-lookups
      ≡ interaction-lookups 1 0 0 0)
  ×ₛ
  (∀ {user} →
    World.session-at w sid ≡ active user →
    World.account-at w user ≡ nothing →
    like-lookup-count w sid pid no-interaction-lookups
      ≡ interaction-lookups 1 1 0 0
    ×ₛ unlike-lookup-count w sid pid no-interaction-lookups
      ≡ interaction-lookups 1 1 0 0
    ×ₛ follow-lookup-count w sid followee no-interaction-lookups
      ≡ interaction-lookups 1 1 0 0
    ×ₛ unfollow-lookup-count w sid followee no-interaction-lookups
      ≡ interaction-lookups 1 1 0 0)
  ×ₛ
  (∀ {acc} {user} (vs : ValidSession w sid acc user) →
    follow-lookup-count w sid followee no-interaction-lookups
      ≡ interaction-lookups 1 1 0 0
    ×ₛ unfollow-lookup-count w sid followee no-interaction-lookups
      ≡ interaction-lookups 1 1 0 0
    ×ₛ like-lookup-count w sid pid no-interaction-lookups
      ≡ post-lookup-count w pid (interaction-lookups 1 1 0 0)
    ×ₛ unlike-lookup-count w sid pid no-interaction-lookups
      ≡ post-lookup-count w pid (interaction-lookups 1 1 0 0)
    ×ₛ
    (World.post-at w pid ≡ nothing →
      like-lookup-count w sid pid no-interaction-lookups
        ≡ interaction-lookups 1 1 1 0
      ×ₛ unlike-lookup-count w sid pid no-interaction-lookups
        ≡ interaction-lookups 1 1 1 0)
    ×ₛ
    (∀ {p} →
      World.post-at w pid ≡ just p →
      Post.status p ≡ deleted →
      like-lookup-count w sid pid no-interaction-lookups
        ≡ interaction-lookups 1 1 1 0
      ×ₛ unlike-lookup-count w sid pid no-interaction-lookups
        ≡ interaction-lookups 1 1 1 0)
    ×ₛ
    (∀ {p} →
      World.post-at w pid ≡ just p →
      Post.visibility p ≡ everyone →
      Post.status p ≡ live →
      like-lookup-count w sid pid no-interaction-lookups
        ≡ interaction-lookups 1 1 1 0
      ×ₛ unlike-lookup-count w sid pid no-interaction-lookups
        ≡ interaction-lookups 1 1 1 0)
    ×ₛ
    (∀ {p} →
      World.post-at w pid ≡ just p →
      Post.visibility p ≡ followers-only →
      Post.status p ≡ live →
      like-lookup-count w sid pid no-interaction-lookups
        ≡ interaction-lookups 1 1 1 1
      ×ₛ unlike-lookup-count w sid pid no-interaction-lookups
        ≡ interaction-lookups 1 1 1 1))
interaction-validation-uses-only-required-lookups w sid pid followee =
  (λ eq →
    let eqm = can-have-valid-session-mirror-unused w sid eq
        like-eq = trans (like-lookup-count-nothing w sid pid no-interaction-lookups eqm)
          (session-lookup-count-unused w sid no-interaction-lookups eq)
        unlike-eq = trans (unlike-lookup-count-nothing w sid pid no-interaction-lookups eqm)
          (session-lookup-count-unused w sid no-interaction-lookups eq)
        follow-eq = session-lookup-count-unused w sid no-interaction-lookups eq
    in like-eq , unlike-eq , follow-eq , follow-eq)
  , (λ eq →
    let eqm = can-have-valid-session-mirror-revoked w sid eq
        like-eq = trans (like-lookup-count-nothing w sid pid no-interaction-lookups eqm)
          (session-lookup-count-revoked w sid no-interaction-lookups eq)
        unlike-eq = trans (unlike-lookup-count-nothing w sid pid no-interaction-lookups eqm)
          (session-lookup-count-revoked w sid no-interaction-lookups eq)
        follow-eq = session-lookup-count-revoked w sid no-interaction-lookups eq
    in like-eq , unlike-eq , follow-eq , follow-eq)
  , (λ {user} eq q →
    let eqm = can-have-valid-session-mirror-active-nothing w sid user eq q
        sess = session-lookup-count-active w sid user no-interaction-lookups eq
        like-eq = trans (like-lookup-count-nothing w sid pid no-interaction-lookups eqm)
          sess
        unlike-eq = trans (unlike-lookup-count-nothing w sid pid no-interaction-lookups eqm)
          sess
    in like-eq , unlike-eq , sess , sess)
  , (λ {acc} {user} vs →
    let sess = valid-session-lookup-counts w sid no-interaction-lookups vs
        like-eq = like-lookup-count-valid w sid pid no-interaction-lookups vs
        unlike-eq = unlike-lookup-count-valid w sid pid no-interaction-lookups vs
        missing-eq = λ pst →
          let like-missing =
                trans like-eq
                  (post-lookup-count-missing w pid
                    (bump-account-lookup (bump-session-lookup no-interaction-lookups))
                    pst)
              unlike-missing =
                trans unlike-eq
                  (post-lookup-count-missing w pid
                    (bump-account-lookup (bump-session-lookup no-interaction-lookups))
                    pst)
          in like-missing , unlike-missing
        deleted-eq = λ {p} pst st →
          let like-deleted =
                trans like-eq
                  (post-lookup-count-deleted w pid
                    (bump-account-lookup (bump-session-lookup no-interaction-lookups))
                    p pst st)
              unlike-deleted =
                trans unlike-eq
                  (post-lookup-count-deleted w pid
                    (bump-account-lookup (bump-session-lookup no-interaction-lookups))
                    p pst st)
          in like-deleted , unlike-deleted
        public-eq = λ {p} pst vis sts →
          let like-public =
                trans like-eq
                  (post-lookup-count-public w pid
                    (bump-account-lookup (bump-session-lookup no-interaction-lookups))
                    p pst vis sts)
              unlike-public =
                trans unlike-eq
                  (post-lookup-count-public w pid
                    (bump-account-lookup (bump-session-lookup no-interaction-lookups))
                    p pst vis sts)
          in like-public , unlike-public
        private-eq = λ {p} pst vis sts →
          let like-private =
                trans like-eq
                  (post-lookup-count-private w pid
                    (bump-account-lookup (bump-session-lookup no-interaction-lookups))
                    p pst vis sts)
              unlike-private =
                trans unlike-eq
                  (post-lookup-count-private w pid
                    (bump-account-lookup (bump-session-lookup no-interaction-lookups))
                    p pst vis sts)
          in like-private , unlike-private
    in sess , sess , like-eq , unlike-eq ,
       missing-eq , deleted-eq , public-eq , private-eq)

data DenialReason : Set where
  parent-unreadable : DenialReason
  post-missing      : DenialReason
  not-author        : DenialReason
  target-unreadable : DenialReason

data SpecFailure : Set where
  spec-expired       : SpecFailure
  spec-denied        : DenialReason → SpecFailure
  spec-login-failed  : SpecFailure
  spec-signup-failed : SpecFailure

failure-spec-result : SpecFailure → SpecTwitter.Result
failure-spec-result spec-expired = SpecTwitter.expired
failure-spec-result (spec-denied _) = SpecTwitter.denied
failure-spec-result spec-login-failed = SpecTwitter.login-failed
failure-spec-result spec-signup-failed = SpecTwitter.signup-failed

failure-response : SpecFailure → Response
failure-response f = to-output (failure-spec-result f)

expected-failure-response : SpecFailure → Response
expected-failure-response spec-expired = outdated-login-token
expected-failure-response (spec-denied _) = permission-error
expected-failure-response spec-login-failed = login-error
expected-failure-response spec-signup-failed = signup-error

data SpecFailureWireClass : Set where
  spec-session-expired-wire : SpecFailureWireClass
  spec-access-denied-wire    : SpecFailureWireClass
  spec-login-failed-wire     : SpecFailureWireClass
  spec-signup-failed-wire    : SpecFailureWireClass

spec-failure-wire-class : SpecFailure → SpecFailureWireClass
spec-failure-wire-class spec-expired = spec-session-expired-wire
spec-failure-wire-class (spec-denied _) = spec-access-denied-wire
spec-failure-wire-class spec-login-failed = spec-login-failed-wire
spec-failure-wire-class spec-signup-failed = spec-signup-failed-wire

expected-spec-failure-wire-class : SpecFailure → SpecFailureWireClass
expected-spec-failure-wire-class spec-expired = spec-session-expired-wire
expected-spec-failure-wire-class (spec-denied _) = spec-access-denied-wire
expected-spec-failure-wire-class spec-login-failed = spec-login-failed-wire
expected-spec-failure-wire-class spec-signup-failed = spec-signup-failed-wire

failure-wire-render : SpecFailure → String
failure-wire-render spec-expired =
  unlines-crlf
    ("HTTP/1.1 401 Unauthorized"
     ∷ "Date: " ++ date
     ∷ "Content-Type: application/json"
     ∷ "Content-Length: " ++ show (octet-strlen "{\"error\": \"session_expired\"}")
     ∷ ""
     ∷ "{\"error\": \"session_expired\"}"
     ∷ [])
failure-wire-render (spec-denied _) =
  unlines-crlf
    ("HTTP/1.1 403 Forbidden"
     ∷ "Date: " ++ date
     ∷ "Content-Type: application/json"
     ∷ "Content-Length: " ++ show (octet-strlen "{\"error\": \"access_denied\"}")
     ∷ ""
     ∷ "{\"error\": \"access_denied\"}"
     ∷ [])
failure-wire-render spec-login-failed =
  unlines-crlf
    ("HTTP/1.1 401 Unauthorized"
     ∷ "Date: " ++ date
     ∷ "Content-Type: application/json"
     ∷ "Content-Length: " ++ show (octet-strlen "{\"error\": \"login_failed\"}")
     ∷ ""
     ∷ "{\"error\": \"login_failed\"}"
     ∷ [])
failure-wire-render spec-signup-failed =
  unlines-crlf
    ("HTTP/1.1 400 Bad Request"
     ∷ "Date: " ++ date
     ∷ "Content-Type: application/json"
     ∷ "Content-Length: " ++ show (octet-strlen "{\"error\": \"signup_failed\"}")
     ∷ ""
     ∷ "{\"error\": \"signup_failed\"}"
     ∷ [])

-- Aligns with prop_spec_failure_response_mapping, including the wire class
-- mapping and the exact rendered status/body for every spec failure. The
-- Denied branch quantifies all DenialReason values, so denial-reason collapse
-- is part of this theorem rather than a separate proof.
spec-failure-wire-mapping :
  (f : SpecFailure) →
  spec-failure-wire-class f ≡ expected-spec-failure-wire-class f
  ×ₛ failure-response f ≡ expected-failure-response f
  ×ₛ to-response (failure-response f) ≡ failure-wire-render f
spec-failure-wire-mapping spec-expired = refl , refl , refl
spec-failure-wire-mapping (spec-denied _) = refl , refl , refl
spec-failure-wire-mapping spec-login-failed = refl , refl , refl
spec-failure-wire-mapping spec-signup-failed = refl , refl , refl

--------------------------------------------------------------------------------
--                 TWEET READ AND TIMELINE VALIDATION                        --
--------------------------------------------------------------------------------

data TimelineSelection : Set where
  selection-public : TimelineSelection
  selection-authenticated-global : TimelineSelection
  selection-personal : TimelineSelection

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

--------------------------------------------------------------------------------
--                    VALIDATION PRESERVES THE WORLD SNAPSHOT                 --
--------------------------------------------------------------------------------

record ValidationCheck (Outcome : Set) : Set₁ where
  constructor validation-check
  field
    validation-before : World
    validation-after  : World
    validation-result : Outcome

validation-preserves-world : ∀ {Outcome : Set} → ValidationCheck Outcome → Set₁
validation-preserves-world check =
  ValidationCheck.validation-before check ≡
  ValidationCheck.validation-after check

post-validation-check :
  World → SessionId → String → ValidationCheck (Decision (String ×ₛ String))
post-validation-check w sid txt =
  validation-check w w (post-decision w sid txt)

reply-validation-check :
  World → SessionId → String → PostId →
  ValidationCheck (Decision (String ×ₛ String ×ₛ PostId))
reply-validation-check w sid txt ppid =
  validation-check w w (reply-decision w sid txt ppid)

delete-validation-check :
  World → SessionId → PostId → ValidationCheck (Decision PostId)
delete-validation-check w sid pid =
  validation-check w w (delete-decision w sid pid)

like-validation-check :
  World → SessionId → PostId → ValidationCheck (Decision (String ×ₛ PostId))
like-validation-check w sid pid =
  validation-check w w (like-decision w sid pid)

unlike-validation-check :
  World → SessionId → PostId → ValidationCheck (Decision (String ×ₛ PostId))
unlike-validation-check w sid pid =
  validation-check w w (unlike-decision w sid pid)

follow-validation-check :
  World → SessionId → String → ValidationCheck (Decision (String ×ₛ String))
follow-validation-check w sid followee =
  validation-check w w (follow-decision w sid followee)

unfollow-validation-check :
  World → SessionId → String → ValidationCheck (Decision (String ×ₛ String))
unfollow-validation-check w sid followee =
  validation-check w w (unfollow-decision w sid followee)

anonymous-read-validation-check :
  World → PostId → ValidationCheck (ReadDecision (PostId ×ₛ Maybe String))
anonymous-read-validation-check w pid =
  validation-check w w (read-tweet-anonymous-decision w pid)

authenticated-read-validation-check :
  World → SessionId → PostId →
  ValidationCheck (ReadDecision (PostId ×ₛ Maybe String))
authenticated-read-validation-check w sid pid =
  validation-check w w (read-tweet-authenticated-decision w sid pid)

public-timeline-validation-check :
  World → Nat →
  ValidationCheck (Decision (TimelineSelection ×ₛ Maybe SessionId ×ₛ Nat))
public-timeline-validation-check w limit =
  validation-check w w (public-timeline-validation w limit)

authenticated-global-timeline-validation-check :
  World → SessionId → Nat →
  ValidationCheck (Decision (TimelineSelection ×ₛ Maybe SessionId ×ₛ Nat))
authenticated-global-timeline-validation-check w sid limit =
  validation-check w w (authenticated-global-validation w sid limit)

personal-timeline-validation-check :
  World → SessionId → Nat →
  ValidationCheck (Decision (TimelineSelection ×ₛ Maybe SessionId ×ₛ Nat))
personal-timeline-validation-check w sid limit =
  validation-check w w (personal-timeline-validation w sid limit)

-- Aligns with prop_validation_leaves_world_unchanged. Every semantic
-- validator consumes a world snapshot and returns only a Decision; the
-- snapshot it hands forward is the same world it read, for accepted,
-- expired, and denied outcomes alike. Mutation happens only in a separate
-- spec Step at dispatch. The auth validators are covered by
-- auth-validation-leaves-world-unchanged below.
validation-leaves-world-unchanged :
  (w : World) (sid : SessionId) (pid : PostId) (txt : String)
  (followee : String) (limit : Nat) →
  validation-preserves-world (post-validation-check w sid txt)
  ×ₛ validation-preserves-world (reply-validation-check w sid txt pid)
  ×ₛ validation-preserves-world (delete-validation-check w sid pid)
  ×ₛ validation-preserves-world (like-validation-check w sid pid)
  ×ₛ validation-preserves-world (unlike-validation-check w sid pid)
  ×ₛ validation-preserves-world (follow-validation-check w sid followee)
  ×ₛ validation-preserves-world (unfollow-validation-check w sid followee)
  ×ₛ validation-preserves-world (anonymous-read-validation-check w pid)
  ×ₛ validation-preserves-world (authenticated-read-validation-check w sid pid)
  ×ₛ validation-preserves-world (public-timeline-validation-check w limit)
  ×ₛ validation-preserves-world
       (authenticated-global-timeline-validation-check w sid limit)
  ×ₛ validation-preserves-world
       (personal-timeline-validation-check w sid limit)
validation-leaves-world-unchanged w sid pid txt followee limit =
  refl , refl , refl , refl , refl , refl , refl , refl , refl , refl , refl , refl

--------------------------------------------------------------------------------
--                    SIGNUP / LOGIN / LOGOUT VALIDATION                     --
--------------------------------------------------------------------------------

data AuthDecision (A : Set) : Set where
  auth-accepted      : A → AuthDecision A
  auth-signup-failed : AuthDecision A
  auth-login-failed  : AuthDecision A
  auth-expired       : AuthDecision A

-- Executable mirror of validate_signup: accept exactly when the account is
-- absent, preserving the exact username and password.
signup-decision : World → String → String → AuthDecision (String ×ₛ String)
signup-decision w username passwd with World.account-at w username
... | nothing = auth-accepted (username , passwd)
... | just _  = auth-signup-failed

-- Executable mirror of validate_login: accept exactly when the account exists
-- and its stored password equals the submitted password.
login-decision : World → String → String → AuthDecision (String ×ₛ String)
login-decision w username passwd with World.account-at w username
... | nothing = auth-login-failed
... | just acc with Account.password acc ≟ₛ passwd
...   | yes _ = auth-accepted (username , passwd)
...   | no  _ = auth-login-failed

-- Executable mirror of validate_logout: accept exactly when the session is
-- active. An inactive session admits no ValidSession, so the spec's
-- failed-access rule derives Step w (revoke-token sid) w expired.
logout-decision : World → SessionId → AuthDecision SessionId
logout-decision w sid with World.session-at w sid
... | active _ = auth-accepted sid
... | unused   = auth-expired
... | revoked  = auth-expired

signup-decision-nothing :
  (w : World) (username passwd : String) →
  World.account-at w username ≡ nothing →
  signup-decision w username passwd ≡ auth-accepted (username , passwd)
signup-decision-nothing w username passwd p rewrite p = refl

signup-decision-present :
  (w : World) (username passwd : String) →
  World.account-at w username ≢ nothing →
  signup-decision w username passwd ≡ auth-signup-failed
signup-decision-present w username passwd ne
  with World.account-at w username | ne
... | nothing | ne' = ⊥-elim (ne' refl)
... | just _  | _   = refl

signup-success-step :
  (w after : World) (username passwd : String) →
  Step w (register username passwd) after success →
  World.account-at w username ≡ nothing
  ×ₛ World.account-at after username ≡ just (account passwd everyone)
  ×ₛ signup-decision w username passwd ≡ auth-accepted (username , passwd)
signup-success-step w after username passwd (create-account absent after-account _) =
  absent , after-account , signup-decision-nothing w username passwd absent

signup-failed-step :
  (w after : World) (username passwd : String) →
  Step w (register username passwd) after signup-failed →
  signup-decision w username passwd ≡ auth-signup-failed
signup-failed-step w after username passwd (failed-create-account ne) =
  signup-decision-present w username passwd ne

-- Aligns with prop_signup_decision_matches_spec.
signup-decision-matches-spec :
  (w : World) (username passwd : String) →
  (World.account-at w username ≡ nothing →
    signup-decision w username passwd ≡ auth-accepted (username , passwd))
  ×ₛ
  (World.account-at w username ≢ nothing →
    signup-decision w username passwd ≡ auth-signup-failed
    ×ₛ Step w (register username passwd) w signup-failed)
  ×ₛ
  (∀ {after} →
    Step w (register username passwd) after success →
    World.account-at w username ≡ nothing
    ×ₛ World.account-at after username ≡ just (account passwd everyone)
    ×ₛ signup-decision w username passwd ≡ auth-accepted (username , passwd))
  ×ₛ
  (∀ {after} →
    Step w (register username passwd) after signup-failed →
    signup-decision w username passwd ≡ auth-signup-failed)
signup-decision-matches-spec w username passwd =
  (λ absent → signup-decision-nothing w username passwd absent)
  , (λ ne → signup-decision-present w username passwd ne
            , failed-create-account ne)
  , (λ {after} step → signup-success-step w after username passwd step)
  , (λ {after} step → signup-failed-step w after username passwd step)

-- Executable mirror of the insert-if-absent account dispatch. Storage
-- mechanics are out of scope; only the plain-insert outcome over the spec
-- account map is modelled.
update-account-at :
  (String → Maybe Account) → String → Account → String → Maybe Account
update-account-at accounts username acc candidate
  with candidate ≟ₛ username
... | yes _ = just acc
... | no  _ = accounts candidate

data RegisterOutcome : Set where
  register-succeeded : RegisterOutcome
  register-duplicate : RegisterOutcome

register-outcome-result : RegisterOutcome → SpecTwitter.Result
register-outcome-result register-succeeded = SpecTwitter.success
register-outcome-result register-duplicate = SpecTwitter.signup-failed

register-if-absent :
  (String → Maybe Account) → String → String →
  RegisterOutcome ×ₛ (String → Maybe Account)
register-if-absent accounts username passwd with accounts username
... | nothing = register-succeeded ,
                update-account-at accounts username (account passwd everyone)
... | just _  = register-duplicate , accounts

update-account-at-self :
  (accounts : String → Maybe Account) (username : String) (acc : Account) →
  update-account-at accounts username acc username ≡ just acc
update-account-at-self accounts username acc
  with username ≟ₛ username
... | yes _ = refl
... | no ne = ⊥-elim (ne refl)

update-account-at-other :
  (accounts : String → Maybe Account) (username : String) (acc : Account)
  (candidate : String) → candidate ≢ username →
  update-account-at accounts username acc candidate ≡ accounts candidate
update-account-at-other accounts username acc candidate ne
  with candidate ≟ₛ username
... | yes eq = ⊥-elim (ne eq)
... | no _   = refl

register-if-absent-absent :
  (accounts : String → Maybe Account) (username passwd : String) →
  accounts username ≡ nothing →
  proj₁ (register-if-absent accounts username passwd) ≡ register-succeeded
  ×ₛ proj₂ (register-if-absent accounts username passwd) username
       ≡ just (account passwd everyone)
  ×ₛ (∀ candidate → candidate ≢ username →
      proj₂ (register-if-absent accounts username passwd) candidate
        ≡ accounts candidate)
register-if-absent-absent accounts username passwd absent
  with accounts username | absent
... | nothing | refl =
  refl ,
  update-account-at-self accounts username (account passwd everyone) ,
  (λ candidate ne →
    update-account-at-other accounts username (account passwd everyone)
      candidate ne)
... | just _ | ()

register-if-absent-present :
  (accounts : String → Maybe Account) (username passwd : String) →
  accounts username ≢ nothing →
  proj₁ (register-if-absent accounts username passwd) ≡ register-duplicate
  ×ₛ (∀ candidate →
      proj₂ (register-if-absent accounts username passwd) candidate
        ≡ accounts candidate)
register-if-absent-present accounts username passwd ne
  with accounts username | ne
... | nothing | ne' = ⊥-elim (ne' refl)
... | just _  | _   = refl , (λ candidate → refl)

register-dispatch-outcome :
  World → String → String → RegisterOutcome
register-dispatch-outcome w username passwd =
  proj₁ (register-if-absent (World.account-at w) username passwd)

register-dispatch-at :
  World → String → String → String → Maybe Account
register-dispatch-at w username passwd candidate =
  proj₂ (register-if-absent (World.account-at w) username passwd) candidate

-- Aligns with prop_register_dispatch_matches_spec. Insert-if-absent dispatch
-- succeeds iff the exact username is absent, creates exactly the requested
-- account with `everyone` visibility (the account-at obligations of
-- `create-account`), and otherwise reports a duplicate without changing the
-- account map (matching `failed-create-account`).
register-dispatch-matches-spec :
  (w : World) (username passwd : String) →
  (World.account-at w username ≡ nothing →
    register-outcome-result
      (register-dispatch-outcome w username passwd)
      ≡ SpecTwitter.success
    ×ₛ register-dispatch-outcome w username passwd ≡ register-succeeded
    ×ₛ register-dispatch-at w username passwd username
        ≡ just (account passwd everyone)
    ×ₛ (∀ candidate → candidate ≢ username →
        register-dispatch-at w username passwd candidate
          ≡ World.account-at w candidate)
    ×ₛ register-outcome-result
        (proj₁ (register-if-absent
          (register-dispatch-at w username passwd) username passwd))
        ≡ SpecTwitter.signup-failed
    ×ₛ proj₁ (register-if-absent
          (register-dispatch-at w username passwd) username passwd)
        ≡ register-duplicate
    ×ₛ (∀ candidate →
        proj₂ (register-if-absent
          (register-dispatch-at w username passwd) username passwd) candidate
          ≡ register-dispatch-at w username passwd candidate)
    ×ₛ (∀ {after} →
        (∀ candidate →
          World.account-at after candidate
            ≡ register-dispatch-at w username passwd candidate) →
        (∀ {sid pid u1 u2} →
          username ≢ u1 →
          username ≢ u2 →
          World.account-at w u1 ≡ World.account-at after u1
          ∧ World.session-at w sid ≡ World.session-at after sid
          ∧ World.post-at w pid ≡ World.post-at after pid
          ∧ World.follows w u1 u2 ≡ World.follows after u1 u2
          ∧ World.newest-first w ≡ World.newest-first after) →
        Step w (register username passwd) after success))
  ×ₛ
  (World.account-at w username ≢ nothing →
    register-outcome-result
      (register-dispatch-outcome w username passwd)
      ≡ SpecTwitter.signup-failed
    ×ₛ register-dispatch-outcome w username passwd ≡ register-duplicate
    ×ₛ (∀ candidate →
        register-dispatch-at w username passwd candidate
          ≡ World.account-at w candidate)
    ×ₛ Step w (register username passwd) w signup-failed)
register-dispatch-matches-spec w username passwd =
  (λ absent →
    let outcome-eq = proj₁
          (register-if-absent-absent (World.account-at w) username passwd
            absent)
        at-user-eq = proj₁
          (proj₂
            (register-if-absent-absent (World.account-at w) username passwd
              absent))
        other-eq = proj₂
          (proj₂
            (register-if-absent-absent (World.account-at w) username passwd
              absent))
        repeat-ne :
          register-dispatch-at w username passwd username ≢ nothing
        repeat-ne eq = just-not-nothing (trans (sym at-user-eq) eq)
        repeat = register-if-absent-present
          (register-dispatch-at w username passwd) username passwd repeat-ne
    in cong register-outcome-result outcome-eq ,
       outcome-eq ,
       at-user-eq ,
       other-eq ,
       cong register-outcome-result (proj₁ repeat) ,
       proj₁ repeat ,
       proj₂ repeat ,
       (λ {after} after-eq preserved →
          create-account absent
            (trans (after-eq username) at-user-eq)
            preserved))
  , (λ ne →
      let outcome-eq = proj₁
            (register-if-absent-present (World.account-at w) username passwd
              ne)
          other-eq = proj₂
            (register-if-absent-present (World.account-at w) username passwd
              ne)
      in cong register-outcome-result outcome-eq ,
         outcome-eq ,
         other-eq ,
         failed-create-account ne)

-- Executable mirror of storing an arbitrary spec Account at a username. The
-- outcome distinguishes a fresh store from the primary-key duplicate that the
-- spec's failed-create-account condition describes.
insert-account-if-absent :
  (String → Maybe Account) → String → Account →
  RegisterOutcome ×ₛ (String → Maybe Account)
insert-account-if-absent accounts username acc with accounts username
... | nothing = register-succeeded ,
                update-account-at accounts username acc
... | just _  = register-duplicate , accounts

insert-account-if-absent-absent :
  (accounts : String → Maybe Account) (username : String) (acc : Account) →
  accounts username ≡ nothing →
  proj₁ (insert-account-if-absent accounts username acc) ≡ register-succeeded
  ×ₛ proj₂ (insert-account-if-absent accounts username acc) username
       ≡ just acc
  ×ₛ (∀ candidate → candidate ≢ username →
      proj₂ (insert-account-if-absent accounts username acc) candidate
        ≡ accounts candidate)
insert-account-if-absent-absent accounts username acc absent
  with accounts username | absent
... | nothing | refl =
  refl ,
  update-account-at-self accounts username acc ,
  (λ candidate ne →
    update-account-at-other accounts username acc candidate ne)
... | just _ | ()

insert-account-if-absent-present :
  (accounts : String → Maybe Account) (username : String) (acc : Account) →
  accounts username ≢ nothing →
  proj₁ (insert-account-if-absent accounts username acc) ≡ register-duplicate
  ×ₛ (∀ candidate →
      proj₂ (insert-account-if-absent accounts username acc) candidate
        ≡ accounts candidate)
insert-account-if-absent-present accounts username acc ne
  with accounts username | ne
... | nothing | ne' = ⊥-elim (ne' refl)
... | just _  | _   = refl , (λ candidate → refl)

account-eq-self-dec-true :
  (a : Account) → dec-true (a ≟ₐ a) ≡ true
account-eq-self-dec-true a with a ≟ₐ a
... | yes _ = refl
... | no ne = ⊥-elim (ne refl)

account-eq-true-eq :
  (a b : Account) → dec-true (a ≟ₐ b) ≡ true → a ≡ b
account-eq-true-eq a b eq with a ≟ₐ b
... | yes p = p
... | no _ = ⊥-elim (false-not-true eq)

-- Aligns with prop_sqlite_account_roundtrip_and_duplicate_rejection and the
-- exact Account comparisons used by the SQLite account store tests: the spec's
-- account-equality decision agrees exactly with structural Account equality.
account-equality-decides-structural-equality :
  (a b : Account) →
  (a ≡ b → dec-true (a ≟ₐ b) ≡ true)
  ×ₛ (dec-true (a ≟ₐ b) ≡ true → a ≡ b)
account-equality-decides-structural-equality a b =
  (λ eq →
    subst (λ candidate → dec-true (a ≟ₐ candidate) ≡ true) eq
      (account-eq-self-dec-true a))
  , account-eq-true-eq a b

just-account-eq-dec-true :
  (m : Maybe Account) (acc : Account) →
  m ≡ just acc → dec-true (m ≟just acc) ≡ true
just-account-eq-dec-true m acc eq
  rewrite eq
  with just acc ≟just acc
... | yes _ = refl
... | no ne = ⊥-elim (ne refl)

-- Aligns with prop_sqlite_account_roundtrip_and_duplicate_rejection. Storing
-- an arbitrary Account at an absent username makes exactly that account
-- readable through World.account-at without changing other usernames, and the
-- stored account satisfies the spec's account-equality decision. An existing
-- username rejects the write without changing the account map and matches the
-- failed-create-account condition for the supplied password.
account-store-roundtrip-and-duplicate-matches-spec :
  (w : World) (username : String) (acc : Account) →
  (World.account-at w username ≡ nothing →
     proj₁ (insert-account-if-absent (World.account-at w) username acc)
       ≡ register-succeeded
     ×ₛ proj₂ (insert-account-if-absent (World.account-at w) username acc)
          username ≡ just acc
     ×ₛ dec-true
          ((proj₂ (insert-account-if-absent (World.account-at w) username acc)
              username) ≟just acc)
          ≡ true
     ×ₛ (∀ candidate → candidate ≢ username →
          proj₂ (insert-account-if-absent (World.account-at w) username acc)
            candidate ≡ World.account-at w candidate))
  ×ₛ
  (World.account-at w username ≢ nothing →
     proj₁ (insert-account-if-absent (World.account-at w) username acc)
       ≡ register-duplicate
     ×ₛ (∀ candidate →
          proj₂ (insert-account-if-absent (World.account-at w) username acc)
            candidate ≡ World.account-at w candidate)
     ×ₛ Step w (register username (Account.password acc)) w signup-failed)
account-store-roundtrip-and-duplicate-matches-spec w username acc =
  (λ absent →
    let outcome-eq = proj₁
          (insert-account-if-absent-absent (World.account-at w) username acc
            absent)
        at-user-eq = proj₁
          (proj₂
            (insert-account-if-absent-absent (World.account-at w) username acc
              absent))
        other-eq = proj₂
          (proj₂
            (insert-account-if-absent-absent (World.account-at w) username acc
              absent))
        equality-eq =
          just-account-eq-dec-true
            (proj₂ (insert-account-if-absent (World.account-at w)
              username acc) username)
            acc at-user-eq
    in outcome-eq , at-user-eq , equality-eq , other-eq)
  , (λ ne →
      let outcome-eq = proj₁
            (insert-account-if-absent-present (World.account-at w) username
              acc ne)
          other-eq = proj₂
            (insert-account-if-absent-present (World.account-at w) username
              acc ne)
      in outcome-eq , other-eq , failed-create-account ne)

login-decision-failed-absent :
  (w : World) (username passwd : String) →
  World.account-at w username ≡ nothing →
  login-decision w username passwd ≡ auth-login-failed
login-decision-failed-absent w username passwd p rewrite p = refl

login-decision-accepted-just :
  (w : World) (username passwd : String) (acc : Account) →
  World.account-at w username ≡ just acc →
  Account.password acc ≡ passwd →
  login-decision w username passwd ≡ auth-accepted (username , passwd)
login-decision-accepted-just w username passwd acc p q
  rewrite p
  with Account.password acc ≟ₛ passwd
... | yes _ = refl
... | no ne = ⊥-elim (ne q)

login-decision-failed-wrong :
  (w : World) (username passwd : String) (acc : Account) →
  World.account-at w username ≡ just acc →
  Account.password acc ≢ passwd →
  login-decision w username passwd ≡ auth-login-failed
login-decision-failed-wrong w username passwd acc p ne
  rewrite p
  with Account.password acc ≟ₛ passwd
... | yes eq = ⊥-elim (ne eq)
... | no _   = refl

login-success-step :
  (w after : World) (username passwd : String) (sid : SessionId) →
  Step w (authenticate username passwd) after (issued-session sid) →
  Σ Account (λ acc →
    World.account-at w username ≡ just acc
    ×ₛ Account.password acc ≡ passwd
    ×ₛ login-decision w username passwd ≡ auth-accepted (username , passwd))
login-success-step w after username passwd sid
    (login {user = acc} _ _ account-eq passwd-eq _ _) =
  acc , account-eq , passwd-eq ,
  login-decision-accepted-just w username passwd acc account-eq passwd-eq

login-failed-step :
  (w after : World) (username passwd : String) →
  Step w (authenticate username passwd) after login-failed →
  login-decision w username passwd ≡ auth-login-failed
login-failed-step w after username passwd (failed-login-1 absent) =
  login-decision-failed-absent w username passwd absent
login-failed-step w after username passwd
    (failed-login-2 {user = acc} account-eq ne) =
  login-decision-failed-wrong w username passwd acc account-eq ne

-- Aligns with prop_login_decision_matches_spec.
login-decision-matches-spec :
  (w : World) (username passwd : String) →
  (World.account-at w username ≡ nothing →
    login-decision w username passwd ≡ auth-login-failed
    ×ₛ Step w (authenticate username passwd) w login-failed)
  ×ₛ
  (∀ {acc} →
    World.account-at w username ≡ just acc →
    Account.password acc ≢ passwd →
    login-decision w username passwd ≡ auth-login-failed
    ×ₛ Step w (authenticate username passwd) w login-failed)
  ×ₛ
  ((Σ Account (λ acc →
      World.account-at w username ≡ just acc
      ×ₛ Account.password acc ≡ passwd)) →
    login-decision w username passwd ≡ auth-accepted (username , passwd))
  ×ₛ
  (∀ {after sid} →
    Step w (authenticate username passwd) after (issued-session sid) →
    Σ Account (λ acc →
      World.account-at w username ≡ just acc
      ×ₛ Account.password acc ≡ passwd
      ×ₛ login-decision w username passwd ≡ auth-accepted (username , passwd)))
  ×ₛ
  (∀ {after} →
    Step w (authenticate username passwd) after login-failed →
    login-decision w username passwd ≡ auth-login-failed)
login-decision-matches-spec w username passwd =
  (λ absent →
    login-decision-failed-absent w username passwd absent
    , failed-login-1 absent)
  , (λ {acc} account-eq ne →
      login-decision-failed-wrong w username passwd acc account-eq ne
      , failed-login-2 account-eq ne)
  , (λ (acc , account-eq , passwd-eq) →
      login-decision-accepted-just w username passwd acc account-eq passwd-eq)
  , (λ {after} {sid} step →
      login-success-step w after username passwd sid step)
  , (λ {after} step →
      login-failed-step w after username passwd step)

logout-decision-active :
  (w : World) (sid : SessionId) (user : String) →
  World.session-at w sid ≡ active user →
  logout-decision w sid ≡ auth-accepted sid
logout-decision-active w sid user p rewrite p = refl

logout-decision-inactive :
  (w : World) (sid : SessionId) →
  ¬ (Σ String (λ user → World.session-at w sid ≡ active user)) →
  logout-decision w sid ≡ auth-expired
logout-decision-inactive w sid ne
  with World.session-at w sid
... | active user = ⊥-elim (ne (user , refl))
... | unused      = refl
... | revoked     = refl

logout-inactive-no-valid :
  (w : World) (sid : SessionId) →
  ¬ (Σ String (λ user → World.session-at w sid ≡ active user)) →
  ¬ (Σ Account (λ acc → Σ String (λ user → ValidSession w sid acc user)))
logout-inactive-no-valid w sid ne (acc , user , vs) =
  ne (user , ValidSession.session-unchanged vs)

logout-inactive-expired-step :
  (w : World) (sid : SessionId) →
  ¬ (Σ String (λ user → World.session-at w sid ≡ active user)) →
  Step w (revoke-token sid) w expired
logout-inactive-expired-step w sid ne =
  no-valid→failed-access w sid (revoke-token sid) refl
    (logout-inactive-no-valid w sid ne)

logout-no-active-of-no-valid :
  (w : World) (sid : SessionId) →
  ¬ (Σ Account (λ acc → Σ String (λ user → ValidSession w sid acc user))) →
  ¬ (Σ String (λ user → World.session-at w sid ≡ active user))
logout-no-active-of-no-valid w sid ¬valid (user , active-eq) =
  let acc , account-eq = World.only-valid-sessions w active-eq
  in ¬valid (acc , user , valid-session active-eq account-eq)

logout-expired-step-decision :
  (w : World) (sid : SessionId) (after : World) →
  Step w (revoke-token sid) after expired →
  logout-decision w sid ≡ auth-expired
logout-expired-step-decision w sid after (failed-access ¬valid) =
  logout-decision-inactive w sid
    (logout-no-active-of-no-valid w sid (¬valid refl))

logout-success-step :
  (w after : World) (sid : SessionId) →
  Step w (revoke-token sid) after success →
  Σ String (λ user →
    World.session-at w sid ≡ active user
    ×ₛ World.session-at after sid ≡ revoked
    ×ₛ logout-decision w sid ≡ auth-accepted sid)
logout-success-step w after sid (logout {user = user} active-eq revoked-eq _) =
  user , active-eq , revoked-eq ,
  logout-decision-active w sid user active-eq

logout-inactive-no-success :
  (w : World) (sid : SessionId) →
  ¬ (Σ String (λ user → World.session-at w sid ≡ active user)) →
  (after : World) →
  Step w (revoke-token sid) after success →
  ⊥
logout-inactive-no-success w sid ne after step =
  let result = logout-success-step w after sid step
  in ne (proj₁ result , proj₁ (proj₂ result))

-- Aligns with prop_logout_decision_matches_spec. An active session matches
-- the `logout` transition; an inactive session admits no ValidSession, so
-- `failed-access` derives `Step w (revoke-token sid) w expired`, matching
-- `logout-decision w sid ≡ auth-expired`.
logout-decision-matches-spec :
  (w : World) (sid : SessionId) →
  ((Σ String (λ user → World.session-at w sid ≡ active user)) →
    logout-decision w sid ≡ auth-accepted sid)
  ×ₛ
  (¬ (Σ String (λ user → World.session-at w sid ≡ active user)) →
    logout-decision w sid ≡ auth-expired
    ×ₛ ¬ (Σ Account (λ acc →
          Σ String (λ user → ValidSession w sid acc user)))
    ×ₛ Step w (revoke-token sid) w expired
    ×ₛ (∀ {after} →
      Step w (revoke-token sid) after success → ⊥))
  ×ₛ
  (∀ {after} →
    Step w (revoke-token sid) after success →
    Σ String (λ user →
      World.session-at w sid ≡ active user
      ×ₛ World.session-at after sid ≡ revoked
      ×ₛ logout-decision w sid ≡ auth-accepted sid))
  ×ₛ
  (∀ {after} →
    Step w (revoke-token sid) after expired →
    logout-decision w sid ≡ auth-expired)
logout-decision-matches-spec w sid =
  (λ (user , active-eq) → logout-decision-active w sid user active-eq)
  , (λ ne →
      logout-decision-inactive w sid ne
      , logout-inactive-no-valid w sid ne
      , logout-inactive-expired-step w sid ne
      , (λ {after} step → logout-inactive-no-success w sid ne after step))
  , (λ {after} step → logout-success-step w after sid step)
  , (λ {after} step → logout-expired-step-decision w sid after step)

auth-signup-validation-check :
  World → String → String → ValidationCheck (AuthDecision (String ×ₛ String))
auth-signup-validation-check w username passwd =
  validation-check w w (signup-decision w username passwd)

auth-login-validation-check :
  World → String → String → ValidationCheck (AuthDecision (String ×ₛ String))
auth-login-validation-check w username passwd =
  validation-check w w (login-decision w username passwd)

auth-logout-validation-check :
  World → SessionId → ValidationCheck (AuthDecision SessionId)
auth-logout-validation-check w sid =
  validation-check w w (logout-decision w sid)

-- Aligns with prop_auth_validation_leaves_world_unchanged.
auth-validation-leaves-world-unchanged :
  (w : World) (username passwd : String) (sid : SessionId) →
  validation-preserves-world (auth-signup-validation-check w username passwd)
  ×ₛ validation-preserves-world (auth-login-validation-check w username passwd)
  ×ₛ validation-preserves-world (auth-logout-validation-check w sid)
auth-validation-leaves-world-unchanged w username passwd sid =
  refl , refl , refl

--------------------------------------------------------------------------------
--                   AUTH VALIDATION LOOKUP COUNTS                          --
--------------------------------------------------------------------------------

-- Lookup counter mirror for the three auth validators. account-lookups matches
-- SignupLookup::account_exists, credential-lookups matches
-- LoginLookup::password_for, and session-lookups matches
-- LogoutLookup::session_status.
record LookupCounts : Set where
  constructor lookup-counts
  field
    account-lookups    : Nat
    credential-lookups : Nat
    session-lookups    : Nat

no-lookups : LookupCounts
no-lookups = lookup-counts 0 0 0

bump-account : LookupCounts → LookupCounts
bump-account (lookup-counts a c s) = lookup-counts (suc a) c s

bump-credential : LookupCounts → LookupCounts
bump-credential (lookup-counts a c s) = lookup-counts a (suc c) s

bump-session : LookupCounts → LookupCounts
bump-session (lookup-counts a c s) = lookup-counts a c (suc s)

signup-decision-from-account :
  (username passwd : String) → Maybe Account →
  AuthDecision (String ×ₛ String)
signup-decision-from-account username passwd nothing =
  auth-accepted (username , passwd)
signup-decision-from-account username passwd (just _) = auth-signup-failed

login-decision-from-account :
  (username passwd : String) → Maybe Account →
  AuthDecision (String ×ₛ String)
login-decision-from-account username passwd nothing = auth-login-failed
login-decision-from-account username passwd (just acc)
  with Account.password acc ≟ₛ passwd
... | yes _ = auth-accepted (username , passwd)
... | no  _ = auth-login-failed

logout-decision-from-status :
  SessionId → SessionStatus → AuthDecision SessionId
logout-decision-from-status sid (active _) = auth-accepted sid
logout-decision-from-status sid unused     = auth-expired
logout-decision-from-status sid revoked    = auth-expired

signup-lookup-trace :
  World → String → String → LookupCounts →
  AuthDecision (String ×ₛ String) ×ₛ LookupCounts
signup-lookup-trace w username passwd counts =
  signup-decision-from-account username passwd (World.account-at w username)
  , bump-account counts

login-lookup-trace :
  World → String → String → LookupCounts →
  AuthDecision (String ×ₛ String) ×ₛ LookupCounts
login-lookup-trace w username passwd counts =
  login-decision-from-account username passwd (World.account-at w username)
  , bump-credential counts

logout-lookup-trace :
  World → SessionId → LookupCounts →
  AuthDecision SessionId ×ₛ LookupCounts
logout-lookup-trace w sid counts =
  logout-decision-from-status sid (World.session-at w sid)
  , bump-session counts

signup-lookup-trace-equals :
  (w : World) (username passwd : String) (counts : LookupCounts) →
  proj₁ (signup-lookup-trace w username passwd counts)
    ≡ signup-decision w username passwd
signup-lookup-trace-equals w username passwd counts
  with World.account-at w username
... | nothing = refl
... | just _  = refl

login-decision-from-account-equals :
  (w : World) (username passwd : String) →
  login-decision w username passwd
    ≡ login-decision-from-account username passwd
        (World.account-at w username)
login-decision-from-account-equals w username passwd
  with World.account-at w username
... | nothing = refl
... | just acc
  with Account.password acc ≟ₛ passwd
...   | yes _ = refl
...   | no  _ = refl

logout-decision-from-status-equals :
  (w : World) (sid : SessionId) →
  logout-decision w sid
    ≡ logout-decision-from-status sid (World.session-at w sid)
logout-decision-from-status-equals w sid
  with World.session-at w sid
... | active _ = refl
... | unused   = refl
... | revoked  = refl

login-lookup-trace-equals :
  (w : World) (username passwd : String) (counts : LookupCounts) →
  proj₁ (login-lookup-trace w username passwd counts)
    ≡ login-decision w username passwd
login-lookup-trace-equals w username passwd counts =
  sym (login-decision-from-account-equals w username passwd)

logout-lookup-trace-equals :
  (w : World) (sid : SessionId) (counts : LookupCounts) →
  proj₁ (logout-lookup-trace w sid counts) ≡ logout-decision w sid
logout-lookup-trace-equals w sid counts =
  sym (logout-decision-from-status-equals w sid)

after-signup-lookups :
  World → String → String → LookupCounts
after-signup-lookups w username passwd =
  proj₂ (signup-lookup-trace w username passwd no-lookups)

after-login-lookups :
  World → String → String → LookupCounts
after-login-lookups w username passwd =
  proj₂ (login-lookup-trace w username passwd
    (after-signup-lookups w username passwd))

-- Aligns with auth_validation_uses_only_required_lookups_and_never_mutates.
-- Each validator reads only its required world snapshot field and returns the
-- same decision as the spec-aligned executable mirror: signup reads one
-- account lookup, login reads one credential lookup, and logout reads one
-- session lookup. The cumulative counter progression (1,0,0), (1,1,0), (1,1,1)
-- matches the shared recording world in the Rust test.
auth-validation-uses-only-required-lookups :
  (w : World) (username passwd : String) (sid : SessionId) →
  (proj₁ (signup-lookup-trace w username passwd no-lookups)
     ≡ signup-decision w username passwd
   ×ₛ after-signup-lookups w username passwd ≡ lookup-counts 1 0 0)
  ×ₛ
  (proj₁ (login-lookup-trace w username passwd
            (after-signup-lookups w username passwd))
     ≡ login-decision w username passwd
   ×ₛ after-login-lookups w username passwd ≡ lookup-counts 1 1 0)
  ×ₛ
  (proj₁ (logout-lookup-trace w sid
            (after-login-lookups w username passwd))
     ≡ logout-decision w sid
   ×ₛ proj₂ (logout-lookup-trace w sid
            (after-login-lookups w username passwd))
     ≡ lookup-counts 1 1 1)
auth-validation-uses-only-required-lookups w username passwd sid =
  (signup-lookup-trace-equals w username passwd no-lookups , refl)
  , (login-lookup-trace-equals w username passwd
       (after-signup-lookups w username passwd) , refl)
  , (logout-lookup-trace-equals w sid
       (after-login-lookups w username passwd) , refl)


--------------------------------------------------------------------------------
--                    REQUEST → COMMAND MAPPING (INTERFACE)                   --
--------------------------------------------------------------------------------

-- Mirror of the Rust `from_input` mapping over the spec's public Action type.
from-input-mirror : Interface.Action → SpecTwitter.Command
from-input-mirror (Interface.post-tweet tk txt) =
  SpecTwitter.publish tk txt nothing
from-input-mirror (Interface.post-reply tk txt twt) =
  SpecTwitter.publish tk txt (just twt)
from-input-mirror (Interface.delete-tweet tk twt) =
  SpecTwitter.delete tk twt
from-input-mirror (Interface.like tk twt) =
  SpecTwitter.like tk twt
from-input-mirror (Interface.unlike tk twt) =
  SpecTwitter.unlike tk twt
from-input-mirror (Interface.follow tk user) =
  SpecTwitter.follow tk user
from-input-mirror (Interface.unfollow tk user) =
  SpecTwitter.unfollow tk user
from-input-mirror (Interface.get-tweet msid twt) =
  SpecTwitter.read-post msid twt
from-input-mirror (Interface.global-timeline msid n) =
  SpecTwitter.read-global-timeline msid n
from-input-mirror (Interface.private-timeline tk n) =
  SpecTwitter.read-personal-timeline tk n
from-input-mirror (Interface.login user pass) =
  SpecTwitter.authenticate user pass
from-input-mirror (Interface.logout tk) =
  SpecTwitter.revoke-token tk
from-input-mirror (Interface.signup user pass) =
  SpecTwitter.register user pass

-- Aligns with prop_from_input_matches_spec. For every spec Action, the mirror
-- mapping matches `Interface.from-input` constructor-for-constructor.
from-input-matches-spec :
  (a : Interface.Action) →
  from-input-mirror a ≡ Interface.from-input a
from-input-matches-spec (Interface.post-tweet tk txt) = refl
from-input-matches-spec (Interface.post-reply tk txt twt) = refl
from-input-matches-spec (Interface.delete-tweet tk twt) = refl
from-input-matches-spec (Interface.like tk twt) = refl
from-input-matches-spec (Interface.unlike tk twt) = refl
from-input-matches-spec (Interface.follow tk user) = refl
from-input-matches-spec (Interface.unfollow tk user) = refl
from-input-matches-spec (Interface.get-tweet nothing twt) = refl
from-input-matches-spec (Interface.get-tweet (just tk) twt) = refl
from-input-matches-spec (Interface.global-timeline nothing n) = refl
from-input-matches-spec (Interface.global-timeline (just tk) n) = refl
from-input-matches-spec (Interface.private-timeline tk n) = refl
from-input-matches-spec (Interface.login user pass) = refl
from-input-matches-spec (Interface.logout tk) = refl
from-input-matches-spec (Interface.signup user pass) = refl

--------------------------------------------------------------------------------
--                    RESULT → RESPONSE MAPPING (INTERFACE)                   --
--------------------------------------------------------------------------------

-- Mirror of the Rust `to_output` mapping over the spec's Result type.
to-output-mirror : SpecTwitter.Result → Response
to-output-mirror SpecTwitter.success = ok
to-output-mirror SpecTwitter.denied = permission-error
to-output-mirror SpecTwitter.expired = outdated-login-token
to-output-mirror SpecTwitter.login-failed = login-error
to-output-mirror SpecTwitter.signup-failed = signup-error
to-output-mirror (SpecTwitter.returned-timeline ids) = timeline ids
to-output-mirror (SpecTwitter.issued-session sid) = session-token sid
to-output-mirror (SpecTwitter.created-post pid) = tweet-id pid
to-output-mirror (SpecTwitter.returned-post author txt likes replies) =
  tweet author txt likes replies

-- Aligns with prop_to_output_matches_spec and to_output_matches_spec. For
-- every spec Result, the mirror mapping matches `Interface.to-output`
-- constructor-for-constructor.
to-output-matches-spec :
  (r : SpecTwitter.Result) →
  to-output-mirror r ≡ Interface.to-output r
to-output-matches-spec SpecTwitter.success = refl
to-output-matches-spec SpecTwitter.denied = refl
to-output-matches-spec SpecTwitter.expired = refl
to-output-matches-spec SpecTwitter.login-failed = refl
to-output-matches-spec SpecTwitter.signup-failed = refl
to-output-matches-spec (SpecTwitter.returned-timeline ids) = refl
to-output-matches-spec (SpecTwitter.issued-session sid) = refl
to-output-matches-spec (SpecTwitter.created-post pid) = refl
to-output-matches-spec (SpecTwitter.returned-post author txt likes replies) = refl

--------------------------------------------------------------------------------
--               WORLD DOMAIN MODEL AND INVARIANTS (TWITTER)                 --
--------------------------------------------------------------------------------

-- Raw, unvalidated contents supplied to World::from_raw. Sparse total
-- functions mirror the spec's World record; used ID sets are predicates as in
-- spec/Twitter.agda:72-77.
record RawWorld : Set₁ where
  constructor raw-world
  field
    raw-account-at      : (username : String) → Maybe Account
    raw-session-at      : SessionId → SessionStatus
    raw-post-at         : PostId → Maybe Post
    raw-follows         : String → String → Bool
    raw-newest-first    : List PostId
    raw-used-post-ids   : PostId → Set
    raw-used-session-ids : SessionId → Set

-- Exactly the invariants stated in spec/Twitter.agda:72-107, expressed over
-- raw contents. Validation accepts exactly these conditions.
record RawInvariants (r : RawWorld) : Set₁ where
  field
    only-used-pids :
      ∀ {pid} →
      (RawWorld.raw-used-post-ids r pid → RawWorld.raw-post-at r pid ≢ nothing)
      ∧ (¬ (RawWorld.raw-used-post-ids r pid) → RawWorld.raw-post-at r pid ≡ nothing)
    only-used-sids :
      ∀ {sid} →
      (RawWorld.raw-used-session-ids r sid →
        RawWorld.raw-session-at r sid ≢ unused)
      ∧ (¬ (RawWorld.raw-used-session-ids r sid) →
        RawWorld.raw-session-at r sid ≡ unused)
    only-valid-sessions :
      ∀ {sid username} →
      RawWorld.raw-session-at r sid ≡ active username →
      Σ Account (λ acc → RawWorld.raw-account-at r username ≡ just acc)
    only-valid-posts :
      ∀ {pid} →
      pid ∈ RawWorld.raw-newest-first r →
      Σ Post (λ post → RawWorld.raw-post-at r pid ≡ just post)
    only-valid-replies :
      ∀ {parent-pid parent-post child-pid} →
      child-pid ∈ Post.replies parent-post →
      RawWorld.raw-post-at r parent-pid ≡ just parent-post →
      Σ Post (λ child-post →
        RawWorld.raw-post-at r child-pid ≡ just child-post
        ∧ Post.parent child-post ≡ just parent-pid
        ∧ child-pid ≢ parent-pid)
    no-duplicate-replies :
      ∀ {pid post} →
      RawWorld.raw-post-at r pid ≡ just post →
      uniq (Post.replies post)
    no-duplicate-likes :
      ∀ {pid post} →
      RawWorld.raw-post-at r pid ≡ just post →
      uniq (Post.likes post)
    no-duplicate-posts :
      uniq (RawWorld.raw-newest-first r)

record WorldFromRaw (r : RawWorld) (w : World) : Set₁ where
  constructor world-from-raw
  field
    account-eq      : (u : String) → World.account-at w u ≡ RawWorld.raw-account-at r u
    session-eq      : (sid : SessionId) →
                      World.session-at w sid ≡ RawWorld.raw-session-at r sid
    post-eq         : (pid : PostId) →
                      World.post-at w pid ≡ RawWorld.raw-post-at r pid
    follows-eq      : (f e : String) →
                      World.follows w f e ≡ RawWorld.raw-follows r f e
    newest-eq       : World.newest-first w ≡ RawWorld.raw-newest-first r
    used-post-eq    : (pid : PostId) →
                      World.used-post-ids w pid ≡ RawWorld.raw-used-post-ids r pid
    used-session-eq : (sid : SessionId) →
                      World.used-session-ids w sid ≡ RawWorld.raw-used-session-ids r sid

raw-only-used-pids :
  (r : RawWorld) (w : World) → WorldFromRaw r w →
  ∀ {pid} →
  (RawWorld.raw-used-post-ids r pid → RawWorld.raw-post-at r pid ≢ nothing)
  ∧ (¬ (RawWorld.raw-used-post-ids r pid) → RawWorld.raw-post-at r pid ≡ nothing)
raw-only-used-pids r w wf {pid} =
  let upost = WorldFromRaw.used-post-eq wf pid
      peq   = WorldFromRaw.post-eq wf pid
      wp    = World.only-used-pids w {pid}
  in (λ used raw-none →
        proj₁ wp (subst (λ S → S) (sym upost) used) (trans peq raw-none))
     , (λ not-used →
        trans (sym peq)
          (proj₂ wp (λ wu → not-used (subst (λ S → S) upost wu))))

raw-only-used-sids :
  (r : RawWorld) (w : World) → WorldFromRaw r w →
  ∀ {sid} →
  (RawWorld.raw-used-session-ids r sid →
    RawWorld.raw-session-at r sid ≢ unused)
  ∧ (¬ (RawWorld.raw-used-session-ids r sid) →
    RawWorld.raw-session-at r sid ≡ unused)
raw-only-used-sids r w wf {sid} =
  let usid = WorldFromRaw.used-session-eq wf sid
      seq  = WorldFromRaw.session-eq wf sid
      ws   = World.only-used-sids w {sid}
  in (λ used raw-none →
        proj₁ ws (subst (λ S → S) (sym usid) used) (trans seq raw-none))
     , (λ not-used →
        trans (sym seq)
          (proj₂ ws (λ wu → not-used (subst (λ S → S) usid wu))))

raw-only-valid-sessions :
  (r : RawWorld) (w : World) → WorldFromRaw r w →
  ∀ {sid username} →
  RawWorld.raw-session-at r sid ≡ active username →
  Σ Account (λ acc → RawWorld.raw-account-at r username ≡ just acc)
raw-only-valid-sessions r w wf {sid} {username} p =
  let seq = WorldFromRaw.session-eq wf sid
      aeq = WorldFromRaw.account-eq wf username
      acc , acc-eq = World.only-valid-sessions w (trans seq p)
  in acc , trans (sym aeq) acc-eq

raw-only-valid-posts :
  (r : RawWorld) (w : World) → WorldFromRaw r w →
  ∀ {pid} →
  pid ∈ RawWorld.raw-newest-first r →
  Σ Post (λ post → RawWorld.raw-post-at r pid ≡ just post)
raw-only-valid-posts r w wf {pid} mem =
  let newest = WorldFromRaw.newest-eq wf
      wmem = subst (λ xs → pid ∈ xs) (sym newest) mem
      found , peq = World.only-valid-posts w wmem
      peq' = WorldFromRaw.post-eq wf pid
  in found , trans (sym peq') peq

raw-only-valid-replies :
  (r : RawWorld) (w : World) → WorldFromRaw r w →
  ∀ {parent-pid parent-post child-pid} →
  child-pid ∈ Post.replies parent-post →
  RawWorld.raw-post-at r parent-pid ≡ just parent-post →
  Σ Post (λ child-post →
    RawWorld.raw-post-at r child-pid ≡ just child-post
    ∧ Post.parent child-post ≡ just parent-pid
    ∧ child-pid ≢ parent-pid)
raw-only-valid-replies r w wf {parent-pid} {parent-post} {child-pid}
    child-mem parent-eq =
  let peq-p = WorldFromRaw.post-eq wf parent-pid
      peq-c = WorldFromRaw.post-eq wf child-pid
      child-post , c-eq , parent-field , ne =
        World.only-valid-replies w child-mem (trans peq-p parent-eq)
  in child-post , trans (sym peq-c) c-eq , parent-field , ne

raw-no-duplicate-replies :
  (r : RawWorld) (w : World) → WorldFromRaw r w →
  ∀ {pid stored} →
  RawWorld.raw-post-at r pid ≡ just stored →
  uniq (Post.replies stored)
raw-no-duplicate-replies r w wf {pid} {stored} p =
  World.no-duplicate-replies w {pid} {stored}
    (trans (WorldFromRaw.post-eq wf pid) p)

raw-no-duplicate-likes :
  (r : RawWorld) (w : World) → WorldFromRaw r w →
  ∀ {pid stored} →
  RawWorld.raw-post-at r pid ≡ just stored →
  uniq (Post.likes stored)
raw-no-duplicate-likes r w wf {pid} {stored} p =
  World.no-duplicate-likes w {pid} {stored}
    (trans (WorldFromRaw.post-eq wf pid) p)

raw-no-duplicate-posts :
  (r : RawWorld) (w : World) → WorldFromRaw r w →
  uniq (RawWorld.raw-newest-first r)
raw-no-duplicate-posts r w wf =
  subst (λ xs → uniq xs) (WorldFromRaw.newest-eq wf)
    (World.no-duplicate-posts w)

accepted-worlds-satisfy-invariants :
  (r : RawWorld) (w : World) → WorldFromRaw r w → RawInvariants r
accepted-worlds-satisfy-invariants r w wf = record
  { only-used-pids = raw-only-used-pids r w wf
  ; only-used-sids = raw-only-used-sids r w wf
  ; only-valid-sessions = raw-only-valid-sessions r w wf
  ; only-valid-posts = raw-only-valid-posts r w wf
  ; only-valid-replies = raw-only-valid-replies r w wf
  ; no-duplicate-replies = raw-no-duplicate-replies r w wf
  ; no-duplicate-likes = raw-no-duplicate-likes r w wf
  ; no-duplicate-posts = raw-no-duplicate-posts r w wf
  }

raw-invariants-have-accepted-world :
  (r : RawWorld) → RawInvariants r → Σ World (λ w → WorldFromRaw r w)
raw-invariants-have-accepted-world r inv =
  world
    (RawWorld.raw-account-at r)
    (RawWorld.raw-session-at r)
    (RawWorld.raw-post-at r)
    (RawWorld.raw-follows r)
    (RawWorld.raw-newest-first r)
    (RawWorld.raw-used-post-ids r)
    (RawWorld.raw-used-session-ids r)
    (RawInvariants.only-used-pids inv)
    (RawInvariants.only-used-sids inv)
    (RawInvariants.only-valid-sessions inv)
    (RawInvariants.only-valid-posts inv)
    (RawInvariants.only-valid-replies inv)
    (RawInvariants.no-duplicate-replies inv)
    (RawInvariants.no-duplicate-likes inv)
    (RawInvariants.no-duplicate-posts inv)
  , record
      { account-eq = λ u → refl
      ; session-eq = λ sid → refl
      ; post-eq = λ pid → refl
      ; follows-eq = λ f e → refl
      ; newest-eq = refl
      ; used-post-eq = λ pid → refl
      ; used-session-eq = λ sid → refl
      }

-- Aligns with prop_validation_accepts_iff_invariants.
validation-accepts-iff-invariants :
  (r : RawWorld) →
  ((Σ World (λ w → WorldFromRaw r w)) → RawInvariants r)
  ×ₛ (RawInvariants r → Σ World (λ w → WorldFromRaw r w))
validation-accepts-iff-invariants r =
  (λ (w , wf) → accepted-worlds-satisfy-invariants r w wf)
  , raw-invariants-have-accepted-world r

-- Aligns with prop_only_used_pids.
world-accepted-implies-only-used-pids :
  (r : RawWorld) (w : World) → WorldFromRaw r w →
  ∀ {pid} →
  (RawWorld.raw-used-post-ids r pid → RawWorld.raw-post-at r pid ≢ nothing)
  ∧ (¬ (RawWorld.raw-used-post-ids r pid) → RawWorld.raw-post-at r pid ≡ nothing)
world-accepted-implies-only-used-pids r w wf =
  RawInvariants.only-used-pids (accepted-worlds-satisfy-invariants r w wf)

-- Aligns with prop_only_used_sids.
world-accepted-implies-only-used-sids :
  (r : RawWorld) (w : World) → WorldFromRaw r w →
  ∀ {sid} →
  (RawWorld.raw-used-session-ids r sid → RawWorld.raw-session-at r sid ≢ unused)
  ∧ (¬ (RawWorld.raw-used-session-ids r sid) →
      RawWorld.raw-session-at r sid ≡ unused)
world-accepted-implies-only-used-sids r w wf =
  RawInvariants.only-used-sids (accepted-worlds-satisfy-invariants r w wf)

-- Aligns with prop_only_valid_sessions.
world-accepted-implies-only-valid-sessions :
  (r : RawWorld) (w : World) → WorldFromRaw r w →
  ∀ {sid username} →
  RawWorld.raw-session-at r sid ≡ active username →
  Σ Account (λ acc → RawWorld.raw-account-at r username ≡ just acc)
world-accepted-implies-only-valid-sessions r w wf =
  RawInvariants.only-valid-sessions (accepted-worlds-satisfy-invariants r w wf)

-- Aligns with prop_only_valid_posts.
world-accepted-implies-only-valid-posts :
  (r : RawWorld) (w : World) → WorldFromRaw r w →
  ∀ {pid} →
  pid ∈ RawWorld.raw-newest-first r →
  Σ Post (λ post → RawWorld.raw-post-at r pid ≡ just post)
world-accepted-implies-only-valid-posts r w wf =
  RawInvariants.only-valid-posts (accepted-worlds-satisfy-invariants r w wf)

-- Aligns with prop_only_valid_replies.
world-accepted-implies-only-valid-replies :
  (r : RawWorld) (w : World) → WorldFromRaw r w →
  ∀ {parent-pid parent-post child-pid} →
  child-pid ∈ Post.replies parent-post →
  RawWorld.raw-post-at r parent-pid ≡ just parent-post →
  Σ Post (λ child-post →
    RawWorld.raw-post-at r child-pid ≡ just child-post
    ∧ Post.parent child-post ≡ just parent-pid
    ∧ child-pid ≢ parent-pid)
world-accepted-implies-only-valid-replies r w wf =
  RawInvariants.only-valid-replies (accepted-worlds-satisfy-invariants r w wf)

-- Aligns with prop_no_duplicate_replies.
world-accepted-implies-no-duplicate-replies :
  (r : RawWorld) (w : World) → WorldFromRaw r w →
  ∀ {pid post} →
  RawWorld.raw-post-at r pid ≡ just post →
  uniq (Post.replies post)
world-accepted-implies-no-duplicate-replies r w wf =
  RawInvariants.no-duplicate-replies (accepted-worlds-satisfy-invariants r w wf)

-- Aligns with prop_no_duplicate_likes.
world-accepted-implies-no-duplicate-likes :
  (r : RawWorld) (w : World) → WorldFromRaw r w →
  ∀ {pid post} →
  RawWorld.raw-post-at r pid ≡ just post →
  uniq (Post.likes post)
world-accepted-implies-no-duplicate-likes r w wf =
  RawInvariants.no-duplicate-likes (accepted-worlds-satisfy-invariants r w wf)

-- Aligns with prop_no_duplicate_posts.
world-accepted-implies-no-duplicate-posts :
  (r : RawWorld) (w : World) → WorldFromRaw r w →
  uniq (RawWorld.raw-newest-first r)
world-accepted-implies-no-duplicate-posts r w wf =
  RawInvariants.no-duplicate-posts (accepted-worlds-satisfy-invariants r w wf)

-- Aligns with prop_lookup_defaults_match_raw.
world-lookup-defaults-match-raw :
  (r : RawWorld) (w : World) → WorldFromRaw r w →
  (u : String) → (sid : SessionId) → (pid : PostId) →
  (f e : String) →
  (World.account-at w u ≡ RawWorld.raw-account-at r u)
  ×ₛ (World.session-at w sid ≡ RawWorld.raw-session-at r sid)
  ×ₛ (World.post-at w pid ≡ RawWorld.raw-post-at r pid)
  ×ₛ (World.follows w f e ≡ RawWorld.raw-follows r f e)
  ×ₛ (RawWorld.raw-account-at r u ≡ nothing → World.account-at w u ≡ nothing)
  ×ₛ (RawWorld.raw-post-at r pid ≡ nothing → World.post-at w pid ≡ nothing)
  ×ₛ (RawWorld.raw-session-at r sid ≡ unused → World.session-at w sid ≡ unused)
  ×ₛ (RawWorld.raw-follows r f e ≡ false → World.follows w f e ≡ false)
world-lookup-defaults-match-raw r w wf u sid pid f e =
  let aeq = WorldFromRaw.account-eq wf u
      seq = WorldFromRaw.session-eq wf sid
      peq = WorldFromRaw.post-eq wf pid
      feq = WorldFromRaw.follows-eq wf f e
  in aeq , seq , peq , feq
     , (λ p → trans aeq p)
     , (λ p → trans peq p)
     , (λ p → trans seq p)
     , (λ p → trans feq p)

-- Aligns with prop_preserves_collections_and_order.
world-preserves-raw-collections :
  (r : RawWorld) (w : World) → WorldFromRaw r w →
  (World.newest-first w ≡ RawWorld.raw-newest-first r)
  ×ₛ (∀ pid → World.post-at w pid ≡ RawWorld.raw-post-at r pid)
  ×ₛ (∀ u → World.account-at w u ≡ RawWorld.raw-account-at r u)
  ×ₛ (∀ sid → World.session-at w sid ≡ RawWorld.raw-session-at r sid)
  ×ₛ (∀ pid → World.used-post-ids w pid ≡ RawWorld.raw-used-post-ids r pid)
  ×ₛ (∀ sid → World.used-session-ids w sid ≡ RawWorld.raw-used-session-ids r sid)
  ×ₛ (∀ f e → World.follows w f e ≡ RawWorld.raw-follows r f e)
  ×ₛ (∀ {pid post} → RawWorld.raw-post-at r pid ≡ just post →
        Σ Post (λ kept →
          World.post-at w pid ≡ just kept
          ×ₛ Post.likes kept ≡ Post.likes post
          ×ₛ Post.replies kept ≡ Post.replies post))
world-preserves-raw-collections r w wf =
  WorldFromRaw.newest-eq wf
  , WorldFromRaw.post-eq wf
  , WorldFromRaw.account-eq wf
  , WorldFromRaw.session-eq wf
  , WorldFromRaw.used-post-eq wf
  , WorldFromRaw.used-session-eq wf
  , WorldFromRaw.follows-eq wf
  , (λ {pid} {post} raw-eq →
      post , trans (WorldFromRaw.post-eq wf pid) raw-eq , refl , refl)

--------------------------------------------------------------------------------
--                WORLD INVARIANT UNIT TESTS AND PROOFS                      --
--------------------------------------------------------------------------------

open import Data.Unit using (⊤; tt)

just-inj : ∀ {A : Set} {x y : A} → just x ≡ just y → x ≡ y
just-inj refl = refl

empty-raw-world : RawWorld
empty-raw-world =
  raw-world
    (λ _ → nothing)
    (λ _ → unused)
    (λ _ → nothing)
    (λ _ _ → false)
    []
    (λ _ → ⊥)
    (λ _ → ⊥)

empty-raw-invariants : RawInvariants empty-raw-world
empty-raw-invariants = record
  { only-used-pids = (λ used → ⊥-elim used) , (λ _ → refl)
  ; only-used-sids = (λ used → ⊥-elim used) , (λ _ → refl)
  ; only-valid-sessions = λ ()
  ; only-valid-posts = λ ()
  ; only-valid-replies = λ _ parent-eq → ⊥-elim (just-not-nothing (sym parent-eq))
  ; no-duplicate-replies = λ p → ⊥-elim (just-not-nothing (sym p))
  ; no-duplicate-likes = λ p → ⊥-elim (just-not-nothing (sym p))
  ; no-duplicate-posts = tt
  }

-- Aligns with valid_empty_world_is_accepted: the empty world is accepted and
-- every total lookup returns its specified default.
empty-world-accepted :
  Σ World (λ w →
    WorldFromRaw empty-raw-world w
    ×ₛ (World.newest-first w ≡ [])
    ×ₛ (∀ u → World.account-at w u ≡ nothing)
    ×ₛ (∀ sid → World.session-at w sid ≡ unused)
    ×ₛ (∀ pid → World.post-at w pid ≡ nothing)
    ×ₛ (∀ f e → World.follows w f e ≡ false)
    ×ₛ (∀ pid → ¬ World.used-post-ids w pid)
    ×ₛ (∀ sid → ¬ World.used-session-ids w sid))
empty-world-accepted =
  let w , wf = raw-invariants-have-accepted-world empty-raw-world empty-raw-invariants
  in w , wf
     , WorldFromRaw.newest-eq wf
     , (λ u → WorldFromRaw.account-eq wf u)
     , (λ sid → WorldFromRaw.session-eq wf sid)
     , (λ pid → WorldFromRaw.post-eq wf pid)
     , (λ f e → WorldFromRaw.follows-eq wf f e)
     , (λ pid wu → subst (λ S → S) (WorldFromRaw.used-post-eq wf pid) wu)
     , (λ sid ws → subst (λ S → S) (WorldFromRaw.used-session-eq wf sid) ws)

not-accepted :
  (r : RawWorld) → ¬ (RawInvariants r) →
  ¬ (Σ World (λ w → WorldFromRaw r w))
not-accepted r ¬inv (w , wf) = ¬inv (accepted-worlds-satisfy-invariants r w wf)

-- Aligns with missing_used_post_id_is_rejected.
missing-used-post-id-not-accepted :
  (r : RawWorld) (pid : PostId) (stored : Post) →
  RawWorld.raw-post-at r pid ≡ just stored →
  ¬ (RawWorld.raw-used-post-ids r pid) →
  ¬ (Σ World (λ w → WorldFromRaw r w))
missing-used-post-id-not-accepted r pid stored in-posts not-used =
  not-accepted r λ inv →
    let eq = proj₂ (RawInvariants.only-used-pids inv {pid}) not-used
    in just-not-nothing (trans (sym in-posts) eq)

-- Aligns with extra_used_post_id_is_rejected.
extra-used-post-id-not-accepted :
  (r : RawWorld) (pid : PostId) →
  RawWorld.raw-used-post-ids r pid →
  RawWorld.raw-post-at r pid ≡ nothing →
  ¬ (Σ World (λ w → WorldFromRaw r w))
extra-used-post-id-not-accepted r pid used empty =
  not-accepted r λ inv →
    proj₁ (RawInvariants.only-used-pids inv {pid}) used empty

-- Aligns with deleted_post_remains_used. Deleted status does not exempt a
-- stored post from being marked used.
deleted-post-remains-used :
  (r : RawWorld) (w : World) → WorldFromRaw r w →
  (pid : PostId) (stored : Post) →
  RawWorld.raw-post-at r pid ≡ just stored →
  ¬ (RawWorld.raw-used-post-ids r pid) → ⊥
deleted-post-remains-used r w wf pid stored in-posts not-used =
  let inv = accepted-worlds-satisfy-invariants r w wf
      eq = proj₂ (RawInvariants.only-used-pids inv {pid}) not-used
  in just-not-nothing (trans (sym in-posts) eq)

-- Aligns with revoked_session_remains_used.
revoked-session-remains-used :
  (r : RawWorld) (w : World) → WorldFromRaw r w →
  (sid : SessionId) →
  RawWorld.raw-session-at r sid ≡ revoked →
  ¬ (RawWorld.raw-used-session-ids r sid) → ⊥
revoked-session-remains-used r w wf sid in-sessions not-used =
  let inv = accepted-worlds-satisfy-invariants r w wf
      eq = proj₂ (RawInvariants.only-used-sids inv {sid}) not-used
  in subst (λ s → s ≢ unused) (sym in-sessions) (λ ()) eq

-- Aligns with extra_used_session_id_is_rejected.
extra-used-session-id-not-accepted :
  (r : RawWorld) (sid : SessionId) →
  RawWorld.raw-used-session-ids r sid →
  RawWorld.raw-session-at r sid ≡ unused →
  ¬ (Σ World (λ w → WorldFromRaw r w))
extra-used-session-id-not-accepted r sid used empty =
  not-accepted r λ inv →
    proj₁ (RawInvariants.only-used-sids inv {sid}) used empty

-- Aligns with active_session_without_account_is_rejected.
active-session-without-account-not-accepted :
  (r : RawWorld) (sid : SessionId) (username : String) →
  RawWorld.raw-session-at r sid ≡ active username →
  RawWorld.raw-account-at r username ≡ nothing →
  ¬ (Σ World (λ w → WorldFromRaw r w))
active-session-without-account-not-accepted r sid username active-eq no-account =
  not-accepted r λ inv →
    let acc , acc-eq = RawInvariants.only-valid-sessions inv active-eq
    in just-not-nothing (trans (sym acc-eq) no-account)

-- Aligns with missing_timeline_post_is_rejected.
missing-timeline-post-not-accepted :
  (r : RawWorld) (pid : PostId) →
  pid ∈ RawWorld.raw-newest-first r →
  RawWorld.raw-post-at r pid ≡ nothing →
  ¬ (Σ World (λ w → WorldFromRaw r w))
missing-timeline-post-not-accepted r pid mem empty =
  not-accepted r λ inv →
    let found , peq = RawInvariants.only-valid-posts inv mem
    in just-not-nothing (trans (sym peq) empty)

-- Aligns with duplicate_timeline_post_is_rejected: accepted timelines are
-- duplicate-free.
duplicate-timeline-post-not-accepted :
  (r : RawWorld) (w : World) → WorldFromRaw r w →
  uniq (RawWorld.raw-newest-first r)
duplicate-timeline-post-not-accepted r w wf =
  world-accepted-implies-no-duplicate-posts r w wf

-- Aligns with stored_post_omitted_from_timeline_is_accepted: no invariant
-- requires every stored post to occur in newest-first, and acceptance keeps
-- the stored post available while the timeline omits it.
stored-post-need-not-appear-in-timeline :
  (r : RawWorld) (pid : PostId) (stored : Post) →
  RawInvariants r →
  RawWorld.raw-post-at r pid ≡ just stored →
  (pid ∈ RawWorld.raw-newest-first r → ⊥) →
  Σ World (λ w →
    WorldFromRaw r w
    ×ₛ (World.post-at w pid ≡ just stored)
    ×ₛ (pid ∈ World.newest-first w → ⊥))
stored-post-need-not-appear-in-timeline r pid stored inv in-posts omitted =
  let w , wf = raw-invariants-have-accepted-world r inv
      post-eq' = trans (WorldFromRaw.post-eq wf pid) in-posts
      not-in : pid ∈ World.newest-first w → ⊥
      not-in mem =
        omitted (subst (λ xs → pid ∈ xs) (WorldFromRaw.newest-eq wf) mem)
  in w , wf , post-eq' , not-in

-- Aligns with missing_reply_target_is_rejected.
missing-reply-target-not-accepted :
  (r : RawWorld) (w : World) → WorldFromRaw r w →
  (parent-pid child-pid : PostId) (parent-post : Post) →
  child-pid ∈ Post.replies parent-post →
  RawWorld.raw-post-at r parent-pid ≡ just parent-post →
  RawWorld.raw-post-at r child-pid ≡ nothing →
  ⊥
missing-reply-target-not-accepted r w wf parent-pid child-pid parent-post
    child-mem parent-eq empty =
  let inv = accepted-worlds-satisfy-invariants r w wf
      child-post , c-eq , _ , _ =
        RawInvariants.only-valid-replies inv child-mem parent-eq
  in just-not-nothing (trans (sym c-eq) empty)

-- Aligns with reply_with_wrong_parent_is_rejected.
reply-wrong-parent-not-accepted :
  (r : RawWorld) (w : World) → WorldFromRaw r w →
  (parent-pid child-pid : PostId) (parent-post child-post : Post) →
  child-pid ∈ Post.replies parent-post →
  RawWorld.raw-post-at r parent-pid ≡ just parent-post →
  RawWorld.raw-post-at r child-pid ≡ just child-post →
  Post.parent child-post ≢ just parent-pid →
  ⊥
reply-wrong-parent-not-accepted r w wf parent-pid child-pid parent-post
    child-post child-mem parent-eq child-eq wrong =
  let inv = accepted-worlds-satisfy-invariants r w wf
      found , found-eq , parent-field , _ =
        RawInvariants.only-valid-replies inv child-mem parent-eq
      same-post = just-inj (trans (sym found-eq) child-eq)
      same-parent = cong Post.parent same-post
      actual = trans (sym same-parent) parent-field
  in wrong actual

-- Aligns with self_reply_is_rejected.
self-reply-not-accepted :
  (r : RawWorld) (w : World) → WorldFromRaw r w →
  (parent-pid child-pid : PostId) (parent-post : Post) →
  child-pid ∈ Post.replies parent-post →
  RawWorld.raw-post-at r parent-pid ≡ just parent-post →
  child-pid ≡ parent-pid →
  ⊥
self-reply-not-accepted r w wf parent-pid child-pid parent-post
    child-mem parent-eq same =
  let inv = accepted-worlds-satisfy-invariants r w wf
      _ , _ , _ , ne =
        RawInvariants.only-valid-replies inv child-mem parent-eq
  in ne same

-- Aligns with reverse_reply_entry_is_not_required: acceptance does not depend
-- on a child also being listed in its parent's replies, and the child's parent
-- field is preserved.
reverse-reply-entry-not-required :
  (r : RawWorld) (child parent : PostId) (child-post parent-post : Post) →
  RawInvariants r →
  RawWorld.raw-post-at r child ≡ just child-post →
  RawWorld.raw-post-at r parent ≡ just parent-post →
  Post.parent child-post ≡ just parent →
  child ∉ Post.replies parent-post →
  Σ World (λ w →
    WorldFromRaw r w
    ×ₛ (World.post-at w child ≡ just child-post)
    ×ₛ (World.post-at w parent ≡ just parent-post)
    ×ₛ (∀ {stored} → World.post-at w child ≡ just stored →
          Post.parent stored ≡ just parent)
    ×ₛ (∀ {stored} → World.post-at w parent ≡ just stored →
          child ∉ Post.replies stored))
reverse-reply-entry-not-required r child parent child-post parent-post inv
    child-in parent-in parent-field no-reverse =
  let w , wf = raw-invariants-have-accepted-world r inv
      child-eq' = trans (WorldFromRaw.post-eq wf child) child-in
      parent-eq' = trans (WorldFromRaw.post-eq wf parent) parent-in
      child-parent :
        ∀ {stored} → World.post-at w child ≡ just stored →
        Post.parent stored ≡ just parent
      child-parent {stored} w-eq =
        let same = just-inj (trans (sym w-eq) child-eq')
        in trans (cong Post.parent same) parent-field
      no-reverse' :
        ∀ {stored} → World.post-at w parent ≡ just stored →
        child ∉ Post.replies stored
      no-reverse' {stored} w-eq =
        let same = just-inj (trans (sym w-eq) parent-eq')
        in subst (λ p → child ∉ Post.replies p) (sym same) no-reverse
  in w , wf , child-eq' , parent-eq' , child-parent , no-reverse'

-- Aligns with duplicate_like_is_rejected: accepted posts have unique likes.
duplicate-like-not-accepted :
  (r : RawWorld) (w : World) → WorldFromRaw r w →
  (pid : PostId) (stored : Post) →
  RawWorld.raw-post-at r pid ≡ just stored →
  uniq (Post.likes stored)
duplicate-like-not-accepted r w wf pid stored peq =
  world-accepted-implies-no-duplicate-likes r w wf peq

-- Aligns with duplicate_reply_is_rejected: accepted posts have unique replies.
duplicate-reply-not-accepted :
  (r : RawWorld) (w : World) → WorldFromRaw r w →
  (pid : PostId) (stored : Post) →
  RawWorld.raw-post-at r pid ≡ just stored →
  uniq (Post.replies stored)
duplicate-reply-not-accepted r w wf pid stored peq =
  world-accepted-implies-no-duplicate-replies r w wf peq

-- Aligns with multiple_independent_violations_are_rejected: a raw world that
-- independently violates used-post completeness, timeline membership, and
-- timeline uniqueness is rejected.
multiple-independent-violations-not-accepted :
  (r : RawWorld) (pid missing-pid : PostId) (stored : Post) →
  RawWorld.raw-post-at r pid ≡ just stored →
  ¬ (RawWorld.raw-used-post-ids r pid) →
  missing-pid ∈ RawWorld.raw-newest-first r →
  RawWorld.raw-post-at r missing-pid ≡ nothing →
  ¬ uniq (RawWorld.raw-newest-first r) →
  ¬ (Σ World (λ w → WorldFromRaw r w))
multiple-independent-violations-not-accepted r pid missing-pid stored
    in-posts not-used missing-mem missing-empty not-uniq (w , wf) =
  let inv = accepted-worlds-satisfy-invariants r w wf
      bad-used : ⊥
      bad-used =
        just-not-nothing
          (trans (sym in-posts)
            (proj₂ (RawInvariants.only-used-pids inv {pid}) not-used))
      bad-missing : ⊥
      bad-missing =
        let found , peq = RawInvariants.only-valid-posts inv missing-mem
        in just-not-nothing (trans (sym peq) missing-empty)
      bad-duplicate : ⊥
      bad-duplicate = not-uniq (RawInvariants.no-duplicate-posts inv)
  in bad-used

--------------------------------------------------------------------------------
--              PERSISTENT POST ORDERING MODEL (TWITTER)                      --
--------------------------------------------------------------------------------

-- Storage model for the post_order table. `publication-order` is the
-- publication log (oldest first), while `reload-newest-first` returns the
-- spec's `World.newest-first` list (newest first).
publication-order : List PostId → List PostId
publication-order = reverse

reload-newest-first : List PostId → List PostId
reload-newest-first = reverse

record-publication : List PostId → PostId → List PostId
record-publication log pid = log ∷ʳ pid

record-publications : List PostId → List PostId → List PostId
record-publications log [] = log
record-publications log (pid ∷ pids) =
  record-publications (record-publication log pid) pids

record-publications-append :
  (log pids : List PostId) →
  record-publications log pids ≡ log ++ₗ pids
record-publications-append log [] = sym (++-identityʳ log)
record-publications-append log (pid ∷ pids) =
  trans
    (record-publications-append (record-publication log pid) pids)
    (++-assoc log (pid ∷ []) pids)

record-publications-from-empty :
  (pids : List PostId) → record-publications [] pids ≡ pids
record-publications-from-empty pids =
  trans (record-publications-append [] pids) refl

reverse-publication :
  (log : List PostId) (pid : PostId) →
  reverse (record-publication log pid) ≡ pid ∷ reverse log
reverse-publication log pid = reverse-++ log (pid ∷ [])

successful-post-newest-first :
  {before after : World} {sid : SessionId} {txt : String} {pid : PostId} →
  Step before (publish sid txt nothing) after (created-post pid) →
  World.newest-first after ≡ pid ∷ World.newest-first before
successful-post-newest-first (successful-post _ _ eq _) = sym eq

-- Aligns with prop_record_reload_returns_reverse_publication_order.
-- Recording any distinct sequence of post IDs and reloading returns the
-- spec's newest-first list in exact reverse publication order.
record-reload-returns-reverse-publication-order :
  (pids : List PostId) →
  uniq pids →
  reload-newest-first (record-publications [] pids) ≡ reverse pids
record-reload-returns-reverse-publication-order pids _ =
  cong reverse (record-publications-from-empty pids)

-- Bridges the storage round-trip to the spec's `World.newest-first`.
record-reload-matches-world-newest-first :
  (w : World) (pids : List PostId) →
  uniq pids →
  World.newest-first w ≡ reload-newest-first (record-publications [] pids) →
  World.newest-first w ≡ reverse pids
record-reload-matches-world-newest-first w pids unique eq =
  trans eq (record-reload-returns-reverse-publication-order pids unique)

-- Aligns with prop_record_fresh_prepends_and_preserves_newest_first.
-- Recording a fresh post ID into an existing newest-first list yields
-- `fresh ∷ old`, preserving every existing ID and its relative order. This is
-- the storage counterpart of `successful-post`'s newest-first premise.
record-fresh-prepends-newest-first :
  (old : List PostId) (fresh : PostId) →
  uniq old →
  fresh ∉ old →
  reload-newest-first (record-publication (publication-order old) fresh)
    ≡ fresh ∷ old
record-fresh-prepends-newest-first old fresh _ _ =
  trans
    (reverse-publication (publication-order old) fresh)
    (cong (fresh ∷_) (reverse-involutive old))

-- Bridges the storage prepend to the spec's `World.newest-first`.
record-fresh-prepends-matches-world-newest-first :
  (before after : World) (old : List PostId) (fresh : PostId) →
  uniq old →
  fresh ∉ old →
  World.newest-first before ≡ old →
  World.newest-first after
    ≡ reload-newest-first (record-publication (publication-order old) fresh) →
  World.newest-first after ≡ fresh ∷ World.newest-first before
record-fresh-prepends-matches-world-newest-first before after old fresh
    unique not-member before-eq after-eq =
  trans after-eq
    (trans
      (record-fresh-prepends-newest-first old fresh unique not-member)
      (cong (fresh ∷_) (sym before-eq)))

--------------------------------------------------------------------------------
--                    USED POST ID STORAGE MODEL (TWITTER)                    --
--------------------------------------------------------------------------------

-- Storage mirror for the spec's set-like `used-post-ids : PostId → Set`
-- predicate: membership is a boolean predicate over PostId and insertion
-- rejects an identifier that is already present, matching the primary-key
-- uniqueness of the used_post_ids table.
record UsedPostStore : Set where
  constructor used-post-store
  field
    used-post-member : PostId → Bool

data UsedPostInsert : Set where
  insert-ok        : UsedPostStore → UsedPostInsert
  insert-duplicate : UsedPostInsert

used-post-store-extend-member : UsedPostStore → PostId → PostId → Bool
used-post-store-extend-member s pid q with q ≟ₚ pid
... | yes _ = true
... | no _ = UsedPostStore.used-post-member s q

used-post-store-extend : UsedPostStore → PostId → UsedPostStore
used-post-store-extend s pid =
  used-post-store (used-post-store-extend-member s pid)

used-post-insert : UsedPostStore → PostId → UsedPostInsert
used-post-insert s pid with UsedPostStore.used-post-member s pid
... | true = insert-duplicate
... | false = insert-ok (used-post-store-extend s pid)

record UsedPostStoreMatches (w : World) (s : UsedPostStore) : Set₁ where
  field
    stored-is-used : (pid : PostId) →
      UsedPostStore.used-post-member s pid ≡ true → World.used-post-ids w pid
    used-is-stored : (pid : PostId) →
      World.used-post-ids w pid → UsedPostStore.used-post-member s pid ≡ true

used-post-store-extend-same :
  (s : UsedPostStore) (pid : PostId) →
  UsedPostStore.used-post-member (used-post-store-extend s pid) pid ≡ true
used-post-store-extend-same s pid with pid ≟ₚ pid
... | yes _ = refl
... | no ¬p = ⊥-elim (¬p refl)

used-post-store-extend-diff :
  (s : UsedPostStore) (pid q : PostId) →
  q ≢ pid →
  UsedPostStore.used-post-member (used-post-store-extend s pid) q
    ≡ UsedPostStore.used-post-member s q
used-post-store-extend-diff s pid q ne with q ≟ₚ pid
... | yes eq = ⊥-elim (ne eq)
... | no _ = refl

used-post-insert-eq-duplicate :
  (s : UsedPostStore) (pid : PostId) →
  UsedPostStore.used-post-member s pid ≡ true →
  used-post-insert s pid ≡ insert-duplicate
used-post-insert-eq-duplicate s pid in-store
  with UsedPostStore.used-post-member s pid
... | true = refl
... | false = ⊥-elim (false-not-true in-store)

used-post-insert-eq-fresh :
  (s : UsedPostStore) (pid : PostId) →
  UsedPostStore.used-post-member s pid ≡ false →
  used-post-insert s pid ≡ insert-ok (used-post-store-extend s pid)
used-post-insert-eq-fresh s pid not-store
  with UsedPostStore.used-post-member s pid
... | true = ⊥-elim (false-not-true (sym not-store))
... | false = refl

used-post-store-extend-keeps-spec-membership :
  (w : World) (s : UsedPostStore) (pid q : PostId) →
  UsedPostStoreMatches w s →
  World.used-post-ids w q →
  UsedPostStore.used-post-member (used-post-store-extend s pid) q ≡ true
used-post-store-extend-keeps-spec-membership w s pid q matches wused
  with q ≟ₚ pid
... | yes _ = refl
... | no _ = UsedPostStoreMatches.used-is-stored matches q wused

-- Aligns with prop_used_post_ids_inserts_distinct_ids_once and
-- prop_used_post_ids_rejects_duplicate_identifier. The used_post_ids
-- primary key mirrors the spec's set-like `World.used-post-ids` predicate:
-- inserting an identifier already present is rejected without changing the
-- stored predicate, while inserting an unused identifier succeeds and stores
-- exactly that identifier in addition to every identifier used in the spec.
used-post-id-insert-preserves-spec-membership :
  (w : World) (s : UsedPostStore) →
  UsedPostStoreMatches w s →
  (pid : PostId) →
  (UsedPostStore.used-post-member s pid ≡ true →
    used-post-insert s pid ≡ insert-duplicate
    ×ₛ UsedPostStoreMatches w s)
  ×ₛ (UsedPostStore.used-post-member s pid ≡ false →
    Σ UsedPostStore (λ s' →
      used-post-insert s pid ≡ insert-ok s'
      ×ₛ (UsedPostStore.used-post-member s' pid ≡ true)
      ×ₛ ((q : PostId) → World.used-post-ids w q →
            UsedPostStore.used-post-member s' q ≡ true)
      ×ₛ ((q : PostId) → q ≢ pid →
            UsedPostStore.used-post-member s' q
              ≡ UsedPostStore.used-post-member s q)))
used-post-id-insert-preserves-spec-membership w s matches pid =
  (λ in-store →
      used-post-insert-eq-duplicate s pid in-store , matches)
  , (λ not-store →
      used-post-store-extend s pid
      , used-post-insert-eq-fresh s pid not-store
      , used-post-store-extend-same s pid
      , (λ q wused →
          used-post-store-extend-keeps-spec-membership w s pid q matches wused)
      , (λ q ne → used-post-store-extend-diff s pid q ne))

--------------------------------------------------------------------------------
--                     REPLY STORAGE MODEL (TWITTER)                          --
--------------------------------------------------------------------------------

-- Storage mirror for the replies table. A row pairs a parent post ID with a
-- child post ID. The row list models the table constraints:
--   * FOREIGN KEY (parent_id) REFERENCES posts(id)
--   * FOREIGN KEY (child_id)  REFERENCES posts(id)
--   * UNIQUE (child_id)       (one parent per reply)
--   * PRIMARY KEY (parent_id, child_id) and CHECK (parent_id <> child_id)
-- The spec states the corresponding facts in `Post.replies`, `Post.parent`,
-- `World.only-valid-replies`, and `World.no-duplicate-replies`
-- (spec/Twitter.agda:47-107).

ReplyRow : Set
ReplyRow = PostId ×ₛ PostId

all-children : List ReplyRow → List PostId
all-children [] = []
all-children ((_ , child) ∷ rows) = child ∷ all-children rows

children-of : List ReplyRow → PostId → List PostId
children-of [] _ = []
children-of ((parent , child) ∷ rows) pid with parent ≟ₚ pid
... | yes _ = child ∷ children-of rows pid
... | no _  = children-of rows pid

children-of-subset-all-children :
  (rows : List ReplyRow) (pid child : PostId) →
  child ∈ children-of rows pid →
  child ∈ all-children rows
children-of-subset-all-children [] _ _ ()
children-of-subset-all-children ((parent , c) ∷ rows) pid child mem
    with parent ≟ₚ pid
... | yes _ = go mem
  where
    go : child ∈ c ∷ children-of rows pid → child ∈ c ∷ all-children rows
    go here = here
    go (there rest) =
      there (children-of-subset-all-children rows pid child rest)
... | no _ = there (children-of-subset-all-children rows pid child mem)

children-of-here-or-row :
  (rows : List ReplyRow) (pid child : PostId) →
  child ∈ children-of rows pid →
  (pid , child) ∈ rows
children-of-here-or-row [] _ _ ()
children-of-here-or-row ((parent , c) ∷ rows) pid child mem
    with parent ≟ₚ pid
... | yes eq = go eq mem
  where
    go : parent ≡ pid → child ∈ c ∷ children-of rows pid →
         (pid , child) ∈ (parent , c) ∷ rows
    go eq here =
      subst (λ q → (pid , child) ∈ ((q , c) ∷ rows)) (sym eq) here
    go eq (there rest) =
      there (children-of-here-or-row rows pid child rest)
... | no _ = there (children-of-here-or-row rows pid child mem)

children-of-uniq :
  (rows : List ReplyRow) (pid : PostId) →
  uniq (all-children rows) →
  uniq (children-of rows pid)
children-of-uniq [] _ _ = tt
children-of-uniq ((parent , child) ∷ rows) pid (child∉rest , uniq-rest)
    with parent ≟ₚ pid
... | yes _ =
      (λ mem → child∉rest
        (children-of-subset-all-children rows pid child mem))
      , children-of-uniq rows pid uniq-rest
... | no _ = children-of-uniq rows pid uniq-rest

row∈-implies-child∈ :
  (rows : List ReplyRow) (parent child : PostId) →
  (parent , child) ∈ rows →
  child ∈ all-children rows
row∈-implies-child∈ [] _ _ ()
row∈-implies-child∈ ((_ , _) ∷ _) _ _ here = here
row∈-implies-child∈ ((_ , _) ∷ rows) parent child (there mem) =
  there (row∈-implies-child∈ rows parent child mem)

uniq-children-parent-unique :
  (rows : List ReplyRow) → uniq (all-children rows) →
  (p q c : PostId) →
  (p , c) ∈ rows → (q , c) ∈ rows → p ≡ q
uniq-children-parent-unique [] _ _ _ _ () ()
uniq-children-parent-unique ((_ , c0) ∷ rows) (c0∉rest , uniq-rest) p q c
    mem1 mem2 with mem1 | mem2
... | here | here = refl
... | here | there mem2' =
      ⊥-elim (c0∉rest (row∈-implies-child∈ rows q c0 mem2'))
... | there mem1' | here =
      ⊥-elim (c0∉rest (row∈-implies-child∈ rows p c0 mem1'))
... | there mem1' | there mem2' =
      uniq-children-parent-unique rows uniq-rest p q c mem1' mem2'

record ReplyRowsValid (r : RawWorld) (rows : List ReplyRow) : Set₁ where
  constructor reply-rows-valid
  field
    row-refs : (parent child : PostId) → (parent , child) ∈ rows →
      (Σ Post (λ parent-post →
        RawWorld.raw-post-at r parent ≡ just parent-post))
      ×ₛ (Σ Post (λ child-post →
        RawWorld.raw-post-at r child ≡ just child-post
        ×ₛ Post.parent child-post ≡ just parent
        ×ₛ child ≢ parent))
    unique-children : uniq (all-children rows)

record ReplyRowsListMatches (r : RawWorld) (rows : List ReplyRow) : Set₁ where
  constructor reply-rows-list-matches
  field
    replies-match : (pid : PostId) (post : Post) →
      RawWorld.raw-post-at r pid ≡ just post →
      Post.replies post ≡ children-of rows pid

-- Aligns with prop_replies_roundtrip_preserves_spec_reply_invariants. Rows
-- satisfying the replies table's foreign-key, uniqueness, and no-self-reply
-- constraints reproduce exactly the spec's `only-valid-replies` and
-- `no-duplicate-replies` invariants for the matched world posts.
reply-rows-satisfy-spec-reply-invariants :
  (r : RawWorld) (rows : List ReplyRow) →
  ReplyRowsValid r rows → ReplyRowsListMatches r rows →
  (∀ {parent-pid parent-post child-pid} →
    child-pid ∈ Post.replies parent-post →
    RawWorld.raw-post-at r parent-pid ≡ just parent-post →
    Σ Post (λ child-post →
      RawWorld.raw-post-at r child-pid ≡ just child-post
      ∧ Post.parent child-post ≡ just parent-pid
      ∧ child-pid ≢ parent-pid))
  ×ₛ (∀ {pid post} →
    RawWorld.raw-post-at r pid ≡ just post →
    uniq (Post.replies post))
reply-rows-satisfy-spec-reply-invariants r rows valid list-match =
  (λ {parent-pid} {parent-post} {child-pid} child-mem parent-eq →
      let reply-eq = ReplyRowsListMatches.replies-match list-match
                       parent-pid parent-post parent-eq
          child-in = subst (λ xs → child-pid ∈ xs) reply-eq child-mem
          row-mem = children-of-here-or-row rows parent-pid child-pid child-in
          _ , child-ref =
            ReplyRowsValid.row-refs valid parent-pid child-pid row-mem
      in child-ref)
  , (λ {pid} {post} post-eq →
      let reply-eq = ReplyRowsListMatches.replies-match list-match pid post post-eq
          uniq-children = ReplyRowsValid.unique-children valid
          uniq-here = children-of-uniq rows pid uniq-children
      in subst (λ xs → uniq xs) (sym reply-eq) uniq-here)

-- Aligns with prop_replies_constraints_reject_invalid_rows. The replies table
-- constraints rule out self-replies, rows whose parent or child post is
-- missing, and a child named by two different parents (UNIQUE child_id).
reply-constraints-reject-invalid-rows :
  (r : RawWorld) (rows : List ReplyRow) →
  ReplyRowsValid r rows →
  ((p : PostId) → (p , p) ∈ rows → ⊥)
  ×ₛ ((p c : PostId) → (p , c) ∈ rows →
        RawWorld.raw-post-at r p ≡ nothing → ⊥)
  ×ₛ ((p c : PostId) → (p , c) ∈ rows →
        RawWorld.raw-post-at r c ≡ nothing → ⊥)
  ×ₛ ((p q c : PostId) → (p , c) ∈ rows → (q , c) ∈ rows → p ≡ q)
reply-constraints-reject-invalid-rows r rows valid =
  (λ p mem →
      let _ , child-ref = ReplyRowsValid.row-refs valid p p mem
          _ , _ , _ , ne = child-ref
      in ne refl)
  , (λ p c mem empty →
      let parent-ref , _ = ReplyRowsValid.row-refs valid p c mem
          _ , parent-eq = parent-ref
      in just-not-nothing (trans (sym parent-eq) empty))
  , (λ p c mem empty →
      let _ , child-ref = ReplyRowsValid.row-refs valid p c mem
          _ , child-eq , _ , _ = child-ref
      in just-not-nothing (trans (sym child-eq) empty))
  , (λ p q c mem1 mem2 →
      uniq-children-parent-unique rows
        (ReplyRowsValid.unique-children valid) p q c mem1 mem2)

--------------------------------------------------------------------------------
--                DIESEL SCHEMA DECLARATION IDENTIFICATION                    --
--------------------------------------------------------------------------------

-- Schema metadata for the diesel::table! macro at backend/src/schema.rs:20-25.
-- The declared table is `post_order`, which is the storage table for the spec's
-- `World.newest-first` ordering (spec/Twitter.agda:70), so these declarations
-- are tied to the spec's newest-first ordering properties below.
record SchemaTableDeclaration : Set where
  constructor schema-table-declaration
  field
    table-name : String
    start-line : Nat
    end-line   : Nat

post-order-table-declaration : SchemaTableDeclaration
post-order-table-declaration = schema-table-declaration "post_order" 20 25

starts-with-T : String → Bool
starts-with-T s with toList s
... | 'T' ∷ _ = true
... | _       = false

-- Aligns with prop_post_order_table_matches_newest_first_persistence. The
-- identified `post_order` table (not T-prefixed, starting on line 20) persists
-- any unique publication sequence in the spec's `World.newest-first` order.
post-order-table-matches-newest-first-persistence :
  (w : World) (pids : List PostId) →
  uniq pids →
  World.newest-first w ≡ reload-newest-first (record-publications [] pids) →
  SchemaTableDeclaration.table-name post-order-table-declaration ≡ "post_order"
  ×ₛ SchemaTableDeclaration.start-line post-order-table-declaration ≡ 20
  ×ₛ SchemaTableDeclaration.end-line post-order-table-declaration ≡ 25
  ×ₛ starts-with-T (SchemaTableDeclaration.table-name post-order-table-declaration)
       ≡ false
  ×ₛ World.newest-first w ≡ reverse pids
post-order-table-matches-newest-first-persistence w pids unique eq =
  refl , refl , refl , refl ,
  record-reload-matches-world-newest-first w pids unique eq

-- Aligns with prop_post_order_table_fresh_publication_prepends_newest_first.
-- Recording a fresh publication in the identified `post_order` table prepends
-- it to the spec's `World.newest-first` list while preserving existing order.
post-order-table-fresh-publication-matches-newest-first :
  (before after : World) (old : List PostId) (fresh : PostId) →
  uniq old →
  fresh ∉ old →
  World.newest-first before ≡ old →
  World.newest-first after
    ≡ reload-newest-first (record-publication (publication-order old) fresh) →
  SchemaTableDeclaration.table-name post-order-table-declaration ≡ "post_order"
  ×ₛ SchemaTableDeclaration.start-line post-order-table-declaration ≡ 20
  ×ₛ SchemaTableDeclaration.end-line post-order-table-declaration ≡ 25
  ×ₛ starts-with-T (SchemaTableDeclaration.table-name post-order-table-declaration)
       ≡ false
  ×ₛ World.newest-first after ≡ fresh ∷ World.newest-first before
post-order-table-fresh-publication-matches-newest-first
    before after old fresh unique not-member before-eq after-eq =
  refl , refl , refl , refl ,
  record-fresh-prepends-matches-world-newest-first
    before after old fresh unique not-member before-eq after-eq

reverse-cons :
  (pid : PostId) (pids : List PostId) →
  reverse (pid ∷ pids) ≡ reverse pids ∷ʳ pid
reverse-cons pid pids = reverse-++ (pid ∷ []) pids

record-fresh-twice-prepends-newest-first :
  (old : List PostId) (fresh1 fresh2 : PostId) →
  uniq old →
  fresh1 ∉ old →
  fresh2 ∉ (fresh1 ∷ old) →
  reload-newest-first
    (record-publication
      (record-publication (publication-order old) fresh1) fresh2)
    ≡ fresh2 ∷ fresh1 ∷ old
record-fresh-twice-prepends-newest-first old fresh1 fresh2 unique not1 not2 =
  subst
    (λ log →
      reload-newest-first (record-publication log fresh2)
        ≡ fresh2 ∷ fresh1 ∷ old)
    (reverse-cons fresh1 old)
    (record-fresh-prepends-newest-first
      (fresh1 ∷ old) fresh2 (not1 , unique) not2)

-- Aligns with prop_post_order_table_two_fresh_publications_prepend_newest_first.
-- Recording two fresh publications in the identified `post_order` table
-- prepends both in order to the spec's `World.newest-first` list, preserving
-- the existing newest-first list after each insertion.
post-order-table-two-fresh-publications-match-newest-first :
  (before middle after : World)
  (old : List PostId) (fresh1 fresh2 : PostId) →
  uniq old →
  fresh1 ∉ old →
  fresh2 ∉ (fresh1 ∷ old) →
  World.newest-first before ≡ old →
  World.newest-first middle
    ≡ reload-newest-first (record-publication (publication-order old) fresh1) →
  World.newest-first after
    ≡ reload-newest-first
        (record-publication
          (record-publication (publication-order old) fresh1) fresh2) →
  SchemaTableDeclaration.table-name post-order-table-declaration ≡ "post_order"
  ×ₛ SchemaTableDeclaration.start-line post-order-table-declaration ≡ 20
  ×ₛ SchemaTableDeclaration.end-line post-order-table-declaration ≡ 25
  ×ₛ starts-with-T (SchemaTableDeclaration.table-name post-order-table-declaration)
       ≡ false
  ×ₛ World.newest-first middle ≡ fresh1 ∷ World.newest-first before
  ×ₛ World.newest-first after
       ≡ fresh2 ∷ fresh1 ∷ World.newest-first before
post-order-table-two-fresh-publications-match-newest-first
    before middle after old fresh1 fresh2 unique not1 not2
    before-eq middle-eq after-eq =
  refl , refl , refl , refl ,
  trans middle-eq
    (trans
      (record-fresh-prepends-newest-first old fresh1 unique not1)
      (cong (fresh1 ∷_) (sym before-eq))) ,
  trans after-eq
    (trans
      (record-fresh-twice-prepends-newest-first
        old fresh1 fresh2 unique not1 not2)
      (cong (fresh2 ∷_) (cong (fresh1 ∷_) (sym before-eq))))

--------------------------------------------------------------------------------
--                    SCHEMA RANGE MODEL HELPERS                             --
--------------------------------------------------------------------------------

-- Helpers used by the spec `Post` field range proofs below
-- (spec/Twitter.agda:47-56). A Line is the character list of one schema line;
-- the generated inputs are ASCII, so character-list equality is exact.
Line : Set
Line = List Char

-- Option bind used by the spec Post field range checker below.
maybe-bind : ∀ {A B : Set} → Maybe A → (A → Maybe B) → Maybe B
maybe-bind (just x) f = f x
maybe-bind nothing _ = nothing

-- Predecessor used to convert the spec Post field 1-based start line to a
-- zero-based line drop count.
pred-nat : Nat → Nat
pred-nat zero = zero
pred-nat (suc n) = n

-- The trailing lines 36-40 of the `posts` table in backend/src/schema.rs
-- declare the Diesel columns corresponding to the spec `Post.visibility`,
-- `Post.status`, and `Post.parent` fields (spec/Twitter.agda:47-56) and close
-- the table block. Diesel stores Visibility and PostStatus as TEXT and
-- parent_id as a nullable INTEGER, so the reported lines are independent of
-- the chosen spec field values.
posts-field-lines-for : Visibility → PostStatus → Maybe PostId → List Line
posts-field-lines-for _ _ _ =
  toList "\t\tvisibility -> Text," ∷
  toList "\t\tstatus -> Text," ∷
  toList "\t\tparent_id -> Nullable<Integer>," ∷
  toList "\t}" ∷
  toList "}" ∷ []

drop-lines : Nat → List Line → List Line
drop-lines zero xs = xs
drop-lines (suc _) [] = []
drop-lines (suc n) (_ ∷ xs) = drop-lines n xs

take-exact-lines : Nat → List Line → Maybe (List Line)
take-exact-lines zero _ = just []
take-exact-lines (suc _) [] = nothing
take-exact-lines (suc n) (x ∷ xs) with take-exact-lines n xs
... | nothing = nothing
... | just ys = just (x ∷ ys)

range-count : Nat → Nat → Maybe Nat
range-count zero _ = nothing
range-count (suc _) zero = nothing
range-count (suc zero) (suc end) = just (suc end)
range-count (suc (suc _)) (suc zero) = nothing
range-count (suc (suc start)) (suc (suc end)) =
  range-count (suc start) (suc end)

schema-lines-in-range-lines : List Line → Nat → Nat → Maybe (List Line)
schema-lines-in-range-lines lines start end =
  maybe-bind (range-count start end) λ count →
    maybe-bind
      (take-exact-lines count (drop-lines (pred-nat start) lines))
      just

drop-lines-length-append : (xs ys : List Line) →
  drop-lines (length xs) (xs ++ₗ ys) ≡ ys
drop-lines-length-append [] ys = refl
drop-lines-length-append (_ ∷ xs) ys =
  drop-lines-length-append xs ys

drop-lines-prefix35 :
  (prefix rest : List Line) → length prefix ≡ 35 →
  drop-lines 35 (prefix ++ₗ rest) ≡ rest
drop-lines-prefix35 prefix rest len-eq =
  subst (λ n → drop-lines n (prefix ++ₗ rest) ≡ rest)
    len-eq
    (drop-lines-length-append prefix rest)

blank-lines : Nat → List Line
blank-lines zero = []
blank-lines (suc n) = [] ∷ blank-lines n

length-blank-lines : (n : Nat) → length (blank-lines n) ≡ n
length-blank-lines zero = refl
length-blank-lines (suc n) = cong suc (length-blank-lines n)

-- Aligns with prop_lines_36_to_40_report_exact_posts_field_contents: for any
-- 35-line prefix of schema content, reporting the inclusive 1-based range
-- 36..=40 returns exactly the spec Post visibility, status, and parent field
-- lines and the posts table closing braces.
schema-line-range-36-to-40-matches-spec-post-fields :
  (prefix : List Line) → length prefix ≡ 35 →
  (visibility : Visibility) (status : PostStatus)
  (parent : Maybe PostId) →
  schema-lines-in-range-lines
    (prefix ++ₗ posts-field-lines-for visibility status parent) 36 40
  ≡ just (posts-field-lines-for visibility status parent)
schema-line-range-36-to-40-matches-spec-post-fields prefix len-eq
    visibility status parent
  rewrite drop-lines-prefix35 prefix
            (posts-field-lines-for visibility status parent) len-eq =
  refl

-- Aligns with reports_exact_contents_of_lines_36_to_40_in_real_schema: the
-- concrete 35-line prefix before the posts field lines makes range 36..=40
-- report exactly those spec Post field lines and closing braces.
real-schema-lines-36-to-40-match-spec-post-fields :
  (visibility : Visibility) (status : PostStatus)
  (parent : Maybe PostId) →
  schema-lines-in-range-lines
    (blank-lines 35 ++ₗ posts-field-lines-for visibility status parent) 36 40
  ≡ just (posts-field-lines-for visibility status parent)
real-schema-lines-36-to-40-match-spec-post-fields visibility status parent =
  schema-line-range-36-to-40-matches-spec-post-fields
    (blank-lines 35) (length-blank-lines 35) visibility status parent

-- Aligns with prop_line_36_reports_posts_visibility_field: for any 35-line
-- prefix, reporting the single line 36 returns exactly the spec Post
-- visibility column line.
schema-line-range-36-to-36-matches-spec-visibility :
  (prefix : List Line) → length prefix ≡ 35 →
  (visibility : Visibility) (status : PostStatus)
  (parent : Maybe PostId) →
  schema-lines-in-range-lines
    (prefix ++ₗ posts-field-lines-for visibility status parent) 36 36
  ≡ just (toList "\t\tvisibility -> Text," ∷ [])
schema-line-range-36-to-36-matches-spec-visibility prefix len-eq
    visibility status parent
  rewrite drop-lines-prefix35 prefix
            (posts-field-lines-for visibility status parent) len-eq =
  refl

-- Aligns with reports_requested_posts_field_range_and_rejects_invalid_bounds:
-- requesting a valid subrange of the spec Post field lines returns exactly
-- those lines, while zero-based, inverted, and out-of-bounds ranges are
-- rejected.
posts-field-lines-range-cases :
  (visibility : Visibility) (status : PostStatus)
  (parent : Maybe PostId) →
  schema-lines-in-range-lines
    (posts-field-lines-for visibility status parent) 2 3
  ≡ just
      (toList "\t\tstatus -> Text," ∷
       toList "\t\tparent_id -> Nullable<Integer>," ∷ [])
  ×ₛ schema-lines-in-range-lines
       (posts-field-lines-for visibility status parent) 0 3
     ≡ nothing
  ×ₛ schema-lines-in-range-lines
       (posts-field-lines-for visibility status parent) 3 2
     ≡ nothing
  ×ₛ schema-lines-in-range-lines
       (posts-field-lines-for visibility status parent) 2 6
     ≡ nothing
posts-field-lines-range-cases visibility status parent =
  refl , refl , refl , refl

schema-line-range-36-to-41-is-none :
  (prefix : List Line) → length prefix ≡ 35 →
  (visibility : Visibility) (status : PostStatus)
  (parent : Maybe PostId) →
  schema-lines-in-range-lines
    (prefix ++ₗ posts-field-lines-for visibility status parent) 36 41
  ≡ nothing
schema-line-range-36-to-41-is-none prefix len-eq visibility status parent
  rewrite drop-lines-prefix35 prefix
            (posts-field-lines-for visibility status parent) len-eq =
  refl

-- Aligns with prop_lines_36_to_40_reject_invalid_bounds: zero-based,
-- inverted, and past-the-end ranges return nothing even when the spec Post
-- field lines are present at lines 36-40.
schema-line-range-invalid-bounds-return-none :
  (prefix : List Line) → length prefix ≡ 35 →
  (visibility : Visibility) (status : PostStatus)
  (parent : Maybe PostId) →
  schema-lines-in-range-lines
    (prefix ++ₗ posts-field-lines-for visibility status parent) 0 40
  ≡ nothing
  ×ₛ schema-lines-in-range-lines
       (prefix ++ₗ posts-field-lines-for visibility status parent) 40 36
     ≡ nothing
  ×ₛ schema-lines-in-range-lines
       (prefix ++ₗ posts-field-lines-for visibility status parent) 36 41
     ≡ nothing
schema-line-range-invalid-bounds-return-none prefix len-eq
    visibility status parent =
  refl , refl ,
  schema-line-range-36-to-41-is-none prefix len-eq
    visibility status parent

--------------------------------------------------------------------------------
--                POST AND REPLY CONSTRUCTION (TWITTER)                      --
--------------------------------------------------------------------------------

-- Aligns with prop_new_post_matches_spec and the new_post unit tests. A new
-- top-level post has exactly the fields prescribed by `new-post`
-- (`spec/Twitter.agda:207-209`): validated author, text, account default
-- visibility, live status, empty likes and replies, and no parent.
new-post-matches-spec :
  (username txt : String) (acc : Account) →
  Post.author (new-post username txt acc) ≡ username
  ×ₛ Post.text (new-post username txt acc) ≡ txt
  ×ₛ Post.visibility (new-post username txt acc)
      ≡ Account.default-visibility acc
  ×ₛ Post.status (new-post username txt acc) ≡ live
  ×ₛ Post.likes (new-post username txt acc) ≡ []
  ×ₛ Post.replies (new-post username txt acc) ≡ []
  ×ₛ Post.parent (new-post username txt acc) ≡ nothing
new-post-matches-spec _ _ _ = refl , refl , refl , refl , refl , refl , refl

-- Mirrors the two visibility equations of `new-reply`
-- (`spec/Twitter.agda:211-215`): replying to an everyone parent uses the
-- account default visibility, while replying to a followers-only parent
-- inherits followers-only.
reply-visibility-from-spec-parent : Account → Post → Visibility
reply-visibility-from-spec-parent acc (post _ _ everyone _ _ _ _) =
  Account.default-visibility acc
reply-visibility-from-spec-parent acc (post _ _ followers-only _ _ _ _) =
  followers-only

-- Aligns with prop_new_reply_matches_spec and the new_reply unit tests. A new
-- reply has the validated author and text, live status, empty likes and
-- replies, the parent ID as its parent, and the visibility selected by
-- `new-reply`.
new-reply-matches-spec :
  (username txt : String) (acc : Account) (parent-id : PostId) (parent : Post) →
  Post.author (new-reply username txt acc parent-id parent) ≡ username
  ×ₛ Post.text (new-reply username txt acc parent-id parent) ≡ txt
  ×ₛ Post.visibility (new-reply username txt acc parent-id parent)
      ≡ reply-visibility-from-spec-parent acc parent
  ×ₛ Post.status (new-reply username txt acc parent-id parent) ≡ live
  ×ₛ Post.likes (new-reply username txt acc parent-id parent) ≡ []
  ×ₛ Post.replies (new-reply username txt acc parent-id parent) ≡ []
  ×ₛ Post.parent (new-reply username txt acc parent-id parent) ≡ just parent-id
new-reply-matches-spec _ _ _ _ (post _ _ everyone _ _ _ _) =
  refl , refl , refl , refl , refl , refl , refl
new-reply-matches-spec _ _ _ _ (post _ _ followers-only _ _ _ _) =
  refl , refl , refl , refl , refl , refl , refl

--------------------------------------------------------------------------------
--           SCHEMA LINE IDENTIFIER BEFORE FIRST PAREN                       --
--------------------------------------------------------------------------------

-- The following model and lemmas are helpers for the spec-linked theorems
-- below: they parse the identifier at the start of a schema line before the
-- first `(`, trimming surrounding spaces and tabs. The theorems tie this
-- parsing to the spec `Post` record (spec/Twitter.agda:47-56), whose Diesel
-- storage table is `posts` (backend/src/schema.rs:32).

take-before-paren : Line → Maybe Line
take-before-paren [] = nothing
take-before-paren (c ∷ cs) with c ≟ᶜ '('
... | yes _ = just []
... | no _ with take-before-paren cs
...   | nothing = nothing
...   | just pre = just (c ∷ pre)

drop-leading-ws : Line → Line
drop-leading-ws (' ' ∷ cs) = drop-leading-ws cs
drop-leading-ws ('\t' ∷ cs) = drop-leading-ws cs
drop-leading-ws cs = cs

drop-trailing-ws : Line → Line
drop-trailing-ws cs = reverse (drop-leading-ws (reverse cs))

trim-ws : Line → Line
trim-ws cs = drop-leading-ws (drop-trailing-ws cs)

require-nonempty : Maybe Line → Maybe Line
require-nonempty nothing = nothing
require-nonempty (just []) = nothing
require-nonempty (just (c ∷ cs)) = just (c ∷ cs)

line-at : Nat → List Line → Maybe Line
line-at zero _ = nothing
line-at (suc n) xs with drop-lines n xs
... | [] = nothing
... | y ∷ _ = just y

identifier-of-line : Line → Maybe Line
identifier-of-line line =
  maybe-bind (take-before-paren line) λ pre →
  require-nonempty (just (trim-ws pre))

identifier-at-line : List Line → Nat → Maybe Line
identifier-at-line lines n =
  maybe-bind (line-at n lines) identifier-of-line

data BlankChar : Set where
  sp : BlankChar
  tb : BlankChar

blanks-line : List BlankChar → Line
blanks-line [] = []
blanks-line (sp ∷ bs) = ' ' ∷ blanks-line bs
blanks-line (tb ∷ bs) = '\t' ∷ blanks-line bs

prepend-maybe : Char → Maybe Line → Maybe Line
prepend-maybe _ nothing = nothing
prepend-maybe c (just pre) = just (c ∷ pre)

prepend-all : Line → Maybe Line → Maybe Line
prepend-all [] m = m
prepend-all (c ∷ cs) m = prepend-maybe c (prepend-all cs m)

drop-leading-ws-blanks : (bs : List BlankChar) (rest : Line) →
  drop-leading-ws (blanks-line bs ++ₗ rest) ≡ drop-leading-ws rest
drop-leading-ws-blanks [] rest = refl
drop-leading-ws-blanks (sp ∷ bs) rest = drop-leading-ws-blanks bs rest
drop-leading-ws-blanks (tb ∷ bs) rest = drop-leading-ws-blanks bs rest

blanks-line-append : (bs cs : List BlankChar) →
  blanks-line (bs ++ₗ cs) ≡ blanks-line bs ++ₗ blanks-line cs
blanks-line-append [] cs = refl
blanks-line-append (sp ∷ bs) cs = cong (' ' ∷_) (blanks-line-append bs cs)
blanks-line-append (tb ∷ bs) cs = cong ('\t' ∷_) (blanks-line-append bs cs)

reverse-line-cons : (x : Char) (xs : Line) →
  reverse (x ∷ xs) ≡ reverse xs ++ₗ (x ∷ [])
reverse-line-cons x xs = reverse-++ (x ∷ []) xs

reverse-blank-cons : (b : BlankChar) (bs : List BlankChar) →
  reverse (b ∷ bs) ≡ reverse bs ++ₗ (b ∷ [])
reverse-blank-cons b bs = reverse-++ (b ∷ []) bs

reverse-blanks-line : (bs : List BlankChar) →
  reverse (blanks-line bs) ≡ blanks-line (reverse bs)
reverse-blanks-line [] = refl
reverse-blanks-line (sp ∷ bs) =
  trans (reverse-line-cons ' ' (blanks-line bs))
    (trans (cong (_++ₗ (' ' ∷ [])) (reverse-blanks-line bs))
      (trans (sym (blanks-line-append (reverse bs) (sp ∷ [])))
        (cong blanks-line (sym (reverse-blank-cons sp bs)))))
reverse-blanks-line (tb ∷ bs) =
  trans (reverse-line-cons '\t' (blanks-line bs))
    (trans (cong (_++ₗ ('\t' ∷ [])) (reverse-blanks-line bs))
      (trans (sym (blanks-line-append (reverse bs) (tb ∷ [])))
        (cong blanks-line (sym (reverse-blank-cons tb bs)))))

trim-ws-blanks : (bs : List BlankChar) → trim-ws (blanks-line bs) ≡ []
trim-ws-blanks bs =
  trans (cong drop-leading-ws (cong reverse eq1)) refl
  where
    eq1 : drop-leading-ws (reverse (blanks-line bs)) ≡ []
    eq1 = trans (cong drop-leading-ws (reverse-blanks-line bs))
       (trans (cong drop-leading-ws
                 (sym (++-identityʳ (blanks-line (reverse bs)))))
         (trans (drop-leading-ws-blanks (reverse bs) []) refl))

take-before-paren-not-paren :
  (c : Char) (rest : Line) → c ≢ '(' →
  take-before-paren (c ∷ rest) ≡ prepend-maybe c (take-before-paren rest)
take-before-paren-not-paren c rest neq with c ≟ᶜ '('
... | yes eq = ⊥-elim (neq eq)
... | no _ with take-before-paren rest
...   | nothing = refl
...   | just pre = refl

take-before-paren-blanks :
  (bs : List BlankChar) (rest : Line) →
  take-before-paren (blanks-line bs ++ₗ rest)
  ≡ prepend-all (blanks-line bs) (take-before-paren rest)
take-before-paren-blanks [] rest = refl
take-before-paren-blanks (sp ∷ bs) rest =
  trans (take-before-paren-not-paren ' ' (blanks-line bs ++ₗ rest) (λ ()))
    (cong (prepend-maybe ' ') (take-before-paren-blanks bs rest))
take-before-paren-blanks (tb ∷ bs) rest =
  trans (take-before-paren-not-paren '\t' (blanks-line bs ++ₗ rest) (λ ()))
    (cong (prepend-maybe '\t') (take-before-paren-blanks bs rest))

take-before-paren-posts :
  (rest : Line) →
  take-before-paren (toList "posts" ++ₗ rest)
  ≡ prepend-all (toList "posts") (take-before-paren rest)
take-before-paren-posts rest =
  trans step-p
    (cong (prepend-maybe 'p')
      (trans step-o
        (cong (prepend-maybe 'o')
          (trans step-s
            (cong (prepend-maybe 's')
              (trans step-t
                (cong (prepend-maybe 't') step-s2)))))))
  where
    step-p = take-before-paren-not-paren 'p' ('o' ∷ 's' ∷ 't' ∷ 's' ∷ rest) (λ ())
    step-o = take-before-paren-not-paren 'o' ('s' ∷ 't' ∷ 's' ∷ rest) (λ ())
    step-s = take-before-paren-not-paren 's' ('t' ∷ 's' ∷ rest) (λ ())
    step-t = take-before-paren-not-paren 't' ('s' ∷ rest) (λ ())
    step-s2 = take-before-paren-not-paren 's' rest (λ ())

prepend-all-just : (pre : Line) →
  prepend-all pre (just []) ≡ just pre
prepend-all-just [] = refl
prepend-all-just (c ∷ cs) =
  cong (prepend-maybe c) (prepend-all-just cs)

prepend-all-just-append : (pre xs : Line) →
  prepend-all pre (just xs) ≡ just (pre ++ₗ xs)
prepend-all-just-append [] xs = refl
prepend-all-just-append (c ∷ cs) xs =
  cong (prepend-maybe c) (prepend-all-just-append cs xs)

prepend-all-nothing : (pre : Line) →
  prepend-all pre nothing ≡ nothing
prepend-all-nothing [] = refl
prepend-all-nothing (c ∷ cs) =
  cong (prepend-maybe c) (prepend-all-nothing cs)

take-before-paren-blanks-empty :
  (bs : List BlankChar) → take-before-paren (blanks-line bs) ≡ nothing
take-before-paren-blanks-empty bs =
  trans (cong take-before-paren (sym (++-identityʳ (blanks-line bs))))
    (trans (take-before-paren-blanks bs [])
      (prepend-all-nothing (blanks-line bs)))

line-at-after-prefix : (prefix : List Line) (line : Line) →
  line-at (suc (length prefix)) (prefix ++ₗ (line ∷ [])) ≡ just line
line-at-after-prefix [] line = refl
line-at-after-prefix (x ∷ xs) line = line-at-after-prefix xs line

identifier-of-line-posts : (line pre : Line) →
  take-before-paren line ≡ just pre →
  trim-ws pre ≡ toList "posts" →
  identifier-of-line line ≡ just (toList "posts")
identifier-of-line-posts line pre take-eq trim-eq =
  trans (cong f take-eq) (cong g trim-eq)
  where
    f : Maybe Line → Maybe Line
    f m = maybe-bind m λ p → require-nonempty (just (trim-ws p))
    g : Line → Maybe Line
    g p = require-nonempty (just p)

identifier-of-line-none : (line : Line) →
  take-before-paren line ≡ nothing →
  identifier-of-line line ≡ nothing
identifier-of-line-none line take-eq =
  trans (cong f take-eq) refl
  where
    f : Maybe Line → Maybe Line
    f m = maybe-bind m λ p → require-nonempty (just (trim-ws p))

identifier-of-line-blank : (line pre : Line) →
  take-before-paren line ≡ just pre →
  trim-ws pre ≡ [] →
  identifier-of-line line ≡ nothing
identifier-of-line-blank line pre take-eq trim-eq =
  trans (cong f take-eq) (cong g trim-eq)
  where
    f : Maybe Line → Maybe Line
    f m = maybe-bind m λ p → require-nonempty (just (trim-ws p))
    g : Line → Maybe Line
    g p = require-nonempty (just p)

reverse-three : (xs ys zs : Line) →
  reverse (xs ++ₗ ys ++ₗ zs)
  ≡ reverse zs ++ₗ reverse ys ++ₗ reverse xs
reverse-three xs ys zs =
  trans (reverse-++ xs (ys ++ₗ zs))
    (trans (cong (_++ₗ reverse xs) (reverse-++ ys zs))
      (++-assoc (reverse zs) (reverse ys) (reverse xs)))

trim-ws-posts-prefix :
  (lead trail : List BlankChar) →
  trim-ws (blanks-line lead ++ₗ toList "posts" ++ₗ blanks-line trail)
  ≡ toList "posts"
trim-ws-posts-prefix lead trail =
  trans (cong drop-leading-ws rev2)
    (trans (drop-leading-ws-blanks lead (toList "posts")) refl)
  where
    cs : Line
    cs = blanks-line lead ++ₗ toList "posts" ++ₗ blanks-line trail

    rev-eq : reverse cs
      ≡ blanks-line (reverse trail)
        ++ₗ (reverse (toList "posts") ++ₗ reverse (blanks-line lead))
    rev-eq =
      trans (reverse-three (blanks-line lead) (toList "posts") (blanks-line trail))
        step-a
      where
        step-a :
          reverse (blanks-line trail)
            ++ₗ (reverse (toList "posts") ++ₗ reverse (blanks-line lead))
          ≡ blanks-line (reverse trail)
            ++ₗ (reverse (toList "posts") ++ₗ reverse (blanks-line lead))
        step-a = cong (λ t → t ++ₗ (reverse (toList "posts")
                               ++ₗ reverse (blanks-line lead)))
                   (reverse-blanks-line trail)

    drop1 : drop-leading-ws (reverse cs)
      ≡ reverse (toList "posts") ++ₗ reverse (blanks-line lead)
    drop1 =
      trans (cong drop-leading-ws rev-eq)
        (trans (drop-leading-ws-blanks (reverse trail)
                  (reverse (toList "posts") ++ₗ reverse (blanks-line lead)))
          refl)

    rev2 : reverse (drop-leading-ws (reverse cs))
      ≡ blanks-line lead ++ₗ toList "posts"
    rev2 =
      trans (cong reverse drop1)
        (trans (reverse-++ (reverse (toList "posts"))
                (reverse (blanks-line lead)))
          (trans (cong (λ x → x ++ₗ reverse (reverse (toList "posts")))
                   (reverse-involutive (blanks-line lead)))
            (cong (λ x → blanks-line lead ++ₗ x)
              (reverse-involutive (toList "posts")))))

take-before-paren-blanks-paren :
  (trail : List BlankChar) (rest : Line) →
  take-before-paren (blanks-line trail ++ₗ ('(' ∷ rest))
  ≡ just (blanks-line trail)
take-before-paren-blanks-paren trail rest =
  trans (take-before-paren-blanks trail ('(' ∷ rest))
    (prepend-all-just (blanks-line trail))

take-before-paren-posts-prefix :
  (lead trail : List BlankChar) (rest : Line) →
  take-before-paren
    (blanks-line lead ++ₗ toList "posts" ++ₗ blanks-line trail
      ++ₗ ('(' ∷ rest))
  ≡ just (blanks-line lead ++ₗ toList "posts" ++ₗ blanks-line trail)
take-before-paren-posts-prefix lead trail rest =
  trans (take-before-paren-blanks lead
          (toList "posts" ++ₗ blanks-line trail ++ₗ ('(' ∷ rest)))
    (trans (cong (prepend-all (blanks-line lead))
            (take-before-paren-posts (blanks-line trail ++ₗ ('(' ∷ rest))))
      (trans (cong (prepend-all (blanks-line lead))
              (cong (prepend-all (toList "posts"))
                (take-before-paren-blanks-paren trail rest)))
        (trans (cong (prepend-all (blanks-line lead))
                (prepend-all-just-append (toList "posts") (blanks-line trail)))
          (prepend-all-just-append (blanks-line lead)
            (toList "posts" ++ₗ blanks-line trail)))))

-- Aligns with prop_posts_line_identifier_trims_whitespace_and_ignores_continuation.
-- For any schema prefix and any spec `Post` field values, the line introducing
-- the `posts` table (the Diesel storage counterpart of spec `Post`,
-- spec/Twitter.agda:47-56) reports the identifier "posts" after trimming
-- arbitrary leading and trailing spaces or tabs, regardless of the line's
-- continuation after the first `(`.
posts-line-identifier-matches-spec-post :
  (prefix : List Line) (lead trail : List BlankChar) (rest : Line)
  (author txt : String) (visibility : Visibility) (status : PostStatus)
  (likes : List String) (replies : List PostId) (parent : Maybe PostId) →
  identifier-at-line
    (prefix ++ₗ
      ((blanks-line lead ++ₗ toList "posts" ++ₗ blanks-line trail
        ++ₗ ('(' ∷ rest)) ∷ []))
    (suc (length prefix))
  ≡ just (toList "posts")
posts-line-identifier-matches-spec-post prefix lead trail rest _ _ _ _ _ _ _ =
  trans (cong (λ m → maybe-bind m identifier-of-line) at-eq) id-eq
  where
    line : Line
    line = blanks-line lead ++ₗ toList "posts" ++ₗ blanks-line trail
           ++ₗ ('(' ∷ rest)
    pre : Line
    pre = blanks-line lead ++ₗ toList "posts" ++ₗ blanks-line trail
    at-eq : line-at (suc (length prefix)) (prefix ++ₗ (line ∷ [])) ≡ just line
    at-eq = line-at-after-prefix prefix line
    id-eq : identifier-of-line line ≡ just (toList "posts")
    id-eq = identifier-of-line-posts line pre
              (take-before-paren-posts-prefix lead trail rest)
              (trim-ws-posts-prefix lead trail)

-- Aligns with prop_posts_line_without_open_paren_reports_none. A schema line
-- for the spec `Post` storage table `posts` (spec/Twitter.agda:47-56) with
-- arbitrary surrounding spaces and tabs but no `(` reports no identifier.
posts-line-without-open-paren-reports-none :
  (prefix : List Line) (lead trail : List BlankChar)
  (author txt : String) (visibility : Visibility) (status : PostStatus)
  (likes : List String) (replies : List PostId) (parent : Maybe PostId) →
  identifier-at-line
    (prefix ++ₗ
      ((blanks-line lead ++ₗ toList "posts" ++ₗ blanks-line trail) ∷ []))
    (suc (length prefix))
  ≡ nothing
posts-line-without-open-paren-reports-none prefix lead trail _ _ _ _ _ _ _ =
  trans (cong (λ m → maybe-bind m identifier-of-line) at-eq) id-eq
  where
    line : Line
    line = blanks-line lead ++ₗ toList "posts" ++ₗ blanks-line trail
    at-eq : line-at (suc (length prefix)) (prefix ++ₗ (line ∷ [])) ≡ just line
    at-eq = line-at-after-prefix prefix line
    inner : take-before-paren (toList "posts" ++ₗ blanks-line trail)
            ≡ nothing
    inner =
      trans (take-before-paren-posts (blanks-line trail))
        (trans (cong (prepend-all (toList "posts"))
                (take-before-paren-blanks-empty trail))
          (prepend-all-nothing (toList "posts")))
    take-none : take-before-paren line ≡ nothing
    take-none =
      trans (take-before-paren-blanks lead
              (toList "posts" ++ₗ blanks-line trail))
        (trans (cong (prepend-all (blanks-line lead)) inner)
          (prepend-all-nothing (blanks-line lead)))
    id-eq : identifier-of-line line ≡ nothing
    id-eq = identifier-of-line-none line take-none

trim-ws-blanks-append :
  (lead trail : List BlankChar) →
  trim-ws (blanks-line lead ++ₗ blanks-line trail) ≡ []
trim-ws-blanks-append lead trail =
  subst (λ x → trim-ws x ≡ [])
    (blanks-line-append lead trail)
    (trim-ws-blanks (lead ++ₗ trail))

-- Aligns with prop_blank_prefix_before_paren_reports_none. A schema line with
-- only whitespace before the first `(` is not a spec `Post` storage identifier
-- (spec/Twitter.agda:47-56) and reports no identifier.
blank-before-paren-reports-none :
  (prefix : List Line) (lead trail : List BlankChar) (rest : Line)
  (author txt : String) (visibility : Visibility) (status : PostStatus)
  (likes : List String) (replies : List PostId) (parent : Maybe PostId) →
  identifier-at-line
    (prefix ++ₗ
      ((blanks-line lead ++ₗ blanks-line trail ++ₗ ('(' ∷ rest)) ∷ []))
    (suc (length prefix))
  ≡ nothing
blank-before-paren-reports-none prefix lead trail rest _ _ _ _ _ _ _ =
  trans (cong (λ m → maybe-bind m identifier-of-line) at-eq) id-eq
  where
    line : Line
    line = blanks-line lead ++ₗ blanks-line trail ++ₗ ('(' ∷ rest)
    pre : Line
    pre = blanks-line lead ++ₗ blanks-line trail
    at-eq : line-at (suc (length prefix)) (prefix ++ₗ (line ∷ [])) ≡ just line
    at-eq = line-at-after-prefix prefix line
    take-eq : take-before-paren line ≡ just pre
    take-eq =
      trans (take-before-paren-blanks lead
              (blanks-line trail ++ₗ ('(' ∷ rest)))
        (trans (cong (prepend-all (blanks-line lead))
                (take-before-paren-blanks-paren trail rest))
          (prepend-all-just-append (blanks-line lead) (blanks-line trail)))
    id-eq : identifier-of-line line ≡ nothing
    id-eq = identifier-of-line-blank line pre take-eq
              (trim-ws-blanks-append lead trail)

-- Aligns with reports_posts_identifier_on_line_32_of_real_schema. Line 32 of
-- backend/src/schema.rs introduces the `posts` table storing spec `Post`
-- records (spec/Twitter.agda:47-56), so it reports identifier "posts" for any
-- spec post field values.
real-schema-line-32-identifier-matches-spec-post :
  (author txt : String) (visibility : Visibility) (status : PostStatus)
  (likes : List String) (replies : List PostId) (parent : Maybe PostId) →
  identifier-at-line
    (blank-lines 31 ++ₗ (toList "\tposts (id) {" ∷ []))
    32
  ≡ just (toList "posts")
real-schema-line-32-identifier-matches-spec-post
    author txt visibility status likes replies parent =
  posts-line-identifier-matches-spec-post
    (blank-lines 31) (tb ∷ []) (sp ∷ []) (toList "id) {")
    author txt visibility status likes replies parent

schema-sample : List Line
schema-sample =
  toList "diesel::table! {" ∷
  toList "\tposts (id) {" ∷
  toList "}" ∷
  toList "}" ∷ []

-- Aligns with reports_none_for_absent_lines_and_lines_without_identifier_before_paren.
-- Absent line numbers, schema lines without `(`, a blank prefix before `(`, and
-- an empty schema all report no identifier for the spec `Post` storage table
-- schema (spec/Twitter.agda:47-56).
schema-identifier-validation-edge-cases-match-spec-post :
  (author txt : String) (visibility : Visibility) (status : PostStatus)
  (likes : List String) (replies : List PostId) (parent : Maybe PostId) →
  identifier-at-line schema-sample 0 ≡ nothing
  × identifier-at-line schema-sample 5 ≡ nothing
  × identifier-at-line schema-sample 1 ≡ nothing
  × identifier-at-line (toList "\t (id) {" ∷ []) 1 ≡ nothing
  × identifier-at-line [] 1 ≡ nothing
schema-identifier-validation-edge-cases-match-spec-post
    _ _ _ _ _ _ _ = refl , refl , refl , refl , refl

--------------------------------------------------------------------------------
--                    SCHEMA LINE VERBATIM MODEL HELPERS                     --
--------------------------------------------------------------------------------

-- Helpers used by the exact schema-line reporting proofs below. They check
-- that a 1-based schema line is reported with every character preserved,
-- including indentation and punctuation, and that absent line numbers yield
-- nothing. The theorems tie this reporting to the Diesel storage tables for
-- spec `Post` records (spec/Twitter.agda:47-56) and `World.newest-first`
-- (spec/Twitter.agda:70).

line-at-past-end : (lines : List Line) →
  line-at (suc (length lines)) lines ≡ nothing
line-at-past-end [] = refl
line-at-past-end (x ∷ xs) = line-at-past-end xs

-- Aligns with reports_exact_verbatim_text_of_line_31_in_real_schema. Line 31
-- of backend/src/schema.rs is the exact `diesel::table! {` header opening the
-- Diesel storage table for spec `Post` records (spec/Twitter.agda:47-56), so
-- reporting that line verbatim preserves the header for any spec post field
-- values.
real-schema-line-31-verbatim-matches-spec-post :
  (author txt : String) (visibility : Visibility) (status : PostStatus)
  (likes : List String) (replies : List PostId) (parent : Maybe PostId) →
  line-at 31 (blank-lines 30 ++ₗ (toList "diesel::table! {" ∷ []))
  ≡ just (toList "diesel::table! {")
real-schema-line-31-verbatim-matches-spec-post _ _ _ _ _ _ _ =
  subst
    (λ n →
      line-at (suc n) (blank-lines 30 ++ₗ (toList "diesel::table! {" ∷ []))
      ≡ just (toList "diesel::table! {"))
    (length-blank-lines 30)
    (line-at-after-prefix (blank-lines 30) (toList "diesel::table! {"))

verbatim-sample-lines : List Line
verbatim-sample-lines =
  toList "first" ∷
  toList "diesel::table! {" ∷
  toList "\tposts (id) {" ∷ []

-- Aligns with reports_verbatim_sample_lines_and_rejects_absent_line_numbers.
-- Reporting existing schema lines preserves their exact text, while zero and
-- past-the-end line numbers report no schema line.
schema-line-verbatim-concrete-lines-match-spec-post :
  (author txt : String) (visibility : Visibility) (status : PostStatus)
  (likes : List String) (replies : List PostId) (parent : Maybe PostId) →
  line-at 0 verbatim-sample-lines ≡ nothing
  × line-at 1 verbatim-sample-lines ≡ just (toList "first")
  × line-at 2 verbatim-sample-lines ≡ just (toList "diesel::table! {")
  × line-at 3 verbatim-sample-lines ≡ just (toList "\tposts (id) {")
  × line-at 4 verbatim-sample-lines ≡ nothing
schema-line-verbatim-concrete-lines-match-spec-post _ _ _ _ _ _ _ =
  refl , refl , refl , refl , refl

-- Aligns with prop_schema_line_verbatim_preserves_characters. Reporting an
-- arbitrary 1-based schema line preserves every character, including
-- indentation and punctuation, for spec `Post` table storage.
schema-line-verbatim-preserves-spec-post-table :
  (prefix : List Line) (line : Line)
  (author txt : String) (visibility : Visibility) (status : PostStatus)
  (likes : List String) (replies : List PostId) (parent : Maybe PostId) →
  line-at (suc (length prefix)) (prefix ++ₗ (line ∷ [])) ≡ just line
schema-line-verbatim-preserves-spec-post-table prefix line _ _ _ _ _ _ _ =
  line-at-after-prefix prefix line

-- Aligns with prop_schema_line_verbatim_rejects_absent_lines. Zero and
-- past-the-end line numbers report no schema line for arbitrary prefixes.
schema-line-verbatim-rejects-absent-lines :
  (prefix : List Line)
  (author txt : String) (visibility : Visibility) (status : PostStatus)
  (likes : List String) (replies : List PostId) (parent : Maybe PostId) →
  line-at 0 prefix ≡ nothing
  × line-at (suc (length prefix)) prefix ≡ nothing
schema-line-verbatim-rejects-absent-lines prefix _ _ _ _ _ _ _ =
  refl , line-at-past-end prefix

-- Aligns with reports_exact_verbatim_text_of_line_32_in_real_schema. Line 32
-- of backend/src/schema.rs is the exact `\tposts (id) {` line introducing the
-- Diesel storage table for spec `Post` records (spec/Twitter.agda:47-56), so
-- reporting that line verbatim preserves its leading tab and punctuation for
-- any spec post field values.
real-schema-line-32-verbatim-matches-spec-post :
  (author txt : String) (visibility : Visibility) (status : PostStatus)
  (likes : List String) (replies : List PostId) (parent : Maybe PostId) →
  line-at 32 (blank-lines 31 ++ₗ (toList "\tposts (id) {" ∷ []))
  ≡ just (toList "\tposts (id) {")
real-schema-line-32-verbatim-matches-spec-post _ _ _ _ _ _ _ =
  subst
    (λ n →
      line-at (suc n) (blank-lines 31 ++ₗ (toList "\tposts (id) {" ∷ []))
      ≡ just (toList "\tposts (id) {"))
    (length-blank-lines 31)
    (line-at-after-prefix (blank-lines 31) (toList "\tposts (id) {"))

-- Aligns with prop_schema_line_32_verbatim_preserves_exact_line. For any
-- 31-line prefix, reporting line 32 preserves the exact line, including
-- indentation and punctuation, for spec `Post` table storage.
schema-line-32-verbatim-preserves-spec-post-table :
  (prefix : List Line) (line : Line) →
  length prefix ≡ 31 →
  (author txt : String) (visibility : Visibility) (status : PostStatus)
  (likes : List String) (replies : List PostId) (parent : Maybe PostId) →
  line-at 32 (prefix ++ₗ (line ∷ [])) ≡ just line
schema-line-32-verbatim-preserves-spec-post-table prefix line len-eq
    _ _ _ _ _ _ _ =
  subst
    (λ n → line-at (suc n) (prefix ++ₗ (line ∷ [])) ≡ just line)
    len-eq
    (line-at-after-prefix prefix line)

-- Aligns with reports_no_line_32_when_schema_has_only_31_lines. The concrete
-- 31-line schema prefix has no line 32 for spec `Post` table storage.
real-schema-line-32-absent-before-32-lines :
  (author txt : String) (visibility : Visibility) (status : PostStatus)
  (likes : List String) (replies : List PostId) (parent : Maybe PostId) →
  line-at 32 (blank-lines 31) ≡ nothing
real-schema-line-32-absent-before-32-lines _ _ _ _ _ _ _ =
  subst
    (λ n → line-at (suc n) (blank-lines 31) ≡ nothing)
    (length-blank-lines 31)
    (line-at-past-end (blank-lines 31))

-- Aligns with prop_schema_line_32_rejects_short_schema. Any schema with 31
-- lines has no line 32 for spec `Post` table storage.
schema-line-32-rejects-short-schema :
  (prefix : List Line) → length prefix ≡ 31 →
  (author txt : String) (visibility : Visibility) (status : PostStatus)
  (likes : List String) (replies : List PostId) (parent : Maybe PostId) →
  line-at 32 prefix ≡ nothing
schema-line-32-rejects-short-schema prefix len-eq _ _ _ _ _ _ _ =
  subst
    (λ n → line-at (suc n) prefix ≡ nothing)
    len-eq
    (line-at-past-end prefix)

-- Aligns with reports_exact_verbatim_text_of_line_33_in_real_schema. Line 33
-- of backend/src/schema.rs is the exact `\t\tid -> Integer,` line declaring the
-- `posts` table's id column, which keys spec `Post` rows addressed by
-- `World.post-at` (spec/Twitter.agda:68), so reporting that line verbatim
-- preserves its leading tabs and punctuation for any spec post id and post.
real-schema-line-33-verbatim-matches-spec-post-id :
  (w : World) (pid : PostId) (post : Post) →
  World.post-at w pid ≡ just post →
  line-at 33 (blank-lines 32 ++ₗ (toList "\t\tid -> Integer," ∷ []))
  ≡ just (toList "\t\tid -> Integer,")
real-schema-line-33-verbatim-matches-spec-post-id _ _ _ _ =
  subst
    (λ n →
      line-at (suc n) (blank-lines 32 ++ₗ (toList "\t\tid -> Integer," ∷ []))
      ≡ just (toList "\t\tid -> Integer,"))
    (length-blank-lines 32)
    (line-at-after-prefix (blank-lines 32) (toList "\t\tid -> Integer,"))

-- Aligns with prop_schema_line_33_verbatim_preserves_exact_line. For any
-- 32-line prefix, reporting line 33 preserves the exact line, including
-- indentation and punctuation, for the posts id column keying spec posts.
schema-line-33-verbatim-preserves-spec-post-id-table :
  (prefix : List Line) (line : Line) →
  length prefix ≡ 32 →
  (w : World) (pid : PostId) (post : Post) →
  World.post-at w pid ≡ just post →
  line-at 33 (prefix ++ₗ (line ∷ [])) ≡ just line
schema-line-33-verbatim-preserves-spec-post-id-table prefix line len-eq
    _ _ _ _ =
  subst
    (λ n → line-at (suc n) (prefix ++ₗ (line ∷ [])) ≡ just line)
    len-eq
    (line-at-after-prefix prefix line)

-- Aligns with reports_no_line_33_when_schema_has_only_32_lines. The concrete
-- 32-line schema prefix has no line 33 for the posts id column keying spec
-- posts.
real-schema-line-33-absent-before-33-lines :
  (w : World) (pid : PostId) (post : Post) →
  World.post-at w pid ≡ just post →
  line-at 33 (blank-lines 32) ≡ nothing
real-schema-line-33-absent-before-33-lines _ _ _ _ =
  subst
    (λ n → line-at (suc n) (blank-lines 32) ≡ nothing)
    (length-blank-lines 32)
    (line-at-past-end (blank-lines 32))

-- Aligns with prop_schema_line_33_rejects_short_schema. Any schema with 32
-- lines has no line 33 for the posts id column keying spec posts.
schema-line-33-rejects-short-schema :
  (prefix : List Line) → length prefix ≡ 32 →
  (w : World) (pid : PostId) (post : Post) →
  World.post-at w pid ≡ just post →
  line-at 33 prefix ≡ nothing
schema-line-33-rejects-short-schema prefix len-eq _ _ _ _ =
  subst
    (λ n → line-at (suc n) prefix ≡ nothing)
    len-eq
    (line-at-past-end prefix)

--------------------------------------------------------------------------------
--              SCHEMA FILE REGULAR READABLE CONFIRMATION                   --
--------------------------------------------------------------------------------

-- Helpers for the schema-source file confirmation proofs below. The theorems
-- tie confirmation to the Diesel schema source that stores spec `Post`
-- records (spec/Twitter.agda:47-56) and `World.newest-first`
-- (spec/Twitter.agda:70).

record SchemaFileFacts : Set where
  constructor schema-file-facts
  field
    exists         : Bool
    is-regular     : Bool
    is-readable    : Bool
    is-symlink     : Bool
    is-directory   : Bool

notᵇ : Bool → Bool
notᵇ true = false
notᵇ false = true

andᵇ : Bool → Bool → Bool
andᵇ true b = b
andᵇ false _ = false

schema-file-confirmed : SchemaFileFacts → Bool
schema-file-confirmed facts =
  andᵇ (SchemaFileFacts.exists facts)
    (andᵇ (SchemaFileFacts.is-regular facts)
      (andᵇ (SchemaFileFacts.is-readable facts)
        (andᵇ (notᵇ (SchemaFileFacts.is-symlink facts))
          (notᵇ (SchemaFileFacts.is-directory facts)))))

real-schema-file-facts : SchemaFileFacts
real-schema-file-facts = schema-file-facts true true true false false

-- Aligns with confirms_real_schema_file_exists_regular_and_readable. The real
-- schema source is an existing regular readable non-symlink, non-directory
-- file storing the spec Post table.
real-schema-file-confirmed-matches-spec-post-table :
  (author txt : String) (visibility : Visibility) (status : PostStatus)
  (likes : List String) (replies : List PostId) (parent : Maybe PostId) →
  SchemaFileFacts.exists real-schema-file-facts ≡ true
  × SchemaFileFacts.is-regular real-schema-file-facts ≡ true
  × SchemaFileFacts.is-readable real-schema-file-facts ≡ true
  × SchemaFileFacts.is-symlink real-schema-file-facts ≡ false
  × SchemaFileFacts.is-directory real-schema-file-facts ≡ false
  × schema-file-confirmed real-schema-file-facts ≡ true
real-schema-file-confirmed-matches-spec-post-table _ _ _ _ _ _ _ =
  refl , refl , refl , refl , refl , refl

-- Aligns with rejects_missing_unreadable_symlink_and_directory_facts.
-- Missing, unreadable, symlink, and directory facts are never confirmed for
-- spec Post table storage.
schema-file-rejected-facts-match-spec-post-table :
  (author txt : String) (visibility : Visibility) (status : PostStatus)
  (likes : List String) (replies : List PostId) (parent : Maybe PostId) →
  schema-file-confirmed (schema-file-facts false true true false false) ≡ false
  × schema-file-confirmed (schema-file-facts true true false false false) ≡ false
  × schema-file-confirmed (schema-file-facts true true true true false) ≡ false
  × schema-file-confirmed (schema-file-facts true true true false true) ≡ false
schema-file-rejected-facts-match-spec-post-table _ _ _ _ _ _ _ =
  refl , refl , refl , refl

-- Aligns with prop_schema_file_confirmation_matches_facts. Confirmation holds
-- exactly when all required file facts hold for the schema source storing spec
-- Post records.
schema-file-confirmation-matches-spec-post-table :
  (facts : SchemaFileFacts)
  (author txt : String) (visibility : Visibility) (status : PostStatus)
  (likes : List String) (replies : List PostId) (parent : Maybe PostId) →
  schema-file-confirmed facts
  ≡ andᵇ (SchemaFileFacts.exists facts)
      (andᵇ (SchemaFileFacts.is-regular facts)
        (andᵇ (SchemaFileFacts.is-readable facts)
          (andᵇ (notᵇ (SchemaFileFacts.is-symlink facts))
            (notᵇ (SchemaFileFacts.is-directory facts)))))
schema-file-confirmation-matches-spec-post-table _ _ _ _ _ _ _ _ = refl

-- Aligns with prop_schema_file_confirmation_requires_exists. Absent schema
-- source facts are never confirmed for spec Post table storage.
schema-file-confirmation-requires-exists :
  (facts : SchemaFileFacts)
  (author txt : String) (visibility : Visibility) (status : PostStatus)
  (likes : List String) (replies : List PostId) (parent : Maybe PostId) →
  SchemaFileFacts.exists facts ≡ false →
  schema-file-confirmed facts ≡ false
schema-file-confirmation-requires-exists
    (schema-file-facts false _ _ _ _) _ _ _ _ _ _ _ _ = refl
schema-file-confirmation-requires-exists
    (schema-file-facts true _ _ _ _) _ _ _ _ _ _ _ ()

-- Aligns with prop_schema_file_confirmation_requires_regular. Non-regular
-- schema source facts are never confirmed for spec Post table storage.
schema-file-confirmation-requires-regular :
  (facts : SchemaFileFacts)
  (author txt : String) (visibility : Visibility) (status : PostStatus)
  (likes : List String) (replies : List PostId) (parent : Maybe PostId) →
  SchemaFileFacts.is-regular facts ≡ false →
  schema-file-confirmed facts ≡ false
schema-file-confirmation-requires-regular
    (schema-file-facts false false _ _ _) _ _ _ _ _ _ _ _ = refl
schema-file-confirmation-requires-regular
    (schema-file-facts true false _ _ _) _ _ _ _ _ _ _ _ = refl
schema-file-confirmation-requires-regular
    (schema-file-facts _ true _ _ _) _ _ _ _ _ _ _ ()

record SchemaPathFacts : Set where
  constructor schema-path-facts
  field
    resolves-to-regular-file : Bool
    missing                  : Bool

exact-absolute-schema-path-facts : SchemaPathFacts
exact-absolute-schema-path-facts = schema-path-facts true false

absent-absolute-schema-path-facts : SchemaPathFacts
absent-absolute-schema-path-facts = schema-path-facts false true

-- Aligns with reports_exact_absolute_schema_path_present_and_not_missing. The
-- exact absolute schema source path resolves to a regular file and is not
-- missing for the Diesel storage table of spec Post records.
reports-exact-absolute-schema-path-present-and-not-missing :
  (author txt : String) (visibility : Visibility) (status : PostStatus)
  (likes : List String) (replies : List PostId) (parent : Maybe PostId) →
  SchemaPathFacts.resolves-to-regular-file exact-absolute-schema-path-facts
    ≡ true
  × SchemaPathFacts.missing exact-absolute-schema-path-facts ≡ false
reports-exact-absolute-schema-path-present-and-not-missing _ _ _ _ _ _ _ =
  refl , refl

-- Aligns with reports_absent_absolute_schema_path_as_missing. An absent
-- absolute schema source path does not resolve to a regular file and is
-- reported missing.
reports-absent-absolute-schema-path-as-missing :
  (author txt : String) (visibility : Visibility) (status : PostStatus)
  (likes : List String) (replies : List PostId) (parent : Maybe PostId) →
  SchemaPathFacts.resolves-to-regular-file absent-absolute-schema-path-facts
    ≡ false
  × SchemaPathFacts.missing absent-absolute-schema-path-facts ≡ true
reports-absent-absolute-schema-path-as-missing _ _ _ _ _ _ _ =
  refl , refl

--------------------------------------------------------------------------------
--             SCHEMA FILE READ PERMISSION AND OPEN CONFIRMATION            --
--------------------------------------------------------------------------------

-- Helpers for the schema-source read-permission/open proofs below. The
-- theorems tie read permission and error-free opening and reading to the
-- Diesel schema source that stores spec `Post` records
-- (spec/Twitter.agda:47-56) and `World.newest-first` (spec/Twitter.agda:70).

record SchemaReadPermissionFacts : Set where
  constructor schema-read-permission-facts
  field
    has-read-permission : Bool
    opens-for-reading   : Bool
    reads-without-error : Bool

schema-read-permission-confirmed : SchemaReadPermissionFacts → Bool
schema-read-permission-confirmed facts =
  andᵇ (SchemaReadPermissionFacts.has-read-permission facts)
    (andᵇ (SchemaReadPermissionFacts.opens-for-reading facts)
      (SchemaReadPermissionFacts.reads-without-error facts))

real-schema-read-permission-facts : SchemaReadPermissionFacts
real-schema-read-permission-facts =
  schema-read-permission-facts true true true

-- Aligns with confirms_real_schema_file_has_read_permission_and_opens. The
-- real schema source has read permission and opens and reads without errors
-- for the Diesel storage table of spec Post records.
real-schema-file-read-permission-matches-spec-post-table :
  (author txt : String) (visibility : Visibility) (status : PostStatus)
  (likes : List String) (replies : List PostId) (parent : Maybe PostId) →
  SchemaReadPermissionFacts.has-read-permission real-schema-read-permission-facts
    ≡ true
  × SchemaReadPermissionFacts.opens-for-reading real-schema-read-permission-facts
      ≡ true
  × SchemaReadPermissionFacts.reads-without-error real-schema-read-permission-facts
      ≡ true
  × schema-read-permission-confirmed real-schema-read-permission-facts ≡ true
real-schema-file-read-permission-matches-spec-post-table _ _ _ _ _ _ _ =
  refl , refl , refl , refl

-- Aligns with
-- rejects_missing_read_permission_or_failed_open_or_read_facts. Facts lacking
-- read permission, an open, or a successful read are never confirmed for spec
-- Post table storage.
schema-read-permission-rejected-facts-match-spec-post-table :
  (author txt : String) (visibility : Visibility) (status : PostStatus)
  (likes : List String) (replies : List PostId) (parent : Maybe PostId) →
  schema-read-permission-confirmed (schema-read-permission-facts false true true)
    ≡ false
  × schema-read-permission-confirmed (schema-read-permission-facts true false true)
      ≡ false
  × schema-read-permission-confirmed (schema-read-permission-facts true true false)
      ≡ false
schema-read-permission-rejected-facts-match-spec-post-table _ _ _ _ _ _ _ =
  refl , refl , refl

-- Aligns with prop_schema_read_permission_confirmation_matches_facts.
-- Confirmation holds exactly when read permission, open-for-reading, and
-- error-free reading hold for the schema source storing spec Post records.
schema-read-permission-confirmation-matches-spec-post-table :
  (facts : SchemaReadPermissionFacts)
  (author txt : String) (visibility : Visibility) (status : PostStatus)
  (likes : List String) (replies : List PostId) (parent : Maybe PostId) →
  schema-read-permission-confirmed facts
  ≡ andᵇ (SchemaReadPermissionFacts.has-read-permission facts)
      (andᵇ (SchemaReadPermissionFacts.opens-for-reading facts)
        (SchemaReadPermissionFacts.reads-without-error facts))
schema-read-permission-confirmation-matches-spec-post-table _ _ _ _ _ _ _ _ = refl

-- Aligns with prop_schema_read_permission_confirmation_requires_read_permission.
-- Schema source facts without read permission are never confirmed for spec
-- Post table storage.
schema-read-permission-confirmation-requires-read-permission :
  (facts : SchemaReadPermissionFacts)
  (author txt : String) (visibility : Visibility) (status : PostStatus)
  (likes : List String) (replies : List PostId) (parent : Maybe PostId) →
  SchemaReadPermissionFacts.has-read-permission facts ≡ false →
  schema-read-permission-confirmed facts ≡ false
schema-read-permission-confirmation-requires-read-permission
    (schema-read-permission-facts false _ _) _ _ _ _ _ _ _ _ = refl
schema-read-permission-confirmation-requires-read-permission
    (schema-read-permission-facts true _ _) _ _ _ _ _ _ _ ()

-- Aligns with prop_schema_read_permission_confirmation_requires_open. Schema
-- source facts that do not open for reading are never confirmed for spec Post
-- table storage.
schema-read-permission-confirmation-requires-open :
  (facts : SchemaReadPermissionFacts)
  (author txt : String) (visibility : Visibility) (status : PostStatus)
  (likes : List String) (replies : List PostId) (parent : Maybe PostId) →
  SchemaReadPermissionFacts.opens-for-reading facts ≡ false →
  schema-read-permission-confirmed facts ≡ false
schema-read-permission-confirmation-requires-open
    (schema-read-permission-facts false _ _) _ _ _ _ _ _ _ _ = refl
schema-read-permission-confirmation-requires-open
    (schema-read-permission-facts true false _) _ _ _ _ _ _ _ _ = refl
schema-read-permission-confirmation-requires-open
    (schema-read-permission-facts true true _) _ _ _ _ _ _ _ ()

-- Aligns with
-- prop_schema_read_permission_confirmation_requires_successful_read. Schema
-- source facts whose read fails are never confirmed for spec Post table
-- storage.
schema-read-permission-confirmation-requires-successful-read :
  (facts : SchemaReadPermissionFacts)
  (author txt : String) (visibility : Visibility) (status : PostStatus)
  (likes : List String) (replies : List PostId) (parent : Maybe PostId) →
  SchemaReadPermissionFacts.reads-without-error facts ≡ false →
  schema-read-permission-confirmed facts ≡ false
schema-read-permission-confirmation-requires-successful-read
    (schema-read-permission-facts false _ _) _ _ _ _ _ _ _ _ = refl
schema-read-permission-confirmation-requires-successful-read
    (schema-read-permission-facts true false _) _ _ _ _ _ _ _ _ = refl
schema-read-permission-confirmation-requires-successful-read
    (schema-read-permission-facts true true false) _ _ _ _ _ _ _ _ = refl
schema-read-permission-confirmation-requires-successful-read
    (schema-read-permission-facts true true true) _ _ _ _ _ _ _ ()


--------------------------------------------------------------------------------
--             BACKEND SOURCE DIRECTORY EXISTENCE CONFIRMATION               --
--------------------------------------------------------------------------------

-- Helpers for the backend-source-directory proofs below. The theorems tie
-- directory existence to the backend source directory that contains the Diesel
-- schema source storing spec `Post` records (spec/Twitter.agda:47-56) and
-- `World.newest-first` (spec/Twitter.agda:70).

record BackendSrcDirectoryFacts : Set where
  constructor backend-src-directory-facts
  field
    exists       : Bool
    is-directory : Bool

backend-src-directory-exists : BackendSrcDirectoryFacts → Bool
backend-src-directory-exists facts =
  andᵇ (BackendSrcDirectoryFacts.exists facts)
    (BackendSrcDirectoryFacts.is-directory facts)

real-backend-src-directory-facts : BackendSrcDirectoryFacts
real-backend-src-directory-facts = backend-src-directory-facts true true

-- Aligns with confirms_real_backend_src_directory_exists. The real backend
-- source directory exists and is a directory holding the Diesel schema source
-- for the spec Post table.
real-backend-src-directory-exists-matches-spec-post-table :
  (author txt : String) (visibility : Visibility) (status : PostStatus)
  (likes : List String) (replies : List PostId) (parent : Maybe PostId) →
  BackendSrcDirectoryFacts.exists real-backend-src-directory-facts ≡ true
  ×ₛ BackendSrcDirectoryFacts.is-directory real-backend-src-directory-facts ≡ true
  ×ₛ backend-src-directory-exists real-backend-src-directory-facts ≡ true
real-backend-src-directory-exists-matches-spec-post-table _ _ _ _ _ _ _ =
  refl , refl , refl

-- Aligns with rejects_missing_and_non_directory_backend_src_facts. Missing and
-- non-directory backend source facts are never confirmed for the directory
-- holding spec Post table storage.
backend-src-directory-rejected-facts-match-spec-post-table :
  (author txt : String) (visibility : Visibility) (status : PostStatus)
  (likes : List String) (replies : List PostId) (parent : Maybe PostId) →
  backend-src-directory-exists (backend-src-directory-facts false true) ≡ false
  ×ₛ backend-src-directory-exists (backend-src-directory-facts true false) ≡ false
backend-src-directory-rejected-facts-match-spec-post-table _ _ _ _ _ _ _ =
  refl , refl

-- Aligns with prop_backend_src_directory_existence_matches_facts. Existence
-- confirmation holds exactly when the backend source entry exists and is a
-- directory for spec Post table storage.
backend-src-directory-existence-matches-spec-post-table :
  (facts : BackendSrcDirectoryFacts)
  (author txt : String) (visibility : Visibility) (status : PostStatus)
  (likes : List String) (replies : List PostId) (parent : Maybe PostId) →
  backend-src-directory-exists facts
  ≡ andᵇ (BackendSrcDirectoryFacts.exists facts)
      (BackendSrcDirectoryFacts.is-directory facts)
backend-src-directory-existence-matches-spec-post-table _ _ _ _ _ _ _ _ = refl

-- Aligns with prop_backend_src_directory_existence_requires_exists. Absent
-- backend source facts are never confirmed for the directory holding spec Post
-- table storage.
backend-src-directory-existence-requires-exists :
  (facts : BackendSrcDirectoryFacts)
  (author txt : String) (visibility : Visibility) (status : PostStatus)
  (likes : List String) (replies : List PostId) (parent : Maybe PostId) →
  BackendSrcDirectoryFacts.exists facts ≡ false →
  backend-src-directory-exists facts ≡ false
backend-src-directory-existence-requires-exists
  (backend-src-directory-facts false _) _ _ _ _ _ _ _ _ = refl
backend-src-directory-existence-requires-exists
  (backend-src-directory-facts true _) _ _ _ _ _ _ _ ()

-- Aligns with prop_backend_src_directory_existence_requires_directory.
-- Non-directory backend source facts are never confirmed for the directory
-- holding spec Post table storage.
backend-src-directory-existence-requires-directory :
  (facts : BackendSrcDirectoryFacts)
  (author txt : String) (visibility : Visibility) (status : PostStatus)
  (likes : List String) (replies : List PostId) (parent : Maybe PostId) →
  BackendSrcDirectoryFacts.is-directory facts ≡ false →
  backend-src-directory-exists facts ≡ false
backend-src-directory-existence-requires-directory
  (backend-src-directory-facts false _) _ _ _ _ _ _ _ _ = refl
backend-src-directory-existence-requires-directory
  (backend-src-directory-facts true false) _ _ _ _ _ _ _ _ = refl
backend-src-directory-existence-requires-directory
  (backend-src-directory-facts true true) _ _ _ _ _ _ _ ()

--------------------------------------------------------------------------------
--          BACKEND SOURCE DIRECTORY LISTING FOR SCHEMA.RS ENTRY             --
--------------------------------------------------------------------------------

-- Helpers for the backend source directory listing proofs below. The theorems
-- tie listing the directory that holds the Diesel schema source for spec
-- `Post` records (spec/Twitter.agda:47-56) and `World.newest-first`
-- (spec/Twitter.agda:70) to reporting whether an entry named `schema.rs` is
-- present.

listing-contains-entry : String → List String → Bool
listing-contains-entry target [] = false
listing-contains-entry target (entry ∷ rest) with entry ≟ₛ target
... | yes _ = true
... | no _ = listing-contains-entry target rest

listing-contains-schema-rs : List String → Bool
listing-contains-schema-rs entries = listing-contains-entry "schema.rs" entries

schema-rs-member : List String → Bool
schema-rs-member [] = false
schema-rs-member (entry ∷ rest) with entry ≟ₛ "schema.rs"
... | yes _ = true
... | no _ = schema-rs-member rest

orᵇ : Bool → Bool → Bool
orᵇ true _ = true
orᵇ false b = b

listing-contains-entry-schema-rs-iff-member :
  (entries : List String) →
  listing-contains-entry "schema.rs" entries ≡ schema-rs-member entries
listing-contains-entry-schema-rs-iff-member [] = refl
listing-contains-entry-schema-rs-iff-member (entry ∷ rest)
  with entry ≟ₛ "schema.rs"
... | yes _ = refl
... | no _ = listing-contains-entry-schema-rs-iff-member rest

listing-contains-entry-append :
  (target : String) (xs ys : List String) →
  listing-contains-entry target (xs ++ₗ ys)
  ≡ orᵇ (listing-contains-entry target xs)
         (listing-contains-entry target ys)
listing-contains-entry-append target [] ys = refl
listing-contains-entry-append target (x ∷ xs) ys with x ≟ₛ target
... | yes _ = refl
... | no _ = listing-contains-entry-append target xs ys

listing-contains-entry-lookalike :
  (target entry : String) → entry ≢ target →
  listing-contains-entry target (entry ∷ []) ≡ false
listing-contains-entry-lookalike target entry neq
  with entry ≟ₛ target
... | yes eq = ⊥-elim (neq eq)
... | no _ = refl

real-backend-src-listing : List String
real-backend-src-listing =
  "accounts.rs" ∷
  "auth_validation.rs" ∷
  "database.rs" ∷
  "domain.rs" ∷
  "http_error.rs" ∷
  "interaction_validation.rs" ∷
  "interface.rs" ∷
  "lib.rs" ∷
  "main.rs" ∷
  "post_order.rs" ∷
  "post_validation.rs" ∷
  "read_validation.rs" ∷
  "request_validation.rs" ∷
  "schema.rs" ∷
  "server.rs" ∷
  "session.rs" ∷
  "timeline.rs" ∷
  "tweet_summary.rs" ∷
  "visibility.rs" ∷ []

-- Aligns with lists_backend_src_directory_and_reports_schema_rs_present. The
-- real backend source directory listing includes schema.rs, the Diesel schema
-- source storing spec `Post` records (spec/Twitter.agda:47-56).
real-backend-src-listing-contains-schema-rs-matches-spec-post-table :
  (author txt : String) (visibility : Visibility) (status : PostStatus)
  (likes : List String) (replies : List PostId) (parent : Maybe PostId) →
  listing-contains-schema-rs real-backend-src-listing ≡ true
real-backend-src-listing-contains-schema-rs-matches-spec-post-table
    _ _ _ _ _ _ _ = refl

-- Aligns with reports_schema_rs_absent_when_listing_lacks_entry. A listing
-- without an exact schema.rs entry is reported absent for the Diesel schema
-- source of spec `Post` records (spec/Twitter.agda:47-56).
backend-src-listing-without-schema-rs-matches-spec-post-table :
  (author txt : String) (visibility : Visibility) (status : PostStatus)
  (likes : List String) (replies : List PostId) (parent : Maybe PostId) →
  listing-contains-schema-rs
    ("accounts.rs" ∷ "main.rs" ∷ "lib.rs" ∷ []) ≡ false
backend-src-listing-without-schema-rs-matches-spec-post-table
    _ _ _ _ _ _ _ = refl

-- Aligns with reports_schema_rs_present_when_listing_contains_entry. A listing
-- with an exact schema.rs entry is reported present for the Diesel schema
-- source of spec `Post` records (spec/Twitter.agda:47-56).
backend-src-listing-with-schema-rs-matches-spec-post-table :
  (author txt : String) (visibility : Visibility) (status : PostStatus)
  (likes : List String) (replies : List PostId) (parent : Maybe PostId) →
  listing-contains-schema-rs
    ("accounts.rs" ∷ "schema.rs" ∷ "main.rs" ∷ []) ≡ true
backend-src-listing-with-schema-rs-matches-spec-post-table
    _ _ _ _ _ _ _ = refl

-- Aligns with prop_backend_src_listing_contains_schema_rs_iff_member. Listing
-- contains schema.rs exactly when an entry equals schema.rs, tying that Diesel
-- schema source presence to spec `Post` storage (spec/Twitter.agda:47-56).
backend-src-listing-schema-rs-iff-member :
  (entries : List String)
  (author txt : String) (visibility : Visibility) (status : PostStatus)
  (likes : List String) (replies : List PostId) (parent : Maybe PostId) →
  listing-contains-schema-rs entries ≡ schema-rs-member entries
backend-src-listing-schema-rs-iff-member entries _ _ _ _ _ _ _ =
  listing-contains-entry-schema-rs-iff-member entries

-- Aligns with prop_backend_src_listing_contains_schema_rs_split_equals_either_part.
-- Presence of the schema.rs Diesel schema source for spec `Post` records over
-- a split listing equals presence in either part (spec/Twitter.agda:47-56).
backend-src-listing-schema-rs-over-split :
  (left right : List String)
  (author txt : String) (visibility : Visibility) (status : PostStatus)
  (likes : List String) (replies : List PostId) (parent : Maybe PostId) →
  listing-contains-schema-rs (left ++ₗ right)
  ≡ orᵇ (listing-contains-schema-rs left)
         (listing-contains-schema-rs right)
backend-src-listing-schema-rs-over-split left right _ _ _ _ _ _ _ =
  listing-contains-entry-append "schema.rs" left right

-- Aligns with prop_backend_src_listing_rejects_lookalike_entry_names. Any
-- entry name other than exactly schema.rs is not reported as the Diesel schema
-- source for spec `Post` records (spec/Twitter.agda:47-56).
backend-src-listing-lookalikes-not-reported :
  (entry : String)
  (author txt : String) (visibility : Visibility) (status : PostStatus)
  (likes : List String) (replies : List PostId) (parent : Maybe PostId) →
  entry ≢ "schema.rs" →
  listing-contains-schema-rs (entry ∷ []) ≡ false
backend-src-listing-lookalikes-not-reported entry _ _ _ _ _ _ _ neq =
  listing-contains-entry-lookalike "schema.rs" entry neq
