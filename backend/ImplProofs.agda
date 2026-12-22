open import Agda.Builtin.Bool                         using (Bool; true; false)
open import Agda.Builtin.Maybe                        using (Maybe; just; nothing)
open import Agda.Builtin.Nat                          using (Nat; zero; suc)
open import Agda.Builtin.Sigma                        using (_,_)

open import Data.Empty                                using (⊥; ⊥-elim)
open import Data.List                                 using (List; []; _∷_; _++_; length)
open import Data.Nat                                  using (_<_; z≤n; s≤s; s<s⁻¹)
open import Data.Nat.Properties                       using (<-trans; <-irrefl)
                                          renaming (_≟_ to _≟ₙ_)
open import Data.Product                              using (proj₁; proj₂; ∃-syntax)
open import Data.String                               using (String)
                                          renaming (_≟_ to _≟ₛ_)
open import Data.Sum                                  using (_⊎_; inj₁; inj₂)
open import Data.Unit                                 using (tt)
open import Function                                  using (_∘_; _$_)
open import Relation.Binary.Definitions               using (DecidableEquality)
open import Relation.Binary.PropositionalEquality     using (_≡_; _≢_; refl; sym; trans; subst; cong; cong₂)
open import Relation.Nullary.Decidable.Core          using (Dec; yes; no)
open import Relation.Nullary.Negation.Core           using (¬_)

open import Helpers
open import Lemmas

module ImplProofs
        (SessionId PostId : Set)
        (new-sid : CreateNew SessionId)
        (new-pid : CreateNew PostId)
        (_≟ₚ_ : DecidableEquality PostId)
        (_≟ₛᵢ_ : DecidableEquality SessionId)
        where

open import Twitter SessionId PostId new-sid new-pid _≟ₚ_ _≟ₛᵢ_

--------------------------------------------------------------------------------
-- 1. Migrations: reentrancy and persistence
--
-- The migration log records applied migration versions as natural numbers
-- (the migration directory names). `apply` appends exactly the versions that
-- have not been applied yet, so booting a database is `apply` on its log.
--------------------------------------------------------------------------------

-- Decidable membership over Nat lists (migration versions are Nats).
∈ᵐ? : (x : Nat) (xs : List Nat) → Dec (x ∈ xs)
∈ᵐ? x []       = no λ { () }
∈ᵐ? x (y ∷ ys) with x ≟ₙ y
... | yes refl = yes here
... | no x≢y with ∈ᵐ? x ys
...   | yes x∈ys = yes (there x∈ys)
...   | no x∉ys = no (∉-prepend x≢y x∉ys)

-- Versions of `av` that have not been applied yet.
pending : List Nat → List Nat → List Nat
pending log []       = []
pending log (v ∷ av) with ∈ᵐ? v log
... | yes _ = pending log av
... | no _  = v ∷ pending log av

-- Apply the pending migrations to the log.
apply : List Nat → List Nat → List Nat
apply log av = log ++ pending log av

∈-++ˡ : ∀ {xs ys : List Nat} {x} → x ∈ xs → x ∈ xs ++ ys
∈-++ˡ {xs = []} ()
∈-++ˡ {xs = x ∷ xs} {ys} here = here
∈-++ˡ {xs = x ∷ xs} {ys} (there m) = there (∈-++ˡ {xs = xs} m)

∈-++ʳ : ∀ {xs ys : List Nat} {x} → x ∈ ys → x ∈ xs ++ ys
∈-++ʳ {xs = []} m = m
∈-++ʳ {xs = x ∷ xs} m = there (∈-++ʳ {xs = xs} m)

-- A version that is in `av` but not yet in `log` is appended by `pending`.
pending-∈ : ∀ {v : Nat} {log av : List Nat} →
  v ∈ av → v ∉ log → v ∈ pending log av
pending-∈ {v} {log} {av = v ∷ av′} here ¬∈ with ∈ᵐ? v log
... | yes prf = ⊥-elim (¬∈ prf)
... | no ¬p = here
pending-∈ {v} {log} {av = v′ ∷ av′} (there m) ¬∈ with ∈ᵐ? v′ log
... | yes _ = pending-∈ m ¬∈
... | no _ = there (pending-∈ m ¬∈)

-- If every version of `av` is already in `L`, nothing is pending.
pending-subsumed : ∀ (L av : List Nat) →
  (∀ {v} → v ∈ av → v ∈ L) → pending L av ≡ []
pending-subsumed L [] _ = refl
pending-subsumed L (v ∷ av) h with ∈ᵐ? v L
... | yes _ = pending-subsumed L av (h ∘ there)
... | no ¬p = ⊥-elim (¬p (h here))

-- After one `apply`, every available version is in the log.
apply-complete : ∀ (log av : List Nat) →
  ∀ {v} → v ∈ av → v ∈ apply log av
apply-complete log av {v} m =
  Dec-elim (∈ᵐ? v log)
    (λ prf → ∈-++ˡ prf)
    (λ ¬prf → ∈-++ʳ (pending-∈ m ¬prf))

pending-closed : ∀ (log av : List Nat) →
  pending (apply log av) av ≡ []
pending-closed log av =
  pending-subsumed (apply log av) av (apply-complete log av)

++-[] : ∀ {xs : List Nat} → xs ++ [] ≡ xs
++-[] {[]} = refl
++-[] {x ∷ xs} = cong (x ∷_) (++-[] {xs})

-- Applying the migrations twice is the same as applying them once.
apply-idem : ∀ (log av : List Nat) →
  apply (apply log av) av ≡ apply log av
apply-idem log av =
  trans (cong (apply log av ++_) (pending-closed log av)) (++-[])

-- Applying them n ≥ 1 times is the same as applying them once.
applyⁿ : Nat → List Nat → List Nat → List Nat
applyⁿ zero  log av = log
applyⁿ (suc n) log av = apply (applyⁿ n log av) av

apply-n-idem : ∀ (n : Nat) (log av : List Nat) →
  applyⁿ (suc n) log av ≡ apply log av
apply-n-idem zero log av = refl
apply-n-idem (suc n) log av =
  trans (cong (λ l → apply l av) (apply-n-idem n log av))
        (apply-idem log av)

pending-[] : ∀ (av : List Nat) → pending [] av ≡ av
pending-[] [] = refl
pending-[] (v ∷ av) = cong (v ∷_) (pending-[] av)

apply-once : ∀ (av : List Nat) → apply [] av ≡ av
apply-once av = pending-[] av

-- The database file: a migration log plus the persisted user data.
record DB (Store : Set) : Set where
  constructor db
  field
    log   : List Nat
    store : Store

-- The one migration shipped with the schema.
MIGRATIONS : List Nat
MIGRATIONS = 20260101000000 ∷ []

-- Booting applies the pending migrations and never touches the store.
boot-db : ∀ {Store : Set} → DB Store → DB Store
boot-db (db log store) = db (apply log MIGRATIONS) store

boot-preserves-data : ∀ {Store : Set} (d : DB Store) →
  DB.store (boot-db d) ≡ DB.store d
boot-preserves-data (db log store) = refl

boot-db-idem : ∀ {Store : Set} (d : DB Store) →
  boot-db (boot-db d) ≡ boot-db d
boot-db-idem (db log store) =
  cong (λ l → db l store) (apply-idem log MIGRATIONS)

boot-dbⁿ : ∀ {Store : Set} → Nat → DB Store → DB Store
boot-dbⁿ zero d = d
boot-dbⁿ (suc n) d = boot-db (boot-dbⁿ n d)

-- Booting n ≥ 1 times equals booting once: the reentrancy the loop requires.
boot-dbⁿ-idem : ∀ {Store : Set} (n : Nat) (d : DB Store) →
  boot-dbⁿ (suc n) d ≡ boot-db d
boot-dbⁿ-idem zero d = refl
boot-dbⁿ-idem (suc n) d =
  trans (cong boot-db (boot-dbⁿ-idem n d)) (boot-db-idem d)

-- Booting a fresh database applies exactly the migrations and stores nothing.
boot-fresh : ∀ {Store : Set} (n : Nat) (store : Store) →
  boot-dbⁿ (suc n) (db [] store) ≡ db MIGRATIONS store
boot-fresh n store =
  trans (boot-dbⁿ-idem n (db [] store))
        (cong (λ l → db l store) (apply-once MIGRATIONS))
--------------------------------------------------------------------------------
-- 2. Schema invariants of the stored state
--
-- The QuickCheck generator builds datasets of rows exactly the way the
-- backend inserts them: accounts are usernames; every post stores its
-- author's account index and its parent's post index (`nothing` for a
-- top-level post); every session row stores its owner's account index;
-- every follow stores the two account indices; every timeline entry stores
-- the index of the post it belongs to. The generator only emits in-bounds
-- indices, and a parent index always points at a strictly earlier post.
-- Ids are assigned sequentially (AUTOINCREMENT, mirroring `CreateNew`), so
-- index order is id order and addressing rows by index mirrors the stored
-- tables one-for-one.
--------------------------------------------------------------------------------

-- Positional lookup: `Nth xs i` is the element at position `i`, if any.
Nth : ∀ {a : Set} → List a → Nat → Maybe a
Nth (x ∷ _)  zero    = just x
Nth (_ ∷ xs) (suc n) = Nth xs n
Nth []       _       = nothing

-- An index that resolves is in bounds.
Nth-< : ∀ {a : Set} (xs : List a) (i : Nat) →
  ∀ {x} → Nth xs i ≡ just x → i < length xs
Nth-< []       i       eq = ⊥-elim (nothing≢just eq)
Nth-< (x ∷ xs) zero    _  = s≤s z≤n
Nth-< (x ∷ xs) (suc i) eq = s≤s (Nth-< xs i eq)

-- In bounds and resolving gives a member of the list.
Nth-∈ : ∀ {a : Set} (xs : List a) (i : Nat) →
  i < length xs → ∀ {x} → Nth xs i ≡ just x → x ∈ xs
Nth-∈ (x ∷ xs) zero    _ eq = subst (λ z → z ∈ x ∷ xs) (just-injective eq) here
Nth-∈ (x ∷ xs) (suc i) h eq = there (Nth-∈ xs i (s<s⁻¹ h) eq)
Nth-∈ []       i       () eq

-- In bounds implies the index resolves to something.
Nth-just : ∀ {a : Set} (xs : List a) (i : Nat) →
  i < length xs → ∃[ x ] Nth xs i ≡ just x
Nth-just (x ∷ xs) zero    _ = x , refl
Nth-just (x ∷ xs) (suc i) h with Nth-just xs i (s<s⁻¹ h)
... | (y , eq) = y , eq
Nth-just []    i       ()

-- A dataset in insertion order, exactly like the QuickCheck generator.
record Dataset : Set where
  constructor dataset
  field
    accs  : List String
    posts : List (Nat × Maybe Nat)
    sess  : List Nat
    fols  : List (Nat × Nat)
    tls   : List Nat

-- The generator's guarantees: every account index is in bounds, every
-- parent index points at a strictly earlier post, and every timeline entry
-- references a post that exists.
References-resolve : Dataset → Set
References-resolve (dataset accs posts sess fols tls) =
  (∀ {i a p} → Nth posts i ≡ just (a , p) → a < length accs)
  ∧ (∀ {i a j} → Nth posts i ≡ just (a , just j) → j < i)
  ∧ (∀ {i u} → Nth sess i ≡ just u → u < length accs)
  ∧ (∀ {i f} → Nth fols i ≡ just f → proj₁ f < length accs ∧ proj₂ f < length accs)
  ∧ (∀ {i t} → Nth tls i ≡ just t → t < length posts)

-- What `check_invariants` asserts over the stored dump: every stored
-- reference resolves. Account references become memberships of the resolved
-- username; parent and timeline references become valid, non-self post
-- indices.
Satisfies-invariants : Dataset → Set
Satisfies-invariants (dataset accs posts sess fols tls) =
  (∀ {i a p} → Nth posts i ≡ just (a , p) →
    a < length accs ∧ ∃[ u ] u ∈ accs ∧ Nth accs a ≡ just u)
  ∧ (∀ {i a j} → Nth posts i ≡ just (a , just j) →
    j < length posts ∧ j ≢ i)
  ∧ (∀ {i u} → Nth sess i ≡ just u → u < length accs)
  ∧ (∀ {i f} → Nth fols i ≡ just f →
    proj₁ f < length accs ∧ proj₂ f < length accs)
  ∧ (∀ {i t} → Nth tls i ≡ just t → t < length posts)

-- Inserting a dataset whose references all resolve stores a state that
-- satisfies every schema invariant (spec `only-valid-sessions`,
-- `only-valid-replies`, `only-valid-posts`; ↔ the QuickCheck property
-- `prop_stored_state_satisfies_invariants`).
schema-invariants-preserved : ∀ (ds : Dataset) →
  References-resolve ds → Satisfies-invariants ds
schema-invariants-preserved (dataset accs posts sess fols tls)
                             (hb₁ , hb₂ , hb₃ , hb₄ , hb₅) =
  ( λ {i} {a} {p} eq →
      let a<accs = hb₁ eq
          u , equ = Nth-just accs a a<accs
      in  a<accs , u , Nth-∈ accs a a<accs equ , equ )
  , ( λ {i} {a} {j} eq →
        let j<i     = hb₂ eq
            i<posts = Nth-< posts i eq
        in  <-trans j<i i<posts , λ j≡i → <-irrefl j≡i j<i )
  , hb₃
  , hb₄
  , hb₅

--------------------------------------------------------------------------------
-- 3. Session rows: present exactly for used session ids
--
-- `World.only-used-sids` says a session id is used exactly when its status
-- is not `unused`: a used id carries `active user` or `revoked`, an unused
-- id is `unused`. The sessions table stores one row per used id carrying
-- the revoked flag, and `logout` keeps the row with the flag set — a
-- revoked session is still "used", its id is never freed
-- (↔ `prop_session_used_iff_present` and `revoked_session_row_is_kept`).
--------------------------------------------------------------------------------

-- One entry per session id, in id order: `(used , revoked-flag)`.
record SessionCase : Set where
  constructor session-case
  field
    entries : List (Bool × Bool)

-- The entry at position `i` determines both the stored row and the world's
-- status for that id. `Row c i = row-of (Nth (entries c) i)` is the stored
-- row for id `i` (`nothing` when no row exists, otherwise the revoked flag
-- it carries); `SessionAt c i = status-of (Nth (entries c) i)` is the
-- spec's `SessionStatus` for id `i`.
row-of : Maybe (Bool × Bool) → Maybe Bool
row-of nothing            = nothing
row-of (just (false , _)) = nothing
row-of (just (true , r))  = just r

status-of : Maybe (Bool × Bool) → SessionStatus
status-of nothing            = unused
status-of (just (false , _)) = unused
status-of (just (true , true))  = revoked
status-of (just (true , false)) = active "alice"

-- A stored row means the session id is used: its status is not `unused`
-- (spec `only-used-sids`: used ⇒ not unused).
session-present⇒not-unused : ∀ (c : SessionCase) (i : Nat) →
  row-of (Nth (SessionCase.entries c) i) ≢ nothing →
  status-of (Nth (SessionCase.entries c) i) ≢ unused
session-present⇒not-unused c i rows≢
  with Nth (SessionCase.entries c) i
... | nothing          = ⊥-elim (rows≢ refl)
... | just (false , _) = ⊥-elim (rows≢ refl)
... | just (true , r) with r
...   | true  = λ ()
...   | false = λ ()

-- A session that is not `unused` has a stored row (spec `only-used-sids`:
-- not unused ⇒ used ⇒ row present).
session-not-unused⇒present : ∀ (c : SessionCase) (i : Nat) →
  status-of (Nth (SessionCase.entries c) i) ≢ unused →
  row-of (Nth (SessionCase.entries c) i) ≢ nothing
session-not-unused⇒present c i ¬unused
  with Nth (SessionCase.entries c) i
... | nothing          = ⊥-elim (¬unused refl)
... | just (false , _) = ⊥-elim (¬unused refl)
... | just (true , r) with r
...   | true  = λ ()
...   | false = λ ()

-- The stored row carries exactly the case's revoked flag: a row `just r`
-- for id `i` exists exactly when the entry at `i` is `(true , r)`
-- (↔ the test's `rows[0].revoked == c.revoked[i]`).
session-flag-roundtrip : ∀ (c : SessionCase) (i : Nat) (r : Bool) →
  row-of (Nth (SessionCase.entries c) i) ≡ just r →
  Nth (SessionCase.entries c) i ≡ just (true , r)
session-flag-roundtrip c i r eq
  with Nth (SessionCase.entries c) i
... | nothing          = ⊥-elim (nothing≢just eq)
... | just (false , _) = ⊥-elim (nothing≢just eq)
... | just (true , r′) = cong (λ z → just (true , z)) (just-injective eq)

--------------------------------------------------------------------------------
-- 4. Enum encoding: visibility and post status
--
-- `Visibility` (everyone / followers-only) and `PostStatus` (live /
-- deleted) each have exactly two constructors. The schema stores them as
-- the integers 0 and 1 with `CHECK (… IN (0, 1))`: `vis→nat` / `status→nat`
-- encode, `nat→vis?` / `nat→status?` decode and reject everything else.
-- The proofs say the encoding round-trips, is injective, and decodes only
-- 0 and 1 — exactly what the CHECK constraints enforce
-- (↔ `prop_enum_values_roundtrip_or_reject`).
--------------------------------------------------------------------------------

vis→nat : Visibility → Nat
vis→nat everyone       = zero
vis→nat followers-only = suc zero

nat→vis? : Nat → Maybe Visibility
nat→vis? zero          = just everyone
nat→vis? (suc zero)    = just followers-only
nat→vis? (suc (suc _)) = nothing

status→nat : PostStatus → Nat
status→nat live    = zero
status→nat deleted = suc zero

nat→status? : Nat → Maybe PostStatus
nat→status? zero          = just live
nat→status? (suc zero)    = just deleted
nat→status? (suc (suc _)) = nothing

-- Round-trip: encoding then decoding returns the original value, so valid
-- enum values are stored exactly.
nat→vis?-vis→nat : ∀ (v : Visibility) → nat→vis? (vis→nat v) ≡ just v
nat→vis?-vis→nat everyone       = refl
nat→vis?-vis→nat followers-only = refl

nat→status?-status→nat : ∀ (s : PostStatus) → nat→status? (status→nat s) ≡ just s
nat→status?-status→nat live    = refl
nat→status?-status→nat deleted = refl

-- The encoding is injective: distinct enum values get distinct integers.
vis→nat-injective : ∀ {v w : Visibility} → vis→nat v ≡ vis→nat w → v ≡ w
vis→nat-injective {everyone}       {everyone}       _ = refl
vis→nat-injective {followers-only} {followers-only} _ = refl
vis→nat-injective {everyone}       {followers-only} ()
vis→nat-injective {followers-only} {everyone}       ()

status→nat-injective : ∀ {s w : PostStatus} → status→nat s ≡ status→nat w → s ≡ w
status→nat-injective {live}    {live}    _ = refl
status→nat-injective {deleted} {deleted} _ = refl
status→nat-injective {live}    {deleted} ()
status→nat-injective {deleted} {live}    ()

-- Only 0 and 1 decode; every other integer is rejected (the CHECK
-- constraints on `default_visibility`, `visibility` and `status`).
nat→vis?-decodes-only-0-1 : ∀ {n : Nat} →
  (∃[ v ] nat→vis? n ≡ just v) → n ≡ zero ⊎ n ≡ suc zero
nat→vis?-decodes-only-0-1 {n} (v , eq) with n
... | zero         = inj₁ refl
... | suc zero     = inj₂ refl
... | suc (suc n′) = ⊥-elim (nothing≢just eq)

nat→status?-decodes-only-0-1 : ∀ {n : Nat} →
  (∃[ s ] nat→status? n ≡ just s) → n ≡ zero ⊎ n ≡ suc zero
nat→status?-decodes-only-0-1 {n} (s , eq) with n
... | zero         = inj₁ refl
... | suc zero     = inj₂ refl
... | suc (suc n′) = ⊥-elim (nothing≢just eq)

--------------------------------------------------------------------------------
-- 5. Deduplication on a key: one stored row per distinct key
--
-- `follows` has primary key `(follower, followee)` and `timelines` has
-- primary key `post_id`; inserting a duplicate key is a no-op
-- (`INSERT OR IGNORE`), so the stored rows are exactly the distinct keys
-- of the input, in first-occurrence order — like `World.follows` as a set,
-- where `add-follower` collapses duplicates idempotently, and like
-- `no-duplicate-posts` for `timelines`. `dedup` models that collapse
-- (↔ `prop_duplicate_inserts_are_deduplicated`). Instantiating `≟ₖ` at
-- `_≟ₙ_` gives the `timelines` collapse; `≟× _≟ₛ_ _≟ₛ_` at pairs of
-- usernames gives the `follows` collapse.
--------------------------------------------------------------------------------

-- Decidable membership: recognises already-seen keys.
∈ᵈ? : ∀ {a : Set} (≟ₖ : DecidableEquality a) → (x : a) (xs : List a) → Dec (x ∈ xs)
∈ᵈ? ≟ₖ x []       = no ∈[]
∈ᵈ? ≟ₖ x (y ∷ ys) with ≟ₖ x y
... | yes p    = yes (∈-sym p here)
... | no  ¬p with ∈ᵈ? ≟ₖ x ys
...   | yes m  = yes (there m)
...   | no  ¬m = no (∉-prepend ¬p ¬m)

-- Keep the first occurrence of each key; later duplicates are dropped.
dedup-from : ∀ {a : Set} (≟ₖ : DecidableEquality a) →
  List a → List a → List a
dedup-from ≟ₖ seen []       = []
dedup-from ≟ₖ seen (x ∷ xs) with ∈ᵈ? ≟ₖ x seen
... | yes _ = dedup-from ≟ₖ seen xs
... | no  _ = x ∷ dedup-from ≟ₖ (x ∷ seen) xs

dedup : ∀ {a : Set} (≟ₖ : DecidableEquality a) → List a → List a
dedup ≟ₖ xs = dedup-from ≟ₖ [] xs

-- Everything dedup keeps comes from the input.
dedup-from-⊆ : ∀ {a : Set} (≟ₖ : DecidableEquality a)
  (seen xs : List a) {x : a} → x ∈ dedup-from ≟ₖ seen xs → x ∈ xs
dedup-from-⊆ ≟ₖ seen []       ()
dedup-from-⊆ ≟ₖ seen (y ∷ ys) m with ∈ᵈ? ≟ₖ y seen
... | yes _ = there (dedup-from-⊆ ≟ₖ seen ys m)
... | no  _ with m
...   | here     = here
...   | there m′ = there (dedup-from-⊆ ≟ₖ (y ∷ seen) ys m′)

-- Nothing already seen is kept again.
dedup-from-drops-seen : ∀ {a : Set} (≟ₖ : DecidableEquality a)
  (seen xs : List a) {x : a} →
  x ∈ seen → x ∉ dedup-from ≟ₖ seen xs
dedup-from-drops-seen ≟ₖ seen []       x∈seen m = ⊥-elim (∈[] m)
dedup-from-drops-seen ≟ₖ seen (y ∷ ys) x∈seen m with ∈ᵈ? ≟ₖ y seen
... | yes _  = dedup-from-drops-seen ≟ₖ seen ys x∈seen m
... | no ¬p with m
...   | here     = ⊥-elim (¬p x∈seen)
...   | there m′ = ⊥-elim (dedup-from-drops-seen ≟ₖ (y ∷ seen) ys (there x∈seen) m′)

-- Everything in the input that was not already seen is kept (the collapse
-- is exhaustive over unseen keys).
dedup-from-complete : ∀ {a : Set} (≟ₖ : DecidableEquality a)
  (seen xs : List a) (x : a) →
  x ∉ seen → x ∈ xs → x ∈ dedup-from ≟ₖ seen xs
dedup-from-complete ≟ₖ seen []       x x∉seen ()
dedup-from-complete ≟ₖ seen (y ∷ ys) x x∉seen m
  with ∈ᵈ? ≟ₖ y seen
... | yes p =
            dedup-from-complete ≟ₖ seen ys x x∉seen
              (∈-not-head (λ eq → x∉seen (∈-sym eq p)) m)
... | no ¬p with m
...   | here     = here
...   | there m′ with ≟ₖ x y
...     | yes q = ∈-sym q here
...     | no ¬q =
            there (dedup-from-complete ≟ₖ (y ∷ seen) ys x
                     (∉-prepend ¬q x∉seen) m′)

-- Deduplicated lists have no duplicates.
dedup-from-uniq : ∀ {a : Set} (≟ₖ : DecidableEquality a)
  (seen xs : List a) → uniq (dedup-from ≟ₖ seen xs)
dedup-from-uniq ≟ₖ seen []       = tt
dedup-from-uniq ≟ₖ seen (y ∷ ys) with ∈ᵈ? ≟ₖ y seen
... | yes _ = dedup-from-uniq ≟ₖ seen ys
... | no ¬p = uniq-cons y (dedup-from ≟ₖ (y ∷ seen) ys)
                    (dedup-from-drops-seen ≟ₖ (y ∷ seen) ys here)
                    (dedup-from-uniq ≟ₖ (y ∷ seen) ys)

-- Decidable equality on pairs (the `follows` key `(follower, followee)`).
≟× : ∀ {a b : Set} → DecidableEquality a → DecidableEquality b →
  DecidableEquality (a × b)
≟× ≟ₖ ≟ₗ (x , y) (x₁ , y₁) with ≟ₖ x x₁ | ≟ₗ y y₁
... | yes p | yes q = yes (cong₂ _,_ p q)
... | yes p | no  r = no (r ∘ cong proj₂)
... | no  r | yes q = no (r ∘ cong proj₁)
... | no  r | _     = no (r ∘ cong proj₁)

-- One stored row per distinct key: the stored list is unique, exhaustive
-- over the input's keys, and stores nothing else — the three things
-- `prop_duplicate_inserts_are_deduplicated` checks.
uniq-dedup-on : ∀ {a : Set} (≟ₖ : DecidableEquality a) (xs : List a) →
  uniq (dedup ≟ₖ xs)
  × (∀ {x : a} → x ∈ xs → x ∈ dedup ≟ₖ xs)
  × (∀ {x : a} → x ∈ dedup ≟ₖ xs → x ∈ xs)
uniq-dedup-on ≟ₖ xs =
    dedup-from-uniq ≟ₖ [] xs
  , (λ {x} m∈ → dedup-from-complete ≟ₖ [] xs x ∈[] m∈)
  , (λ {x} m∈ → dedup-from-⊆ ≟ₖ [] xs m∈)

--------------------------------------------------------------------------------
-- 6. Primary keys and fresh ids
--
-- `accounts.username`, the `follows` pair, and `timelines.post_id` are
-- primary keys: a table stores each key at most once. `new-pid` and
-- `new-sid` are `CreateNew`, so a freshly generated id was never used
-- before — the property `AUTOINCREMENT` (ids are never reused) gives the
-- schema, on which `World.only-used-pids` and `World.only-used-sids` rely.
--------------------------------------------------------------------------------

-- A primary key stores each key at most once: the stored key list is
-- unique. Registering the same username twice leaves one row (spec
-- `failed-create-account`; ↔ `account_username_is_unique`).
account-key-unique : ∀ (us : List String) → uniq (dedup _≟ₛ_ us)
account-key-unique us = (uniq-dedup-on _≟ₛ_ us) .proj₁

-- A freshly created id was never used before (`CreateNew`): the id handed
-- out by `new-pid`/`new-sid` is not in the used list, and the used list
-- only grows (spec `only-used-pids`, `only-used-sids`; ↔
-- `fresh_ids_are_never_reused`).
create-fresh : ∀ {element : Set} (new : CreateNew element) (us : List element) →
  proj₂ (proj₁ (new us)) ∉ us
create-fresh new us = proj₁ (proj₂ (new us))