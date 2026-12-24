open import Agda.Builtin.Bool                         using (Bool; true; false)
open import Agda.Builtin.Maybe                        using (Maybe; just; nothing)
open import Agda.Builtin.Nat                          using (Nat; zero; suc)
open import Agda.Builtin.Sigma                        using (Σ; _,_)

open import Data.Digit                                using (Digit; toDigits; fromDigits)
open import Data.Empty                                using (⊥; ⊥-elim)
open import Data.Fin.Base                             using (Fin; toℕ)
open import Data.List                                 using (List; []; _∷_; _++_; length;
                                                             map; reverse; foldl)
open import Data.Nat                                  using (_+_; _*_; _<_; _≤_; z≤n; s≤s; s<s⁻¹; pred)
open import Data.Nat.Properties                       using (<-trans; <-irrefl;
                                                             n<1+n; m≤n⇒m≤1+n;
                                                             m<1+n⇒m<n∨m≡n;
                                                             m≤n⇒m<n∨m≡n; 1+n≢0; _<?_;
                                                             ≤-refl; m≤n⇒m≤n+o)
                                          renaming (_≟_ to _≟ₙ_)
open import Data.Product                              using (proj₁; proj₂; ∃-syntax)
open import Data.String                               using (String)
                                          renaming (_≟_ to _≟ₛ_ ;
                                                    _++_ to sapp)
open import Data.Sum                                  using (_⊎_; inj₁; inj₂)
open import Data.Unit                                 using (tt; ⊤)
open import Function                                  using (_∘_; _$_; flip)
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

-- The migrations shipped with the schema: the core tables, then the lookup
-- indexes (`posts.parent`, `timelines.seq`) the `World` accessors read by.
MIGRATIONS : List Nat
MIGRATIONS = 20260101000000 ∷ 20260101010000 ∷ []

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
-- the index of the post it belongs to; every like stores the index of the
-- post it likes and its liker's account index. The generator only emits
-- in-bounds indices, and a parent index always points at a strictly earlier
-- post.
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
    likes : List (Nat × Nat)

-- The generator's guarantees: every account index is in bounds, every
-- parent index points at a strictly earlier post, every timeline entry and
-- every like references a post that exists, and every like references an
-- account that exists.
References-resolve : Dataset → Set
References-resolve (dataset accs posts sess fols tls likes) =
  (∀ {i a p} → Nth posts i ≡ just (a , p) → a < length accs)
  ∧ (∀ {i a j} → Nth posts i ≡ just (a , just j) → j < i)
  ∧ (∀ {i u} → Nth sess i ≡ just u → u < length accs)
  ∧ (∀ {i f} → Nth fols i ≡ just f → proj₁ f < length accs ∧ proj₂ f < length accs)
  ∧ (∀ {i t} → Nth tls i ≡ just t → t < length posts)
  ∧ (∀ {i l} → Nth likes i ≡ just l → proj₁ l < length posts ∧ proj₂ l < length accs)

-- What `check_invariants` asserts over the stored dump: every stored
-- reference resolves. Account references become memberships of the resolved
-- username; parent and timeline references become valid, non-self post
-- indices; like references become valid post and account indices.
Satisfies-invariants : Dataset → Set
Satisfies-invariants (dataset accs posts sess fols tls likes) =
  (∀ {i a p} → Nth posts i ≡ just (a , p) →
    a < length accs ∧ ∃[ u ] u ∈ accs ∧ Nth accs a ≡ just u)
  ∧ (∀ {i a j} → Nth posts i ≡ just (a , just j) →
    j < length posts ∧ j ≢ i)
  ∧ (∀ {i u} → Nth sess i ≡ just u → u < length accs)
  ∧ (∀ {i f} → Nth fols i ≡ just f →
    proj₁ f < length accs ∧ proj₂ f < length accs)
  ∧ (∀ {i t} → Nth tls i ≡ just t → t < length posts)
  ∧ (∀ {i l} → Nth likes i ≡ just l → proj₁ l < length posts ∧ proj₂ l < length accs)

-- Inserting a dataset whose references all resolve stores a state that
-- satisfies every schema invariant (spec `only-valid-sessions`,
-- `only-valid-replies`, `only-valid-posts`, and the foreign keys of
-- `no-duplicate-likes`; ↔ the QuickCheck property
-- `prop_stored_state_satisfies_invariants`).
schema-invariants-preserved : ∀ (ds : Dataset) →
  References-resolve ds → Satisfies-invariants ds
schema-invariants-preserved (dataset accs posts sess fols tls likes)
                             (hb₁ , hb₂ , hb₃ , hb₄ , hb₅ , hb₆) =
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
  , hb₆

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

--------------------------------------------------------------------------------
-- 7. World accessors over the stored state
--
-- `backend/src/world.rs` reads the `World` record of `spec/Twitter.agda`
-- straight off the tables. This section models that store and proves the
-- accessor laws the QuickCheck properties in `backend/tests/world.rs` check:
--
-- * `account-at`, `post-at` and `session-at` answer `just` / `active` /
--   `revoked` exactly for the rows that are stored, and `nothing` / `unused`
--   for the ids that are not (`only-used-pids`, `only-used-sids`,
--   `only-valid-sessions`),
-- * `post-at` derives `replies` from `posts.parent`, newest first
--   (descending id, the order `successful-reply` builds them in): every
--   reply is a stored post that answers to the queried one and is not it
--   (`only-valid-replies`), and the reply list is strictly descending, so
--   it has no duplicates (`no-duplicate-replies`),
-- * `follows` is the stored edge set, which the `(follower, followee)`
--   primary key makes a set (`add-follower`),
-- * `newest-first` lists each post at most once (`no-duplicate-posts`), and
--   every post it lists is a stored one, so `post-at` answers for it
--   (`only-valid-posts`),
-- * `used-post-ids` / `used-session-ids` are exactly the stored rows,
-- * `Post.likes` is the deduplicated set of usernames that liked the post:
--   the `(post_id, username)` primary key collapses duplicate likes
--   (`like-post` is idempotent), and the deduplicated list is
--   duplicate-free (`no-duplicate-likes`).
--
-- Positions are ids: the generator stores post `i` under id `i` and session
-- `i` under id `i`, so the model lists are indexed by the accessors' ids.
-- The model abstracts each stored row down to the fields the accessors read
-- (an account row is its `(username, (password, visibility))`, a session row
-- its `(owner, revoked-flag)`, a post row its `(author, parent)`, a like row
-- its `(post, account)` positions).
--------------------------------------------------------------------------------

-- A dataset in insertion order, exactly like the QuickCheck generator: one
-- row per account, post, session, follow edge, timeline entry and like.
record WStore : Set where
  constructor wstore
  field
    saccs  : List (String × (String × Visibility))
    sposts : List (Nat × Maybe Nat)
    ssess  : List (Nat × Bool)
    sfols  : List (Nat × Nat)
    stls   : List Nat
    slikes : List (Nat × Nat)

-- The generator's guarantees: the ones `References-resolve` states in section
-- 2, plus "a parent index points at a strictly earlier post", which is what
-- keeps a post from answering to itself.
Store-resolve : WStore → Set
Store-resolve (wstore accs posts sess fols tls slikes) =
  (∀ {i row} → Nth posts i ≡ just row → proj₁ row < length accs)
  ∧ (∀ {i row j} → Nth posts i ≡ just row → proj₂ row ≡ just j → j < i)
  ∧ (∀ {i s} → Nth sess i ≡ just s → proj₁ s < length accs)
  ∧ (∀ {i f} → Nth fols i ≡ just f → proj₁ f < length accs ∧ proj₂ f < length accs)
  ∧ (∀ {i t} → Nth tls i ≡ just t → t < length posts)
  ∧ (∀ {i l} → Nth slikes i ≡ just l → proj₁ l < length posts ∧ proj₂ l < length accs)

--------------------------------------------------------------------------------
-- 7.1 Ids: the used-id lists
--
-- `used-post-ids` and `used-session-ids` list the stored rows in id order.
-- Ids are assigned in insertion order (`new-pid`, `new-sid`), so the model's
-- list of used ids for `n` rows is `0 .. n-1`.
--------------------------------------------------------------------------------

s-suc-each : List Nat → List Nat
s-suc-each []       = []
s-suc-each (x ∷ xs) = suc x ∷ s-suc-each xs

s-iota : Nat → List Nat
s-iota zero    = []
s-iota (suc k) = zero ∷ s-suc-each (s-iota k)

-- Membership in `s-suc-each`: every element is a successor of an element of
-- the input list.
s-suc-each-∈-gen : ∀ (xs : List Nat) (x : Nat) →
  x ∈ s-suc-each xs → ∃[ y ] y ∈ xs ∧ x ≡ suc y
s-suc-each-∈-gen (y ∷ ys) .(suc y) here = y , here , refl
s-suc-each-∈-gen (y ∷ ys) x (there m)
  with s-suc-each-∈-gen ys _ m
... | (z , m′ , eq) = z , there m′ , eq

-- A bound on `xs` lifts to a bound one higher on `s-suc-each xs`.
s-suc-each-∈-mono : ∀ (xs : List Nat) {y : Nat} →
  y ∈ xs → suc y ∈ s-suc-each xs
s-suc-each-∈-mono (x ∷ xs) {x} here = here
s-suc-each-∈-mono (x ∷ xs) {y} (there m) = there (s-suc-each-∈-mono xs m)

-- A used id is in bounds, and every in-bounds id is used: the used-id list
-- is exactly `0 .. n-1` for `n` rows.
s-iota-∈-< : ∀ {k i : Nat} → i ∈ s-iota k → i < k
s-iota-∈-< {zero} ()
s-iota-∈-< {suc k} here     = s≤s z≤n
s-iota-∈-< {suc k} (there m)
  with s-suc-each-∈-gen (s-iota k) _ m
... | (y , m′ , eq) = subst (λ z → z < suc k) (sym eq) (s≤s (s-iota-∈-< {k} m′))

s-<-∈-iota : ∀ {n i : Nat} → i < n → i ∈ s-iota n
s-<-∈-iota {zero} ()
s-<-∈-iota {suc n} {zero} _ = here
s-<-∈-iota {suc n} {suc i} h =
  there (s-suc-each-∈-mono (s-iota n) (s-<-∈-iota {n} (s<s⁻¹ h)))

-- Out of bounds is `nothing`: the accessor answers `nothing` for an id that
-- was never used.
s-nth-nothing : ∀ {a : Set} (xs : List a) (i : Nat) →
  ¬ (i < length xs) → Nth xs i ≡ nothing
s-nth-nothing [] i _          = refl
s-nth-nothing (x ∷ xs) zero h = ⊥-elim (h (s≤s z≤n))
s-nth-nothing (x ∷ xs) (suc i) h = s-nth-nothing xs i (λ h′ → h (s≤s h′))

-- Membership gives a position: an element of the list resolves at some index.
s-∈⇒Nth-ₙ : ∀ (xs : List Nat) {x : Nat} → x ∈ xs → ∃[ i ] Nth xs i ≡ just x
s-∈⇒Nth-ₙ (y ∷ ys) {x} m∈ with x ≟ₙ y
... | yes refl = zero , refl
... | no x≢y with m∈
...   | here       = ⊥-elim (x≢y refl)
...   | there m′ with s-∈⇒Nth-ₙ ys m′
...     | (i , eq) = suc i , eq

-- The used-id list has no duplicates: its head is `zero` and every element
-- of the tail is a successor, so nothing repeats.
s-zero≢suc : ∀ {n : Nat} → zero ≢ suc n
s-zero≢suc ()

s-zero∉s-suc-each : ∀ (xs : List Nat) → zero ∉ s-suc-each xs
s-zero∉s-suc-each xs m∈
  with s-suc-each-∈-gen xs zero m∈
... | (_ , _ , eq) = s-zero≢suc eq

-- Successors are injective (`pred` undoes `suc`), so `suc x ∈ s-suc-each xs`
-- exactly when `x ∈ xs`.
s-suc-injective : ∀ {x y : Nat} → suc x ≡ suc y → x ≡ y
s-suc-injective {x} {y} eq = cong pred eq

s-suc-each-∈-gen' : ∀ (xs : List Nat) (x : Nat) →
  suc x ∈ s-suc-each xs → x ∈ xs
s-suc-each-∈-gen' xs x m∈
  with s-suc-each-∈-gen xs (suc x) m∈
... | (z , z∈xs , eq) =
    subst (λ w → w ∈ xs) (sym (s-suc-injective eq)) z∈xs

-- Shifting every element by one preserves `uniq`: the head `suc x` is not the
-- successor of anything in the tail, because `x` is not in the tail.
s-suc-each-uniq : ∀ (xs : List Nat) → uniq xs → uniq (s-suc-each xs)
s-suc-each-uniq []       _            = tt
s-suc-each-uniq (x ∷ xs) (x∉xs , uxs) =
  uniq-cons (suc x) (s-suc-each xs)
    (λ m∈ → x∉xs (s-suc-each-∈-gen' xs x m∈))
    (s-suc-each-uniq xs uxs)

s-iota-uniq : ∀ (n : Nat) → uniq (s-iota n)
s-iota-uniq zero    = tt
s-iota-uniq (suc k) =
  uniq-cons zero (s-suc-each (s-iota k))
    (s-zero∉s-suc-each (s-iota k))
    (s-suc-each-uniq (s-iota k) (s-iota-uniq k))

--------------------------------------------------------------------------------
-- 7.2 Enum-free decoding of the stored flags
--
-- `Visibility` and `PostStatus` are proved to round-trip in section 4; the
-- `revoked` flag is the same two-valued encoding, and `Post.replies` is
-- derived from `posts.parent` with a two-valued test. Both are decided by a
-- structural Bool equality, so the proofs below never need a postulate.
--------------------------------------------------------------------------------

_==ₙ_ : Nat → Nat → Bool
zero ==ₙ zero    = true
zero ==ₙ suc _   = false
suc _ ==ₙ zero   = false
suc m ==ₙ suc n = m ==ₙ n

==ₙ-refl : ∀ (n : Nat) → n ==ₙ n ≡ true
==ₙ-refl zero    = refl
==ₙ-refl (suc n) = ==ₙ-refl n

==ₙ-true⇒≡ : ∀ {m n : Nat} → m ==ₙ n ≡ true → m ≡ n
==ₙ-true⇒≡ {zero} {zero} _ = refl
==ₙ-true⇒≡ {zero} {suc _} ()
==ₙ-true⇒≡ {suc _} {zero} ()
==ₙ-true⇒≡ {suc m} {suc n} eq = cong suc (==ₙ-true⇒≡ eq)

--------------------------------------------------------------------------------
-- 7.3 Replies: derived from `posts.parent`
--
-- `Post.replies` is not stored; `post-at` derives it from the `parent` column
-- by keeping exactly the positions whose parent is the queried one. The
-- decisions are computed first (`s-decisions`) and then applied to the id
-- list (`s-zip-filter`), which keeps both steps plain structural recursions.
-- The ids run newest first: the filter runs over `s-desc-iota` (`n-1` down
-- to `0`), the order `successful-reply` prepends replies in
-- (`pid ∷ preplies`), and the result is strictly descending (`SOrd`).
--------------------------------------------------------------------------------

-- The row at position `j` answers to `i` exactly when its parent is `i`.
s-child-of : Maybe (Nat × Maybe Nat) → Nat → Bool
s-child-of nothing _             = false
s-child-of (just (_u , nothing)) _ = false
s-child-of (just (_u , just k)) i  = k ==ₙ i

s-child? : WStore → Nat → Nat → Bool
s-child? ds i j = s-child-of (Nth (WStore.sposts ds) j) i

s-decisions : WStore → Nat → List Nat → List Bool
s-decisions _ _ []       = []
s-decisions ds i (j ∷ js) = s-child? ds i j ∷ s-decisions ds i js

s-zip-filter : List Nat → List Bool → List Nat
s-zip-filter []          _          = []
s-zip-filter _           []         = []
s-zip-filter (j ∷ js) (true ∷ bs)  = j ∷ s-zip-filter js bs
s-zip-filter (j ∷ js) (false ∷ bs) = s-zip-filter js bs

-- A kept position is a position of the input id list.
s-zip-filter-∈ : ∀ (js : List Nat) (bs : List Bool) (j : Nat) →
  j ∈ s-zip-filter js bs → j ∈ js
s-zip-filter-∈ []          bs j ()
s-zip-filter-∈ (j′ ∷ js) [] j ()
s-zip-filter-∈ (j′ ∷ js) (true ∷ bs) .j′ here     = here
s-zip-filter-∈ (j′ ∷ js) (true ∷ bs) j (there m) =
  there (s-zip-filter-∈ js bs j m)
s-zip-filter-∈ (j′ ∷ js) (false ∷ bs) j m =
  there (s-zip-filter-∈ js bs j m)

-- A kept position is the position its decision belongs to.
s-zip-filter-pos : ∀ (js : List Nat) (bs : List Bool) (j : Nat) →
  j ∈ s-zip-filter js bs → ∃[ k ] Nth js k ≡ just j ∧ Nth bs k ≡ just true
s-zip-filter-pos []          bs j ()
s-zip-filter-pos (j′ ∷ js) [] j ()
s-zip-filter-pos (j′ ∷ js) (true ∷ bs) .j′ here = zero , refl , refl
s-zip-filter-pos (j′ ∷ js) (true ∷ bs) j (there m)
  with s-zip-filter-pos js bs j m
... | (k , eq , eqt) = suc k , eq , eqt
s-zip-filter-pos (j′ ∷ js) (false ∷ bs) j m
  with s-zip-filter-pos js bs j m
... | (k , eq , eqt) = suc k , eq , eqt

-- Conversely, a position whose decision is `true` is kept.
s-zip-filter-complete : ∀ (js : List Nat) (bs : List Bool) (k j : Nat) →
  Nth js k ≡ just j → Nth bs k ≡ just true → j ∈ s-zip-filter js bs
s-zip-filter-complete (_ ∷ _) (true ∷ _) zero _ refl _ = here
s-zip-filter-complete (j′ ∷ js) (true ∷ bs) (suc k) j eq eqt =
  there (s-zip-filter-complete js bs k j eq eqt)
s-zip-filter-complete (j′ ∷ js) (false ∷ bs) zero j eq ()
s-zip-filter-complete (j′ ∷ js) (false ∷ bs) (suc k) j eq eqt =
  s-zip-filter-complete js bs k j eq eqt

-- The decision at position `k` is the one for the element at `k`.
s-decisions-nth : ∀ (ds : WStore) (i k : Nat) (js : List Nat) (j : Nat) →
  Nth js k ≡ just j → Nth (s-decisions ds i js) k ≡ just (s-child? ds i j)
s-decisions-nth ds i zero (j ∷ _) .j refl = refl
s-decisions-nth ds i (suc k) (_ ∷ js) j eq = s-decisions-nth ds i k js j eq
s-decisions-nth ds i k [] j ()

-- A position that answers to `i` has `i` as its parent. The case analysis is
-- a plain recursion on the row, so the hypothesis stays visible in every
-- branch.
s-child?-parent-aux : ∀ (ds : WStore) (i j : Nat) (row : Maybe (Nat × Maybe Nat)) →
  s-child-of row i ≡ true → ∃[ a ] row ≡ just (a , just i)
s-child?-parent-aux ds i j nothing ()
s-child?-parent-aux ds i j (just (_u , nothing)) ()
s-child?-parent-aux ds i j (just (a , just k)) eq =
  a , cong (λ z → just (a , just z)) (==ₙ-true⇒≡ eq)

s-child?-parent : ∀ (ds : WStore) (i j : Nat) →
  s-child? ds i j ≡ true → ∃[ a ] Nth (WStore.sposts ds) j ≡ just (a , just i)
s-child?-parent ds i j eq =
  s-child?-parent-aux ds i j (Nth (WStore.sposts ds) j) eq

-- A post whose parent is `i` answers to `i`.
s-child?-child : ∀ (ds : WStore) (i j a : Nat) →
  Nth (WStore.sposts ds) j ≡ just (a , just i) → s-child? ds i j ≡ true
s-child?-child ds i j a eq =
  subst (λ r → s-child-of r i ≡ true) (sym eq) (==ₙ-refl i)

-- A filter keeps each input position at most once, so it preserves `uniq`.
s-zip-filter-uniq : ∀ (js : List Nat) (bs : List Bool) →
  uniq js → uniq (s-zip-filter js bs)
s-zip-filter-uniq []       _            _           = tt
s-zip-filter-uniq (_ ∷ _)  []           _           = tt
s-zip-filter-uniq (j ∷ js) (true ∷ bs)  (j∉js , ujs) =
  uniq-cons j (s-zip-filter js bs)
    (λ m∈ → j∉js (s-zip-filter-∈ js bs j m∈))
    (s-zip-filter-uniq js bs ujs)
s-zip-filter-uniq (j ∷ js) (false ∷ bs) (_ , ujs) =
  s-zip-filter-uniq js bs ujs

-- A list of ids in strictly descending order: the head is below every
-- element of the tail, and the tail is descending again.
data SOrd : List Nat → Set where
  sord-nil  : SOrd []
  sord-cons : ∀ {x xs} → (∀ {y} → y ∈ xs → y < x) → SOrd xs → SOrd (x ∷ xs)

-- The ids `n-1 … 0`, newest first: the order `successful-reply` prepends
-- replies in (`pid ∷ preplies`), and the order `post-at` reads them back in.
s-desc-iota : Nat → List Nat
s-desc-iota zero    = []
s-desc-iota (suc k) = k ∷ s-desc-iota k

-- `i < suc m` with `i ≢ m` is `i < m`.
s-<-suc≢⇒< : ∀ {i m} → i < suc m → i ≢ m → i < m
s-<-suc≢⇒< {i} {m} h i≢m with m<1+n⇒m<n∨m≡n h
... | inj₁ i<m    = i<m
... | inj₂ i≡m = ⊥-elim (i≢m i≡m)

-- Every id of `s-desc-iota k` is below `k`.
s-desc-iota-∈-< : ∀ {k i} → i ∈ s-desc-iota k → i < k
s-desc-iota-∈-< {suc k} here      = n<1+n k
s-desc-iota-∈-< {suc k} (there m) = m≤n⇒m≤1+n (s-desc-iota-∈-< m)

-- Every id below `n` is in `s-desc-iota n`.
s-<-∈-desc-iota : ∀ {n i} → i < n → i ∈ s-desc-iota n
s-<-∈-desc-iota {zero} ()
s-<-∈-desc-iota {suc n} {i} h with i ≟ₙ n
... | yes refl = here
... | no i≢n = there (s-<-∈-desc-iota (s-<-suc≢⇒< h i≢n))

-- `s-desc-iota n` has no duplicates.
s-desc-iota-uniq : ∀ (n : Nat) → uniq (s-desc-iota n)
s-desc-iota-uniq zero    = tt
s-desc-iota-uniq (suc k) =
  uniq-cons k (s-desc-iota k)
    (λ m∈ → <-irrefl refl (s-desc-iota-∈-< m∈))
    (s-desc-iota-uniq k)

-- `s-desc-iota n` is strictly descending.
s-desc-iota-ord : ∀ (n : Nat) → SOrd (s-desc-iota n)
s-desc-iota-ord zero    = sord-nil
s-desc-iota-ord (suc k) =
  sord-cons (λ {y} m∈ → s-desc-iota-∈-< m∈) (s-desc-iota-ord k)

-- A filter preserves strict descent: the kept head `j` is below everything
-- kept from the tail (they all come from the tail, and `j` is below all of
-- it), and the filtered tail is descending by the induction hypothesis.
s-zip-filter-sord : ∀ (js : List Nat) → SOrd js → ∀ (bs : List Bool) →
  SOrd (s-zip-filter js bs)
s-zip-filter-sord []       _                   _          = sord-nil
s-zip-filter-sord (j ∷ js) _                  []          = sord-nil
s-zip-filter-sord (j ∷ js) (sord-cons hl hord) (true ∷ bs) =
  sord-cons (λ {y} m∈ → hl (s-zip-filter-∈ js bs y m∈))
            (s-zip-filter-sord js hord bs)
s-zip-filter-sord (j ∷ js) sord             (false ∷ bs) with sord
... | sord-cons _ hord = s-zip-filter-sord js hord bs

-- The replies `post-at` emits: the children of `i`, newest first.
s-replies-desc : WStore → Nat → List Nat
s-replies-desc ds i =
  s-zip-filter (s-desc-iota (length (WStore.sposts ds)))
               (s-decisions ds i (s-desc-iota (length (WStore.sposts ds))))

-- The reply list is strictly descending, hence duplicate-free (spec
-- `no-duplicate-replies`).
s-replies-desc-uniq : ∀ (ds : WStore) (i : Nat) → uniq (s-replies-desc ds i)
s-replies-desc-uniq ds i =
  s-zip-filter-uniq (s-desc-iota (length (WStore.sposts ds)))
                    (s-decisions ds i (s-desc-iota (length (WStore.sposts ds))))
                    (s-desc-iota-uniq (length (WStore.sposts ds)))

s-replies-desc-ordered : ∀ (ds : WStore) (i : Nat) → SOrd (s-replies-desc ds i)
s-replies-desc-ordered ds i =
  s-zip-filter-sord (s-desc-iota (length (WStore.sposts ds)))
                    (s-desc-iota-ord (length (WStore.sposts ds)))
                    (s-decisions ds i (s-desc-iota (length (WStore.sposts ds))))

-- A reply answers to the queried post and is not the queried post itself
-- (spec `only-valid-replies`).
s-replies-desc-valid : ∀ (ds : WStore) → Store-resolve ds → ∀ (i j : Nat) →
  j ∈ s-replies-desc ds i →
  ∃[ a ] Nth (WStore.sposts ds) j ≡ just (a , just i) ∧ i ≢ j
s-replies-desc-valid ds (_ , r₂ , _ , _ , _ , _) i j m
  with s-zip-filter-pos (s-desc-iota (length (WStore.sposts ds)))
                        (s-decisions ds i (s-desc-iota (length (WStore.sposts ds)))) j m
... | (k , eq , eqt)
  with s-decisions-nth ds i k (s-desc-iota (length (WStore.sposts ds))) j eq
... | dec
  with just-injective (trans (sym dec) eqt)
... | child-eq
  with s-child?-parent ds i j child-eq
... | (a , row-eq) =
  a , row-eq , λ j≡i → <-irrefl j≡i (r₂ row-eq refl)

-- Every post that answers to `i` is listed (spec `only-valid-replies`, the
-- completeness half: no reply is lost).
s-replies-desc-complete : ∀ (ds : WStore) (i j : Nat) →
  j < length (WStore.sposts ds) →
  (∃[ a ] Nth (WStore.sposts ds) j ≡ just (a , just i)) →
  j ∈ s-replies-desc ds i
s-replies-desc-complete ds i j j<n (a , row-eq)
  with s-∈⇒Nth-ₙ (s-desc-iota (length (WStore.sposts ds)))
                 (s-<-∈-desc-iota j<n)
... | (k , equ) =
  s-zip-filter-complete (s-desc-iota (length (WStore.sposts ds)))
                        (s-decisions ds i (s-desc-iota (length (WStore.sposts ds))))
                        k j equ
                        (trans (s-decisions-nth ds i k
                                                 (s-desc-iota (length (WStore.sposts ds)))
                                                 j equ)
                               (cong just (s-child?-child ds i j a row-eq)))

--------------------------------------------------------------------------------
-- 7.4 The accessors themselves
--
-- Each accessor is a plain function of the stored row, so "the accessor
-- answers X exactly when the row is there" is a statement about that function
-- applied to `Nth`.
--------------------------------------------------------------------------------

s-account-of : Maybe (String × (String × Visibility)) → Maybe (String × Visibility)
s-account-of nothing          = nothing
s-account-of (just (_ , acc)) = just acc

s-account-at : WStore → Nat → Maybe (String × Visibility)
s-account-at ds i = s-account-of (Nth (WStore.saccs ds) i)

s-username-of : Maybe (String × (String × Visibility)) → String
s-username-of nothing        = ""
s-username-of (just (u , _)) = u

s-username-at : WStore → Nat → String
s-username-at ds i = s-username-of (Nth (WStore.saccs ds) i)

-- `unused` is a constructor of its own: a stored session is `active user` or
-- `revoked`, never `unused` again.
s-unused≢revoked : unused ≢ revoked
s-unused≢revoked ()

s-unused≢active : ∀ {u : String} → unused ≢ active u
s-unused≢active ()

s-session-of : WStore → Maybe (Nat × Bool) → SessionStatus
s-session-of _ nothing             = unused
s-session-of ds (just (u , true))  = revoked
s-session-of ds (just (u , false)) = active (s-username-at ds u)

s-session-at : WStore → Nat → SessionStatus
s-session-at ds i = s-session-of ds (Nth (WStore.ssess ds) i)

s-session-of-unused⇒nothing : ∀ (ds : WStore) (r : Maybe (Nat × Bool)) →
  s-session-of ds r ≡ unused → r ≡ nothing
s-session-of-unused⇒nothing ds nothing _ = refl
s-session-of-unused⇒nothing ds (just (u , true)) eq =
  ⊥-elim (s-unused≢revoked (sym eq))
s-session-of-unused⇒nothing ds (just (u , false)) eq =
  ⊥-elim (s-unused≢active (sym eq))

-- `session-at` is `unused` exactly for an id without a row (`only-used-sids`;
-- `logout` keeps the row, so a revoked session is still used).
s-session-at-unused-iff-no-row : ∀ (ds : WStore) (i : Nat) →
  (s-session-at ds i ≡ unused → Nth (WStore.ssess ds) i ≡ nothing)
  × (Nth (WStore.ssess ds) i ≡ nothing → s-session-at ds i ≡ unused)
s-session-at-unused-iff-no-row ds i =
  ( λ eq → s-session-of-unused⇒nothing ds (Nth (WStore.ssess ds) i) eq )
  , ( λ eq → subst (λ r → s-session-of ds r ≡ unused) (sym eq) refl )

s-session-at-iff-row : ∀ (ds : WStore) (i : Nat) →
  (Nth (WStore.ssess ds) i ≡ nothing → s-session-at ds i ≡ unused)
  × (s-session-at ds i ≢ unused → Nth (WStore.ssess ds) i ≢ nothing)
s-session-at-iff-row ds i =
  ( λ eq → subst (λ r → s-session-of ds r ≡ unused) (sym eq) refl )
  , ( λ row≢ eq → row≢ (subst (λ r → s-session-of ds r ≡ unused) (sym eq) refl) )

s-session-at-row⇒not-unused : ∀ (ds : WStore) (i : Nat) →
  Nth (WStore.ssess ds) i ≢ nothing → s-session-at ds i ≢ unused
s-session-at-row⇒not-unused ds i ¬row eq =
  ¬row (s-session-of-unused⇒nothing ds (Nth (WStore.ssess ds) i) eq)

s-session-at-no-row⇒unused : ∀ (ds : WStore) (i : Nat) →
  Nth (WStore.ssess ds) i ≡ nothing → s-session-at ds i ≡ unused
s-session-at-no-row⇒unused ds i eq =
  subst (λ r → s-session-of ds r ≡ unused) (sym eq) refl

-- `account-at` answers `just` exactly for a stored account.
s-account-at-iff-row : ∀ (ds : WStore) (i : Nat) →
  (Nth (WStore.saccs ds) i ≡ nothing → s-account-at ds i ≡ nothing)
  × (s-account-at ds i ≢ nothing → Nth (WStore.saccs ds) i ≢ nothing)
s-account-at-iff-row ds i =
  ( λ eq → subst (λ r → s-account-of r ≡ nothing) (sym eq) refl )
  , ( λ row≢ nothing-eq →
        row≢ (subst (λ r → s-account-of r ≡ nothing) (sym nothing-eq) refl) )

-- `post-at` answers `just` exactly for a stored post; a deleted post is still
-- stored, so it is still present (spec `delete-post`, `only-used-pids`).
s-post-of : Maybe (Nat × Maybe Nat) → List Nat →
  Maybe (Nat × Maybe Nat × List Nat)
s-post-of nothing _          = nothing
s-post-of (just (a , p)) replies = just (a , p , replies)

s-post-at : WStore → Nat → Maybe (Nat × Maybe Nat × List Nat)
s-post-at ds i = s-post-of (Nth (WStore.sposts ds) i) (s-replies-desc ds i)

s-post-at-iff-row : ∀ (ds : WStore) (i : Nat) →
  (Nth (WStore.sposts ds) i ≡ nothing → s-post-at ds i ≡ nothing)
  × (s-post-at ds i ≢ nothing → Nth (WStore.sposts ds) i ≢ nothing)
s-post-at-iff-row ds i =
  ( λ eq → subst (λ r → s-post-of r (s-replies-desc ds i) ≡ nothing) (sym eq) refl )
  , ( λ row≢ nothing-eq →
        row≢ (subst (λ r → s-post-of r (s-replies-desc ds i) ≡ nothing) (sym nothing-eq) refl) )

s-post-of-nothing⇒row-nothing : ∀ (row : Maybe (Nat × Maybe Nat)) (rs : List Nat) →
  s-post-of row rs ≡ nothing → row ≡ nothing
s-post-of-nothing⇒row-nothing nothing _ _ = refl
s-post-of-nothing⇒row-nothing (just (a , p)) _ ()

s-post-at-row⇒present : ∀ (ds : WStore) (i : Nat) →
  Nth (WStore.sposts ds) i ≢ nothing → s-post-at ds i ≢ nothing
s-post-at-row⇒present ds i ¬row h =
  ¬row (s-post-of-nothing⇒row-nothing (Nth (WStore.sposts ds) i) (s-replies-desc ds i) h)

s-post-at-nothing⇒row-nothing-sym : ∀ (ds : WStore) (i : Nat) →
  Nth (WStore.sposts ds) i ≡ nothing → s-post-at ds i ≡ nothing
s-post-at-nothing⇒row-nothing-sym ds i eq = s-post-at-iff-row ds i .proj₁ eq

-- A session that is `active user` has an account behind it (spec
-- `only-valid-sessions`; the `username` column is a foreign key).
s-only-valid-sessions : ∀ (ds : WStore) → Store-resolve ds → ∀ (i u : Nat) →
  Nth (WStore.ssess ds) i ≡ just (u , false) →
  ∃[ acc ] s-account-at ds u ≡ just acc
s-only-valid-sessions ds (_ , _ , r₃ , _ , _ , _) i u eq
  with Nth-just (WStore.saccs ds) u (r₃ eq)
... | (name , acc) , equ =
  acc , subst (λ r → s-account-of r ≡ just acc) (sym equ) refl

--------------------------------------------------------------------------------
-- 7.5 The used-id lists and their laws
--------------------------------------------------------------------------------

s-used-post-ids : WStore → List Nat
s-used-post-ids ds = s-iota (length (WStore.sposts ds))

s-used-session-ids : WStore → List Nat
s-used-session-ids ds = s-iota (length (WStore.ssess ds))

-- `only-used-pids`: an id is used exactly when `post-at` answers something.
s-only-used-pids : ∀ (ds : WStore) (i : Nat) →
  (i ∈ s-used-post-ids ds → s-post-at ds i ≢ nothing)
  × (i ∉ s-used-post-ids ds → s-post-at ds i ≡ nothing)
s-only-used-pids ds i =
  ( λ m → s-post-at-row⇒present ds i
            (λ eq → ⊥-elim
              (nothing≢just (trans (sym eq) (proj₂ (Nth-just (WStore.sposts ds) i (s-iota-∈-< m)))))) )
  , ( λ ¬m → s-post-at-nothing⇒row-nothing-sym ds i
               (s-nth-nothing (WStore.sposts ds) i (λ h → ¬m (s-<-∈-iota h))) )

-- `only-used-sids`: an id is used exactly when `session-at` is not `unused`.
s-only-used-sids : ∀ (ds : WStore) (i : Nat) →
  (i ∈ s-used-session-ids ds → s-session-at ds i ≢ unused)
  × (i ∉ s-used-session-ids ds → s-session-at ds i ≡ unused)
s-only-used-sids ds i =
  ( λ m → s-session-at-row⇒not-unused ds i
            (λ eq → ⊥-elim
              (nothing≢just (trans (sym eq) (proj₂ (Nth-just (WStore.ssess ds) i (s-iota-∈-< m)))))) )
  , ( λ ¬m → s-session-at-no-row⇒unused ds i
               (s-nth-nothing (WStore.ssess ds) i (λ h → ¬m (s-<-∈-iota h))) )

-- The used-id list has exactly the stored rows: one id per row, and no id
-- without a row (↔ `prop_used_ids_are_exactly_the_rows`).
s-used-ids-are-the-rows : ∀ (ds : WStore) (i : Nat) →
  (i ∈ s-used-post-ids ds → ∃[ row ] Nth (WStore.sposts ds) i ≡ just row)
  × (i ∈ s-used-session-ids ds → ∃[ s ] Nth (WStore.ssess ds) i ≡ just s)
  × (i ∉ s-used-post-ids ds → Nth (WStore.sposts ds) i ≡ nothing)
  × (i ∉ s-used-session-ids ds → Nth (WStore.ssess ds) i ≡ nothing)
s-used-ids-are-the-rows ds i =
  ( λ m → Nth-just (WStore.sposts ds) i (s-iota-∈-< m) )
  , ( λ m → Nth-just (WStore.ssess ds) i (s-iota-∈-< m) )
  , ( λ ¬m → s-nth-nothing (WStore.sposts ds) i (λ h → ¬m (s-<-∈-iota h)) )
  , ( λ ¬m → s-nth-nothing (WStore.ssess ds) i (λ h → ¬m (s-<-∈-iota h)) )

--------------------------------------------------------------------------------
-- 7.6 Follows and newest-first
--
-- `follows` is the stored edge set. The `(follower, followee)` primary key
-- collapses duplicates, exactly like `add-follower` is idempotent, so the
-- relation is unique, exhaustive over the stored edges, and stores nothing
-- else. `newest-first` reads `timelines` back with `post_id` as its key, so
-- it too is unique (`no-duplicate-posts`) and lists exactly the stored posts.
-- The model keeps `s-newest-first = dedup stls` and relies on the invariant
-- that the `timelines` list order is exactly `seq` order (each new post is
-- appended with a larger `seq`), which is what the implementation's
-- `order(seq desc, post_id asc)` reproduces, including on `seq` ties; the
-- unit test `newest_first_is_newest_first_and_unique` is the only place ties
-- are exercised.

s-follow-edges : WStore → List (Nat × Nat)
s-follow-edges ds = dedup (≟× _≟ₙ_ _≟ₙ_) (WStore.sfols ds)

-- `follows f e` is `true` exactly for the edges of `s-follow-edges`: the
-- relation is a set, it contains every stored edge, and nothing else.
s-follows-iff-edge : ∀ (ds : WStore) →
  uniq (s-follow-edges ds)
  × (∀ {x : Nat × Nat} → x ∈ WStore.sfols ds → x ∈ s-follow-edges ds)
  × (∀ {x : Nat × Nat} → x ∈ s-follow-edges ds → x ∈ WStore.sfols ds)
s-follows-iff-edge ds = uniq-dedup-on (≟× _≟ₙ_ _≟ₙ_) (WStore.sfols ds)

s-newest-first : WStore → List Nat
s-newest-first ds = dedup _≟ₙ_ (WStore.stls ds)

-- `newest-first` lists each post at most once and exactly the stored posts
-- (spec `no-duplicate-posts`; ↔ `prop_newest_first_is_unique_and_ordered`).
s-newest-first-uniq : ∀ (ds : WStore) →
  uniq (s-newest-first ds)
  × (∀ {p} → p ∈ WStore.stls ds → p ∈ s-newest-first ds)
  × (∀ {p} → p ∈ s-newest-first ds → p ∈ WStore.stls ds)
s-newest-first-uniq ds = uniq-dedup-on _≟ₙ_ (WStore.stls ds)

-- Every post on the timeline is a stored post, so `post-at` answers something
-- for it (spec `only-valid-posts`; ↔ `prop_newest_first_posts_exist`).
s-only-valid-posts : ∀ (ds : WStore) → Store-resolve ds → ∀ {p : Nat} →
  p ∈ s-newest-first ds → s-post-at ds p ≢ nothing
s-only-valid-posts ds (_ , _ , _ , _ , r₅ , _) {p} m∈ =
  s-post-at-row⇒present ds p
    (λ ¬row → nothing≢just
      (trans (sym ¬row)
        (proj₂ (Nth-just (WStore.sposts ds) p
          (r₅ (proj₂ (s-∈⇒Nth-ₙ (WStore.stls ds)
            (dedup-from-⊆ _≟ₙ_ [] (WStore.stls ds) m∈))))))))
--------------------------------------------------------------------------------
-- 7.7 Likes: the stored rows of the `likes` table
--
-- `Post.likes` is stored: one `likes` row per (post, liker) pair, keyed by
-- `(post_id, username)`. `like-post` has no `user ∉ likes` precondition, so
-- re-liking is idempotent and the primary key collapses duplicate rows —
-- the model does the same with `dedup`, exactly the `INSERT OR IGNORE`
-- collapse — and the deduplicated list is duplicate-free, which is
-- `no-duplicate-likes`. Both columns are foreign keys, so a like exists
-- only for a stored post by a registered account (↔
-- `prop_likes_match_the_model`, `likes_primary_key_is_unique`, and
-- `prop_duplicate_inserts_are_deduplicated`).
--
-- The Rust accessor presents the likers in ascending username order — a
-- deterministic total order, the same tie-break pattern `newest_first`
-- uses. The model below is order-agnostic, matching the spec's order-free
-- `uniq` invariant (`return-post` only counts the likes); a sorted model
-- would need a total order on String, which the spec does not require.
--------------------------------------------------------------------------------

-- Membership gives a position: an element of the list resolves at some
-- index, for any decidable type (the like rows are pairs of positions).
s-∈⇒Nth : ∀ {a : Set} (≟ₖ : DecidableEquality a) (xs : List a) {x : a} →
  x ∈ xs → ∃[ i ] Nth xs i ≡ just x
s-∈⇒Nth ≟ₖ (y ∷ ys) {x} m∈ with ≟ₖ x y
... | yes p    = zero , cong just (sym p)
... | no x≢y with m∈
...   | here       = ⊥-elim (x≢y refl)
...   | there m′ with s-∈⇒Nth ≟ₖ ys m′
...     | (i , eq) = suc i , eq

-- One Bool per stored like row: `true` exactly at the rows whose post
-- position is `i`.
s-like-decisions : Nat → List (Nat × Nat) → List Bool
s-like-decisions _ []       = []
s-like-decisions i (x ∷ xs) = (proj₁ x ==ₙ i) ∷ s-like-decisions i xs

-- Keep exactly the rows whose decision is `true`, in stored order.
s-like-filter : List (Nat × Nat) → List Bool → List (Nat × Nat)
s-like-filter []          _          = []
s-like-filter _           []         = []
s-like-filter (x ∷ xs) (true ∷ bs)  = x ∷ s-like-filter xs bs
s-like-filter (x ∷ xs) (false ∷ bs) = s-like-filter xs bs

-- The stored like rows whose post position is `i`, in stored order.
s-like-rows : WStore → Nat → List (Nat × Nat)
s-like-rows ds i =
  s-like-filter (WStore.slikes ds) (s-like-decisions i (WStore.slikes ds))

-- A kept row is kept at a position where the decision is `true`.
s-like-filter-pos : ∀ (xs : List (Nat × Nat)) (bs : List Bool) (x : Nat × Nat) →
  x ∈ s-like-filter xs bs →
  ∃[ k ] Nth xs k ≡ just x ∧ Nth bs k ≡ just true
s-like-filter-pos []          bs x ()
s-like-filter-pos (x′ ∷ xs) [] x ()
s-like-filter-pos (x′ ∷ xs) (true ∷ bs) .x′ here = zero , refl , refl
s-like-filter-pos (x′ ∷ xs) (true ∷ bs) x (there m)
  with s-like-filter-pos xs bs x m
... | (k , eq , eqt) = suc k , eq , eqt
s-like-filter-pos (x′ ∷ xs) (false ∷ bs) x m
  with s-like-filter-pos xs bs x m
... | (k , eq , eqt) = suc k , eq , eqt

-- Conversely, a row whose decision is `true` is kept.
s-like-filter-complete : ∀ (xs : List (Nat × Nat)) (bs : List Bool)
  (k : Nat) (x : Nat × Nat) →
  Nth xs k ≡ just x → Nth bs k ≡ just true → x ∈ s-like-filter xs bs
s-like-filter-complete (_ ∷ _) (true ∷ _) zero _ refl _ = here
s-like-filter-complete (x′ ∷ xs) (true ∷ bs) (suc k) x eq eqt =
  there (s-like-filter-complete xs bs k x eq eqt)
s-like-filter-complete (x′ ∷ xs) (false ∷ bs) zero x eq ()
s-like-filter-complete (x′ ∷ xs) (false ∷ bs) (suc k) x eq eqt =
  s-like-filter-complete xs bs k x eq eqt

-- The decision at position `k` is the one for the row at `k`.
s-like-decisions-nth : ∀ (i k : Nat) (xs : List (Nat × Nat)) (x : Nat × Nat) →
  Nth xs k ≡ just x →
  Nth (s-like-decisions i xs) k ≡ just (proj₁ x ==ₙ i)
s-like-decisions-nth i zero (x′ ∷ _) .x′ refl = refl
s-like-decisions-nth i (suc k) (_ ∷ xs) x eq = s-like-decisions-nth i k xs x eq
s-like-decisions-nth i k [] x ()

-- `x ∈ map f xs` means some input element maps to `x`, and conversely.
s-map-∈ : ∀ {a b : Set} (f : a → b) (xs : List a) (y : b) →
  y ∈ map f xs → ∃[ x ] x ∈ xs ∧ f x ≡ y
s-map-∈ f (x ∷ xs) .(f x) here = x , here , refl
s-map-∈ f (x ∷ xs) y (there m)
  with s-map-∈ f xs y m
... | (z , m′ , eq) = z , there m′ , eq

s-∈-map : ∀ {a b : Set} (f : a → b) (xs : List a) (x : a) →
  x ∈ xs → f x ∈ map f xs
s-∈-map f (x′ ∷ _) .x′ here = here
s-∈-map f (_ ∷ xs) x (there m) = there (s-∈-map f xs x m)

-- `proj₁ x ≡ i` makes the decision `proj₁ x ==ₙ i` true.
s-post⇒true : ∀ {x : Nat × Nat} {i : Nat} → proj₁ x ≡ i → proj₁ x ==ₙ i ≡ true
s-post⇒true {x} {i} eq = subst (λ z → z ==ₙ i ≡ true) (sym eq) (==ₙ-refl i)

-- The likers of post position `i`: the deduplicated usernames of the stored
-- rows at `i`.
s-likes : WStore → Nat → List String
s-likes ds i =
  dedup _≟ₛ_ (map (s-username-at ds ∘ proj₂) (s-like-rows ds i))

-- The likers are duplicate-free (spec `no-duplicate-likes`).
s-no-duplicate-likes : ∀ (ds : WStore) (i : Nat) → uniq (s-likes ds i)
s-no-duplicate-likes ds i =
  (uniq-dedup-on _≟ₛ_ (map (s-username-at ds ∘ proj₂) (s-like-rows ds i))) .proj₁

-- Soundness: a listed username is the username of a stored like row whose
-- post position is `i`.
s-likes-∈-sound : ∀ (ds : WStore) (i : Nat) (u : String) →
  u ∈ s-likes ds i →
  ∃[ l ] l ∈ WStore.slikes ds ∧ proj₁ l ≡ i ∧ s-username-at ds (proj₂ l) ≡ u
s-likes-∈-sound ds i u m∈
  with dedup-from-⊆ _≟ₛ_ [] (map (s-username-at ds ∘ proj₂) (s-like-rows ds i)) m∈
... | row∈map
  with s-map-∈ (s-username-at ds ∘ proj₂) (s-like-rows ds i) u row∈map
... | (l , l∈rows , eq)
  with s-like-filter-pos (WStore.slikes ds)
                         (s-like-decisions i (WStore.slikes ds)) l l∈rows
... | (k , equ , eqt)
  with s-like-decisions-nth i k (WStore.slikes ds) l equ
... | dec =
  l , Nth-∈ (WStore.slikes ds) k (Nth-< (WStore.slikes ds) k equ) equ
    , ==ₙ-true⇒≡ (just-injective (trans (sym dec) eqt))
    , eq

-- Completeness: every stored like row at post position `i` contributes its
-- username to the list.
s-likes-∈-complete : ∀ (ds : WStore) (i : Nat) (l : Nat × Nat) →
  l ∈ WStore.slikes ds → proj₁ l ≡ i →
  s-username-at ds (proj₂ l) ∈ s-likes ds i
s-likes-∈-complete ds i l l∈slikes post-eq
  with s-∈⇒Nth (≟× _≟ₙ_ _≟ₙ_) (WStore.slikes ds) l∈slikes
... | (k , equ) =
  dedup-from-complete _≟ₛ_ []
    (map (s-username-at ds ∘ proj₂) (s-like-rows ds i))
    (s-username-at ds (proj₂ l)) ∈[]
    (s-∈-map (s-username-at ds ∘ proj₂) (s-like-rows ds i) l
      (s-like-filter-complete (WStore.slikes ds)
        (s-like-decisions i (WStore.slikes ds))
        k l equ
        (trans (s-like-decisions-nth i k (WStore.slikes ds) l equ)
               (cong just (s-post⇒true {x = l} post-eq)))))

-- Soundness and completeness together: a username is listed exactly when a
-- stored like row at position `i` carries it (spec `no-duplicate-likes`;
-- ↔ `prop_likes_match_the_model`).
s-likes-∈-iff-row : ∀ (ds : WStore) (i : Nat) →
  (∀ {u : String} → u ∈ s-likes ds i →
    ∃[ l ] l ∈ WStore.slikes ds ∧ proj₁ l ≡ i ∧ s-username-at ds (proj₂ l) ≡ u)
  × (∀ {l : Nat × Nat} → l ∈ WStore.slikes ds → proj₁ l ≡ i →
    s-username-at ds (proj₂ l) ∈ s-likes ds i)
s-likes-∈-iff-row ds i =
    ( λ {u} m → s-likes-∈-sound ds i u m )
  , ( λ {l} → s-likes-∈-complete ds i l )
--------------------------------------------------------------------------------
-- 8. Step transitions
--
-- `backend/src/step.rs` implements the `Step` relation of
-- `spec/Twitter.agda` over the Diesel/SQLite store. This section models the
-- store as `TStore` (the rows the QuickCheck generator in
-- `backend/tests/step.rs` drives), commands as `TCommand` and outcomes as
-- `TResult`, and defines `t-step` as a direct transcription of the Rust
-- `step`. Each theorem states one `Step` constructor observationally — a
-- post-state equation — and is named exactly as the unit tests in
-- `src/step.rs` and the properties in `tests/step.rs` reference it.
--
-- Ids are `Nat`, handed out by the counters `ts-npid`/`ts-nsid`
-- (`AUTOINCREMENT`, mirroring `CreateNew`). A session row exists exactly
-- once its id has been used (a login), carrying the revoked flag; `unused`
-- is the absence of a row (`World.only-used-sids`). A post row is kept as a
-- tombstone after `delete-post` (its timeline entry and id stay used).
--------------------------------------------------------------------------------

-- 8.1 Model types

record TPost : Set where
  constructor tpost
  field
    tp-id      : Nat
    tp-author  : String
    tp-text    : String
    tp-vis     : Visibility
    tp-status  : PostStatus
    tp-likes   : List String
    tp-replies : List Nat
    tp-parent  : Maybe Nat

record TStore : Set where
  constructor tstore
  field
    ts-accs  : List (String × (String × Visibility))
    ts-posts : List TPost
    ts-sess  : List (Nat × String × Bool)
    ts-fols  : List (String × String)
    ts-tls   : List Nat
    ts-npid  : Nat
    ts-nsid  : Nat

-- Bring the record projections into scope (the `tp-`/`ts-` prefixes make a
-- collision with the spec or earlier sections impossible).
open TPost
open TStore

data TCommand : Set where
  tc-publish   : Nat → String → Maybe Nat → TCommand
  tc-delete    : Nat → Nat → TCommand
  tc-read-post : Maybe Nat → Nat → TCommand
  tc-personal  : Nat → Nat → TCommand
  tc-global    : Maybe Nat → Nat → TCommand
  tc-auth      : String → String → TCommand
  tc-revoke    : Nat → TCommand
  tc-register  : String → String → TCommand
  tc-follow    : Nat → String → TCommand
  tc-unfollow  : Nat → String → TCommand
  tc-like      : Nat → Nat → TCommand
  tc-unlike    : Nat → Nat → TCommand

data TResult : Set where
  tr-success           : TResult
  tr-denied            : TResult
  tr-expired           : TResult
  tr-login-failed      : TResult
  tr-signup-failed     : TResult
  tr-returned-timeline : List Nat → TResult
  tr-issued-session    : Nat → TResult
  tr-created-post      : Nat → TResult
  tr-returned-post     : String → String → Nat → List Nat → TResult

-- `extract-sid`: the session id a command carries, if any.
t-extract-sid : TCommand → Maybe Nat
t-extract-sid (tc-publish   sid _ _) = just sid
t-extract-sid (tc-delete    sid _)   = just sid
t-extract-sid (tc-read-post msid _)  = msid
t-extract-sid (tc-personal  sid _)   = just sid
t-extract-sid (tc-global    msid _)  = msid
t-extract-sid (tc-auth      _ _)     = nothing
t-extract-sid (tc-revoke    sid)     = just sid
t-extract-sid (tc-register  _ _)     = nothing
t-extract-sid (tc-follow    sid _)   = just sid
t-extract-sid (tc-unfollow  sid _)   = just sid
t-extract-sid (tc-like      sid _)   = just sid
t-extract-sid (tc-unlike    sid _)   = just sid

-- 8.2 Lookups and accessors
--
-- Rows are keyed lists in insertion order; a lookup finds the first row with
-- the key (the schema's primary keys make that the only one).

accs-lookup :
  List (String × (String × Visibility)) → String → Maybe (String × Visibility)
accs-lookup []           _ = nothing
accs-lookup ((u , c) ∷ xs) y with u ≟ₛ y
... | yes _ = just c
... | no  _ = accs-lookup xs y

posts-lookup : List TPost → Nat → Maybe TPost
posts-lookup []       _ = nothing
posts-lookup (p ∷ ps) k with tp-id p ≟ₙ k
... | yes _ = just p
... | no  _ = posts-lookup ps k

sess-lookup : List (Nat × String × Bool) → Nat → Maybe (String × Bool)
sess-lookup []             _ = nothing
sess-lookup ((s , u , r) ∷ es) k with s ≟ₙ k
... | yes _ = just (u , r)
... | no  _ = sess-lookup es k

fol-∈? : (String × String) → List (String × String) → Bool
fol-∈? _        []           = false
fol-∈? (x , y) ((a , b) ∷ fs)
  with x ≟ₛ a | y ≟ₛ b
... | yes _ | yes _ = true
... | _     | _     = fol-∈? (x , y) fs

-- The `World` accessors of `spec/Twitter.agda`, read off the store.
t-account-at : TStore → String → Maybe (String × Visibility)
t-account-at S u = accs-lookup (ts-accs S) u

t-post-at : TStore → Nat → Maybe TPost
t-post-at S pid = posts-lookup (ts-posts S) pid

t-session-at : TStore → Nat → SessionStatus
t-session-at S sid
  with sess-lookup (ts-sess S) sid
... | just (u , false) = active u
... | just (u , true)  = revoked
... | nothing          = unused

t-follows : TStore → String → String → Bool
t-follows S x y = fol-∈? (x , y) (ts-fols S)

t-newest-first : TStore → List Nat
t-newest-first S = ts-tls S

-- 8.3 Predicates
--
-- `can-have-valid-session`, `can-read-post`, `is-post-public` and
-- `follows-post-author` from the spec, as booleans/`Maybe`s.  The
-- readability and public predicates come in a pid-based form (they look the
-- post up themselves) and, where a theorem drives `t-post-at` before the
-- check, a post-based form (they decide on a post in hand): driving a `with`
-- scrutinee unfolds every function whose body contains the scrutinee's
-- subterms, so a pid-based predicate would be destroyed in a proof that
-- drives `t-post-at` first.

-- `t-valid?` is `just (user , default-visibility)` exactly for a session that
-- is `active` and whose owner has an account (`only-valid-sessions`); the
-- visibility is the account's `default-visibility`, which `publish` needs.
t-valid? : TStore → Nat → Maybe (String × Visibility)
t-valid? S sid
  with sess-lookup (ts-sess S) sid
... | nothing         = nothing
... | just (u , true) = nothing
... | just (u , false)
  with accs-lookup (ts-accs S) u
... | nothing       = nothing
... | just (pw , vis) = just (u , vis)

-- `t-can-read?` mirrors `can-read-post`, but takes the validated user `u`
-- (the dispatcher checks the session first, so that layer is factored out)
-- and looks the post up with `posts-lookup` directly.  Its body stays free
-- of `t-valid?` and `t-post-at`: driving a `with` scrutinee unfolds every
-- function whose body contains the scrutinee's subterms, so a predicate
-- calling either would be destroyed in a proof that drives them.
t-can-read? : TStore → String → Nat → Bool
t-can-read? S u pid
  with posts-lookup (ts-posts S) pid
... | nothing = false
... | just p
  with tp-status p
... | deleted = false
... | live
  with tp-vis p
... | everyone       = true
... | followers-only = t-follows S u (tp-author p)

-- `t-can-read-post?` decides readability of a post that is already in hand.
-- The `read-post` branch looks the post up before checking readability (as
-- `src/step.rs` does), so it decides readability on the looked-up post:
-- once `t-post-at` has been driven, a predicate whose body still contains
-- `posts-lookup` would be destroyed by the `with` motive.
t-can-read-post? : TStore → String → TPost → Bool
t-can-read-post? S u p
  with tp-status p
... | deleted = false
... | live
  with tp-vis p
... | everyone       = true
... | followers-only = t-follows S u (tp-author p)

-- `is-post-public`, pid-based: used by the anonymous global timeline, where
-- nothing is driven, so the internal lookup is harmless.
t-is-public? : TStore → Nat → Bool
t-is-public? S pid
  with t-post-at S pid
... | nothing = false
... | just p
  with tp-vis p | tp-status p
... | everyone | live    = true
... | _        | _       = false

-- `is-post-public`, post-based: the anonymous `read-post` branch decides it
-- on the post `t-post-at` has produced.
t-is-public-post? : TPost → Bool
t-is-public-post? p
  with tp-vis p | tp-status p
... | everyone | live    = true
... | _        | _       = false

-- The reflection of `is-post-public` (spec/Twitter.agda:342) into the
-- decision the anonymous read makes: the three clauses below are the spec's
-- `yes`/`no` branches by cases on the post's visibility and status — the
-- `everyone` + `live` post decides `true`, the `followers-only` post (any
-- status) and the `deleted` post (any visibility) decide `false`.  The
-- anonymous-shape property in `tests/step.rs`
-- (`prop_read_post_anonymous_shapes`) drives one post per branch and checks
-- the answer it lands in; `t-is-public-post?-iff` below is the
-- characterization they add up to.

t-is-public-post?-everyone-live :
  ∀ id u txt likes replies parent →
  t-is-public-post? (tpost id u txt everyone live likes replies parent) ≡ true
t-is-public-post?-everyone-live id u txt likes replies parent = refl

t-is-public-post?-followers-only :
  ∀ id u txt status likes replies parent →
  t-is-public-post? (tpost id u txt followers-only status likes replies parent) ≡ false
t-is-public-post?-followers-only id u txt status likes replies parent = refl

-- The `deleted` branch is split on the visibility: the definition's `with`
-- case-splits on the visibility first, so a variable one gets stuck even
-- though the status already rules the `everyone | live` clause out.
t-is-public-post?-deleted :
  ∀ id u txt vis likes replies parent →
  t-is-public-post? (tpost id u txt vis deleted likes replies parent) ≡ false
t-is-public-post?-deleted id u txt everyone likes replies parent = refl
t-is-public-post?-deleted id u txt followers-only likes replies parent = refl

-- The disjointness of the constructors the decision matches on, for the
-- impossible branches of the iff below.
false≢true              : false ≡ true → ⊥            ; false≢true ()
deleted≢live            : deleted ≡ live → ⊥          ; deleted≢live ()
followers-only≢everyone : followers-only ≡ everyone → ⊥ ; followers-only≢everyone ()

-- `t-is-public-post?` decides `true` exactly for the `everyone` + `live`
-- post: the spec's `is-post-public` answers `yes` on it and `no` on a
-- `followers-only` or `deleted` post, and the anonymous read returns the post
-- exactly when the decision is `true` (`t-read-anon`,
-- `t-read-post-anonymous`/`-denied`).  Both directions are by cases on the
-- post's visibility and status; the impossible branches are the
-- disjointnesses above.
t-is-public-post?-iff :
  ∀ p →
    (t-is-public-post? p ≡ true  → tp-vis p ≡ everyone × tp-status p ≡ live)
      × (tp-vis p ≡ everyone × tp-status p ≡ live → t-is-public-post? p ≡ true)
t-is-public-post?-iff p
  with tp-vis p | tp-status p
... | everyone | live          = (λ _ → refl , refl) , λ _ → refl
... | everyone | deleted       = (λ h → ⊥-elim (false≢true h)) , λ h → ⊥-elim (deleted≢live (proj₂ h))
... | followers-only | live    = (λ h → ⊥-elim (false≢true h)) , λ h → ⊥-elim (followers-only≢everyone (proj₁ h))
... | followers-only | deleted = (λ h → ⊥-elim (false≢true h)) , λ h → ⊥-elim (followers-only≢everyone (proj₁ h))

-- The decision is exhaustive: every post decides `true` or `false` — the
-- case split `t-read-anon-cases` (§8.6) drives, stated with the decision at
-- the top level so the `with` reaches it.
t-is-public-post?-dec :
  ∀ p → (t-is-public-post? p ≡ true) ⊎ (t-is-public-post? p ≡ false)
t-is-public-post?-dec p
  with t-is-public-post? p
... | true  = inj₁ refl
... | false = inj₂ refl

-- The reflection of `can-read-post` (spec/Twitter.agda:285) into the
-- decision the logged-in read makes: `t-can-read-post?` answers `true`
-- exactly for the live post that is `everyone`-visible or `followers-only`
-- with `u` following its author — the spec's `CanReadPost`
-- (`post-is-public` / `post-is-private`) minus the session layer, which the
-- dispatcher decides first (`t-valid?`) and the property's model checks
-- with `can_read`.  Both directions are by cases on the post's status, its
-- visibility and the follow edge; the impossible branches are the
-- disjointnesses above.  The logged-in-shape property in `tests/step.rs`
-- (`prop_read_post_logged_in_shapes`) drives one post per branch and checks
-- the answer it lands in; `t-read-post-cases` (§8.6) is the case split the
-- property's per-branch equations add up to.
t-can-read-post?-iff :
  ∀ S u p →
    (t-can-read-post? S u p ≡ true →
     tp-status p ≡ live
     × (tp-vis p ≡ everyone
        ⊎ (tp-vis p ≡ followers-only × t-follows S u (tp-author p) ≡ true)))
  × (tp-status p ≡ live
     × (tp-vis p ≡ everyone
        ⊎ (tp-vis p ≡ followers-only × t-follows S u (tp-author p) ≡ true))
     → t-can-read-post? S u p ≡ true)
-- The three scrutinees are driven in the order the definition hides them —
-- status, visibility, then the follow edge — so the decision unfolds to the
-- branch each case lands in, and the hypothesis's `t-follows` is abstracted
-- along with it.
t-can-read-post?-iff S u p
  with tp-status p
... | deleted = (λ h → ⊥-elim (false≢true h)) , λ h → ⊥-elim (deleted≢live (proj₁ h))
... | live
  with tp-vis p
... | everyone = (λ _ → refl , inj₁ refl) , λ _ → refl
... | followers-only
  with t-follows S u (tp-author p)
... | true  = (λ _ → refl , inj₂ (refl , refl)) , λ _ → refl
... | false = (λ h → ⊥-elim (false≢true h))
            , λ { (refl , inj₁ v) → ⊥-elim (followers-only≢everyone v)
                ; (refl , inj₂ (_ , f)) → ⊥-elim (false≢true f)
                }

-- The decision is exhaustive: every post in hand decides `true` or `false` —
-- the case split `t-read-post-cases` (§8.6) drives, stated with the decision
-- at the top level so the `with` reaches it.
t-can-read-post?-dec :
  ∀ S u p → (t-can-read-post? S u p ≡ true) ⊎ (t-can-read-post? S u p ≡ false)
t-can-read-post?-dec S u p
  with t-can-read-post? S u p
... | true  = inj₁ refl
... | false = inj₂ refl

t-follows-author? : TStore → String → Nat → Bool
t-follows-author? S u pid
  with t-post-at S pid
... | just p    = t-follows S u (tp-author p)
... | nothing   = false

-- 8.4 Store updates
--
-- Each transition's write is a small, total list update. `t-update-post`
-- edits the row with a given id in place (the schema keeps the row, so
-- `delete-post` is a status flip, not a removal); the like and follow updates
-- are set-like, mirroring the `INSERT OR IGNORE` / primary-key collapse the
-- Rust uses and the spec's `add-follower` / `remove-follower`.

-- Flip the revoked flag of the session row with the given id; other rows (and
-- their flags) are untouched. `logout` keeps the row — the id stays used.
t-revoke-sess : List (Nat × String × Bool) → Nat → List (Nat × String × Bool)
t-revoke-sess []               _   = []
t-revoke-sess ((s , u , r) ∷ es) sid
  with s ≟ₙ sid
... | yes _ = (s , u , true) ∷ t-revoke-sess es sid
... | no  _ = (s , u , r) ∷ t-revoke-sess es sid

-- Apply `g` to the row with id `pid`, leaving every other row alone.
t-update-post : (TPost → TPost) → Nat → List TPost → List TPost
t-update-post g pid []           = []
t-update-post g pid (p ∷ ps)
  with tp-id p ≟ₙ pid
... | yes _ = g p ∷ ps
... | no  _ = p ∷ t-update-post g pid ps

-- `Post.likes` is the deduplicated set of likers (`no-duplicate-likes`):
-- adding a user already in the list is a no-op (`like-post` is idempotent),
-- and removing one that is absent is a no-op.
t-add-like : String → List String → List String
t-add-like u xs
  with ∈-decidable u xs
... | yes _ = xs
... | no  _ = u ∷ xs

t-remove-like : String → List String → List String
t-remove-like u []       = []
t-remove-like u (x ∷ xs)
  with u ≟ₛ x
... | yes _ = xs
... | no  _ = x ∷ t-remove-like u xs

-- `World.follows` is the stored edge set (`add-follower` collapses a repeat):
-- adding an existing edge is a no-op, removing an absent one is a no-op.
t-add-fol : List (String × String) → String → String → List (String × String)
t-add-fol fs x y
  with fol-∈? (x , y) fs
... | true  = fs
... | false = (x , y) ∷ fs

t-remove-fol : List (String × String) → String → String → List (String × String)
t-remove-fol []           _   _ = []
t-remove-fol ((a , b) ∷ fs) x y
  with x ≟ₛ a | y ≟ₛ b
... | yes _ | yes _ = fs
... | _     | _     = (a , b) ∷ t-remove-fol fs x y

-- `filter` / `take` over the timeline (ids are `Nat`).
t-filter? : (Nat → Bool) → List Nat → List Nat
t-filter? f []       = []
t-filter? f (x ∷ xs)
  with f x
... | true  = x ∷ t-filter? f xs
... | false = t-filter? f xs

t-take : Nat → List Nat → List Nat
t-take zero    _        = []
t-take (suc k) []       = []
t-take (suc k) (x ∷ xs) = x ∷ t-take k xs

-- `return-post`: the like *count* and the reply list of a stored post.
t-return : TPost → TResult
t-return p =
  tr-returned-post (tp-author p) (tp-text p) (length (tp-likes p)) (tp-replies p)

-- `new-reply`'s visibility rule: an `everyone` parent passes the account's
-- default visibility through; a `followers-only` parent forces `followers-only`.
t-reply-vis : Visibility → Visibility → Visibility
t-reply-vis default-vis everyone       = default-vis
t-reply-vis default-vis followers-only = followers-only
-- 8.5 The dispatcher
--
-- `t-step` is a direct transcription of `backend/src/step.rs`'s `step`: one
-- clause per `Command`, and the write of each clause is the §8.4 update
-- applied to the pre-state.  A branch whose body is a nested `with` is always
-- the last branch of its enclosing `with` — the nested block absorbs every
-- following `...` line — so each command's checks nest one scrutinee per
-- `with` rather than flattening them into a multi-scrutinee block.

-- The anonymous `read-post` check, factored out: a post that exists, is
-- `everyone` and live is readable anonymously; a missing, deleted or
-- `followers-only` post is `denied` — the spec defines no `Step` constructor
-- for those (documented deviation, mirroring `src/step.rs`).
t-read-anon : TStore → Nat → TStore × TResult
t-read-anon S pid
  with t-post-at S pid
... | nothing = (S , tr-denied)
... | just p
  with t-is-public-post? p
... | true  = (S , t-return p)
... | false = (S , tr-denied)

t-step : TStore → TCommand → TStore × TResult
-- `create-account`: the row `(username , (password , everyone))`; a duplicate
-- username is the schema's unique violation (`signup-failed`).
t-step S (tc-register u pw)
  with accs-lookup (ts-accs S) u
... | just _ = (S , tr-signup-failed)
... | nothing = (tstore ((u , (pw , everyone)) ∷ ts-accs S) (ts-posts S) (ts-sess S) (ts-fols S) (ts-tls S) (ts-npid S) (ts-nsid S) , tr-success)
-- `login` / `failed-login-1` / `failed-login-2`: an unknown user or a wrong
-- password both fail; a match appends the session row `(nsid , u , false)`
-- and issues that id.
t-step S (tc-auth u pw)
  with accs-lookup (ts-accs S) u
... | nothing = (S , tr-login-failed)
... | just (stored , vis)
  with stored ≟ₛ pw
... | no _ = (S , tr-login-failed)
... | yes _ = (tstore (ts-accs S) (ts-posts S) ((ts-nsid S , u , false) ∷ ts-sess S) (ts-fols S) (ts-tls S) (ts-npid S) (suc (ts-nsid S)) , tr-issued-session (ts-nsid S))
-- `logout` / `failed-access`: a valid session's row flips its revoked flag;
-- an unused or revoked id is `expired`.
t-step S (tc-revoke sid)
  with t-valid? S sid
... | nothing = (S , tr-expired)
... | just _ = (tstore (ts-accs S) (ts-posts S) (t-revoke-sess (ts-sess S) sid) (ts-fols S) (ts-tls S) (ts-npid S) (ts-nsid S) , tr-success)
-- `successful-post` / `successful-reply` / `failed-reply` / `failed-access`:
-- a top-level post takes the account's default visibility; a reply must be
-- readable and takes `t-reply-vis` of the parent's visibility.  The new row
-- is prepended and the parent's reply list gets `pid ∷` (newest first).
t-step S (tc-publish sid txt parent)
  with t-valid? S sid
... | nothing = (S , tr-expired)
... | just (u , default-vis)
  with parent
... | nothing = (tstore (ts-accs S) (tpost (ts-npid S) u txt default-vis live [] [] nothing ∷ ts-posts S) (ts-sess S) (ts-fols S) ((ts-npid S) ∷ ts-tls S) (suc (ts-npid S)) (ts-nsid S) , tr-created-post (ts-npid S))
... | just ppid
  with t-can-read? S u ppid
... | false = (S , tr-denied)
... | true
  with t-post-at S ppid
... | nothing = (S , tr-denied)
... | just ppost =
        (tstore (ts-accs S)
                (tpost (ts-npid S) u txt (t-reply-vis default-vis (tp-vis ppost))
                       live [] [] (just ppid)
                 ∷ t-update-post (λ pp → record pp { tp-replies = (ts-npid S) ∷ tp-replies pp })
                                 ppid (ts-posts S))
                (ts-sess S) (ts-fols S) ((ts-npid S) ∷ ts-tls S)
                (suc (ts-npid S)) (ts-nsid S)
                , tr-created-post (ts-npid S))
-- `delete-post` / `failed-delete-missing` / `failed-delete-not-author`: the
-- author flips the status to `deleted`; the row and its timeline entry stay
-- (a tombstone).
t-step S (tc-delete sid pid)
  with t-valid? S sid
... | nothing = (S , tr-expired)
... | just (u , vis)
  with t-post-at S pid
... | nothing = (S , tr-denied)
... | just p
  with tp-author p ≟ₛ u
... | no _ = (S , tr-denied)
... | yes _ = (tstore (ts-accs S) (t-update-post (λ q → record q { tp-status = deleted }) pid (ts-posts S)) (ts-sess S) (ts-fols S) (ts-tls S) (ts-npid S) (ts-nsid S) , tr-success)
-- `failed-like-post` / `failed-unlike-post`: a readable post's like list gains
-- or loses the session's user (`INSERT OR IGNORE` / primary-key collapse).
t-step S (tc-like sid pid)
  with t-valid? S sid
... | nothing = (S , tr-expired)
... | just (u , vis)
  with t-can-read? S u pid
... | false = (S , tr-denied)
... | true = (tstore (ts-accs S) (t-update-post (λ p → record p { tp-likes = t-add-like u (tp-likes p) }) pid (ts-posts S)) (ts-sess S) (ts-fols S) (ts-tls S) (ts-npid S) (ts-nsid S) , tr-success)
t-step S (tc-unlike sid pid)
  with t-valid? S sid
... | nothing = (S , tr-expired)
... | just (u , vis)
  with t-can-read? S u pid
... | false = (S , tr-denied)
... | true = (tstore (ts-accs S) (t-update-post (λ p → record p { tp-likes = t-remove-like u (tp-likes p) }) pid (ts-posts S)) (ts-sess S) (ts-fols S) (ts-tls S) (ts-npid S) (ts-nsid S) , tr-success)
-- `follow-user` / `unfollow-user`: an unregistered followee is `Denied` (the
-- schema's foreign keys; the spec's `follow-user` has no existence premise —
-- documented deviation); the edge set is set-like.
t-step S (tc-follow sid followee)
  with t-valid? S sid
... | nothing = (S , tr-expired)
... | just (u , vis)
  with accs-lookup (ts-accs S) followee
... | nothing = (S , tr-denied)
... | just _ = (tstore (ts-accs S) (ts-posts S) (ts-sess S) (t-add-fol (ts-fols S) u followee) (ts-tls S) (ts-npid S) (ts-nsid S) , tr-success)
t-step S (tc-unfollow sid followee)
  with t-valid? S sid
... | nothing = (S , tr-expired)
... | just (u , vis) = (tstore (ts-accs S) (ts-posts S) (ts-sess S) (t-remove-fol (ts-fols S) u followee) (ts-tls S) (ts-npid S) (ts-nsid S) , tr-success)
-- The timelines: the stored newest-first list, filtered by what the session
-- can read (personal adds the author follow), truncated to `n`.
t-step S (tc-personal sid n)
  with t-valid? S sid
... | nothing = (S , tr-expired)
... | just (u , vis) = (S , tr-returned-timeline (t-take n (t-filter? (t-follows-author? S u) (t-filter? (t-can-read? S u) (ts-tls S)))))
t-step S (tc-global msid n)
  with msid
... | nothing = (S , tr-returned-timeline (t-take n (t-filter? (t-is-public? S) (ts-tls S))))
... | just sid
  with t-valid? S sid
... | nothing = (S , tr-expired)
... | just (u , vis) = (S , tr-returned-timeline (t-take n (t-filter? (t-can-read? S u) (ts-tls S))))
-- `read-post`: anonymously only `everyone`+live posts are returned; logged in,
-- the session must be valid and the post readable.
t-step S (tc-read-post msid pid)
  with msid
... | nothing = t-read-anon S pid
... | just sid
  with t-valid? S sid
... | nothing = (S , tr-expired)
... | just (u , vis)
  with t-post-at S pid
... | nothing = (S , tr-denied)
... | just p
  with t-can-read-post? S u p
... | false = (S , tr-denied)
... | true = (S , t-return p)

-- 8.6 Step theorems
--
-- Each theorem is one `Step` constructor of `spec/Twitter.agda`, stated
-- observationally as a post-state equation and named exactly as the unit tests
-- in `src/step.rs` and the properties in `tests/step.rs` reference it.  The
-- `with` abstraction penetrates `t-step`, so a hypothesis `scrutinee ≡ pattern`
-- selects the branch and the remaining goal — the branch body — closes by
-- `refl`.  String comparisons are stuck for abstract usernames, so those
-- branches take an explicit equality/inequality parameter alongside the `Dec`
-- hypothesis (the spec states them as propositional premises).

--------------------------------------------------------------------------------
-- register / login / logout

-- `create-account`: a fresh username stores `account passwd everyone`.
t-register-fresh :
  ∀ S u pw → accs-lookup (ts-accs S) u ≡ nothing →
  t-step S (tc-register u pw) ≡
  (tstore ((u , (pw , everyone)) ∷ ts-accs S) (ts-posts S) (ts-sess S)
          (ts-fols S) (ts-tls S) (ts-npid S) (ts-nsid S) , tr-success)
t-register-fresh S u pw h
  with accs-lookup (ts-accs S) u | h
... | nothing | refl = refl

-- `failed-create-account`: a duplicate username changes nothing.
t-register-duplicate :
  ∀ S u pw c → accs-lookup (ts-accs S) u ≡ just c →
  t-step S (tc-register u pw) ≡ (S , tr-signup-failed)
t-register-duplicate S u pw c h
  with accs-lookup (ts-accs S) u | h
... | just c' | refl = refl

-- The frame clause of `create-account`, pointwise over `account-at`: a name
-- other than the registered one keeps its answer — the head's decision is
-- the name's inequality (the schema's primary key keeps the usernames
-- distinct, §6).  ↔ the pointwise check of `prop_create_account_frame`.
t-accs-lookup-cons-no :
  ∀ (c : String × Visibility) (xs : List (String × (String × Visibility)))
    (u u' : String) →
  u ≢ u' →
  accs-lookup ((u , c) ∷ xs) u' ≡ accs-lookup xs u'
t-accs-lookup-cons-no c xs u u' ne
  with u ≟ₛ u'
... | yes eq = ⊥-elim (ne eq)
... | no  _  = refl

-- `create-account` in the shape of the spec's clause: the fresh name is
-- stored as `account passwd everyone`, and everything else — every other
-- account, every session, every post, every follow, the timeline — is
-- untouched.  The frame clause is the spec's `∀ {sid pid u1 u2}`.  The
-- head's self-decision `u ≟ₛ u` is driven and its `no` branch ruled out by
-- reflexivity — the schema's primary key stores the name just registered
-- under its own name.  ↔ `prop_create_account_frame`.
t-create-account-frame :
  ∀ S u pw →
  accs-lookup (ts-accs S) u ≡ nothing →
  t-account-at (proj₁ (t-step S (tc-register u pw))) u ≡ just (pw , everyone)
  × (∀ {sid pid u1 u2} →
      u ≢ u1 → u ≢ u2 →
      t-account-at (proj₁ (t-step S (tc-register u pw))) u1 ≡ t-account-at S u1
      ∧ t-session-at (proj₁ (t-step S (tc-register u pw))) sid ≡ t-session-at S sid
      ∧ t-post-at (proj₁ (t-step S (tc-register u pw))) pid ≡ t-post-at S pid
      ∧ t-follows (proj₁ (t-step S (tc-register u pw))) u1 u2 ≡ t-follows S u1 u2
      ∧ t-newest-first (proj₁ (t-step S (tc-register u pw))) ≡ t-newest-first S)
t-create-account-frame S u pw h
  with accs-lookup (ts-accs S) u | h
... | nothing | refl
  with u ≟ₛ u
... | yes _ =
     refl
   , λ {sid} {pid} {u1} {u2} ne1 ne2 →
       t-accs-lookup-cons-no (pw , everyone) (ts-accs S) u u1 ne1
     , refl , refl , refl , refl
... | no ne = ⊥-elim (ne refl)

-- `failed-create-account` in the shape the property's whole-world snapshot
-- checks: every accessor — and the store itself — is identical before and
-- after the duplicate signup.  ↔ `prop_create_account_duplicate`.
t-register-duplicate-inert :
  ∀ S u pw →
  accs-lookup (ts-accs S) u ≢ nothing →
  (∀ {u'} → t-account-at (proj₁ (t-step S (tc-register u pw))) u' ≡ t-account-at S u')
  × (∀ {sid} → t-session-at (proj₁ (t-step S (tc-register u pw))) sid ≡ t-session-at S sid)
  × (∀ {pid} → t-post-at (proj₁ (t-step S (tc-register u pw))) pid ≡ t-post-at S pid)
  × (∀ {u1 u2} → t-follows (proj₁ (t-step S (tc-register u pw))) u1 u2 ≡ t-follows S u1 u2)
  × (t-newest-first (proj₁ (t-step S (tc-register u pw))) ≡ t-newest-first S)
  × (proj₁ (t-step S (tc-register u pw)) ≡ S)
t-register-duplicate-inert S u pw h
  with accs-lookup (ts-accs S) u
... | just _  = refl , refl , refl , refl , refl , refl
... | nothing = ⊥-elim (h refl)

-- `login`: a matching password appends the session row and issues its id.
t-login-success :
  ∀ S u pw vis →
  accs-lookup (ts-accs S) u ≡ just (pw , vis) →
  (pw ≟ₛ pw) ≡ yes refl →
  t-step S (tc-auth u pw) ≡
  (tstore (ts-accs S) (ts-posts S) ((ts-nsid S , u , false) ∷ ts-sess S)
          (ts-fols S) (ts-tls S) (ts-npid S) (suc (ts-nsid S))
          , tr-issued-session (ts-nsid S))
t-login-success S u pw vis h h'
  with accs-lookup (ts-accs S) u | h
... | just (stored , vis') | refl
  with stored ≟ₛ pw | h'
... | yes _ | refl = refl

-- `failed-login-1`: an unknown user.
t-login-failed-no-account :
  ∀ S u pw → accs-lookup (ts-accs S) u ≡ nothing →
  t-step S (tc-auth u pw) ≡ (S , tr-login-failed)
t-login-failed-no-account S u pw h
  with accs-lookup (ts-accs S) u | h
... | nothing | refl = refl

-- `failed-login-2`: a wrong password.
t-login-failed :
  ∀ S u pw vis stored (np : ¬ (stored ≡ pw)) →
  accs-lookup (ts-accs S) u ≡ just (stored , vis) →
  (stored ≟ₛ pw) ≡ no np →
  t-step S (tc-auth u pw) ≡ (S , tr-login-failed)
t-login-failed S u pw vis stored np h h'
  with accs-lookup (ts-accs S) u | h
... | just (st , vi) | refl
  with st ≟ₛ pw | h'
... | no _ | refl = refl

-- `logout`: a valid session's row flips to revoked; the id stays used.
t-logout :
  ∀ S sid u vis →
  t-valid? S sid ≡ just (u , vis) →
  t-step S (tc-revoke sid) ≡
  (tstore (ts-accs S) (ts-posts S) (t-revoke-sess (ts-sess S) sid)
          (ts-fols S) (ts-tls S) (ts-npid S) (ts-nsid S) , tr-success)
t-logout S sid u vis h
  with t-valid? S sid | h
... | just (u' , vis') | refl = refl

-- `failed-access`: every command carrying an invalid session answers `expired`
-- and leaves the store untouched.  The no-session commands (register,
-- authenticate) are ruled out by the `extract-sid` hypothesis.
t-access-inert :
  ∀ S cmd sid →
  t-extract-sid cmd ≡ just sid →
  t-valid? S sid ≡ nothing →
  t-step S cmd ≡ (S , tr-expired)
-- the eight commands whose first check is `t-valid?`
t-access-inert S (tc-publish sid' txt parent) sid h hv
  with t-valid? S sid'
       | subst (λ s → t-valid? S s ≡ nothing) (sym (just-injective h)) hv
... | nothing | refl = refl
t-access-inert S (tc-delete sid' pid') sid h hv
  with t-valid? S sid'
       | subst (λ s → t-valid? S s ≡ nothing) (sym (just-injective h)) hv
... | nothing | refl = refl
t-access-inert S (tc-revoke sid') sid h hv
  with t-valid? S sid'
       | subst (λ s → t-valid? S s ≡ nothing) (sym (just-injective h)) hv
... | nothing | refl = refl
t-access-inert S (tc-follow sid' followee) sid h hv
  with t-valid? S sid'
       | subst (λ s → t-valid? S s ≡ nothing) (sym (just-injective h)) hv
... | nothing | refl = refl
t-access-inert S (tc-unfollow sid' followee) sid h hv
  with t-valid? S sid'
       | subst (λ s → t-valid? S s ≡ nothing) (sym (just-injective h)) hv
... | nothing | refl = refl
t-access-inert S (tc-like sid' pid') sid h hv
  with t-valid? S sid'
       | subst (λ s → t-valid? S s ≡ nothing) (sym (just-injective h)) hv
... | nothing | refl = refl
t-access-inert S (tc-unlike sid' pid') sid h hv
  with t-valid? S sid'
       | subst (λ s → t-valid? S s ≡ nothing) (sym (just-injective h)) hv
... | nothing | refl = refl
t-access-inert S (tc-personal sid' n) sid h hv
  with t-valid? S sid'
       | subst (λ s → t-valid? S s ≡ nothing) (sym (just-injective h)) hv
... | nothing | refl = refl
-- the two commands whose session id is optional (`extract-sid` is the msid)
t-access-inert S (tc-global msid n) sid h hv
  with msid | h
... | just x | refl
  with t-valid? S x | hv
... | nothing | refl = refl
t-access-inert S (tc-read-post msid pid') sid h hv
  with msid | h
... | just x | refl
  with t-valid? S x | hv
... | nothing | refl = refl
-- the two no-session commands: the hypothesis is contradictory
t-access-inert S (tc-auth u pw) sid h hv = ⊥-elim (nothing≢just h)
t-access-inert S (tc-register u pw) sid h hv = ⊥-elim (nothing≢just h)
--------------------------------------------------------------------------------
-- publish / reply

-- `successful-post`: a top-level post takes the account's default visibility,
-- is prepended to the posts and the timeline, and its id is issued.
t-publish-post :
  ∀ S sid txt u dv →
  t-valid? S sid ≡ just (u , dv) →
  t-step S (tc-publish sid txt nothing) ≡
  (tstore (ts-accs S)
          (tpost (ts-npid S) u txt dv live [] [] nothing ∷ ts-posts S)
          (ts-sess S) (ts-fols S) ((ts-npid S) ∷ ts-tls S)
          (suc (ts-npid S)) (ts-nsid S) ,
   tr-created-post (ts-npid S))
t-publish-post S sid txt u dv h
  with t-valid? S sid | h
... | just (u' , dv') | refl = refl

-- `successful-reply`: a reply must be readable; it takes `t-reply-vis` of the
-- parent's visibility, and the parent's reply list gains the new id (newest
-- first).
t-publish-reply :
  ∀ S sid txt ppid u dv ppost →
  t-valid? S sid ≡ just (u , dv) →
  t-can-read? S u ppid ≡ true →
  t-post-at S ppid ≡ just ppost →
  t-step S (tc-publish sid txt (just ppid)) ≡
  (tstore (ts-accs S)
          (tpost (ts-npid S) u txt (t-reply-vis dv (tp-vis ppost))
                 live [] [] (just ppid)
           ∷ t-update-post (λ pp → record pp { tp-replies = (ts-npid S) ∷ tp-replies pp })
                           ppid (ts-posts S))
          (ts-sess S) (ts-fols S) ((ts-npid S) ∷ ts-tls S)
          (suc (ts-npid S)) (ts-nsid S) ,
   tr-created-post (ts-npid S))
-- The checks are driven in the dispatcher's order: valid-session,
-- readability, post-existence.  `t-can-read?` is driven before `t-post-at`
-- because its body contains the post lookup.
t-publish-reply S sid txt ppid u dv ppost h hcr hpa
  with t-valid? S sid | h
... | just (u' , dv') | refl
  with t-can-read? S u ppid | hcr
... | true | refl
  with t-post-at S ppid | hpa
... | just ppost' | refl = refl

-- `failed-reply`: a parent the session cannot read is denied.
t-publish-reply-denied :
  ∀ S sid txt ppid u dv →
  t-valid? S sid ≡ just (u , dv) →
  t-can-read? S u ppid ≡ false →
  t-step S (tc-publish sid txt (just ppid)) ≡ (S , tr-denied)
t-publish-reply-denied S sid txt ppid u dv h hcr
  with t-valid? S sid | h
... | just (u' , dv') | refl
  with t-can-read? S u ppid | hcr
... | false | refl = refl

-- `failed-access` (publish): an invalid session is expired, whatever the
-- parent.
t-publish-expired :
  ∀ S sid txt parent →
  t-valid? S sid ≡ nothing →
  t-step S (tc-publish sid txt parent) ≡ (S , tr-expired)
t-publish-expired S sid txt parent h
  with t-valid? S sid | h
... | nothing | refl = refl

--------------------------------------------------------------------------------
-- delete

-- `delete-post`: the author flips the status to `deleted`; the row and its
-- timeline entry stay (a tombstone), so replies and likes keep their targets.
t-delete :
  ∀ S sid pid u vis p (q : tp-author p ≡ u) →
  t-valid? S sid ≡ just (u , vis) →
  t-post-at S pid ≡ just p →
  (tp-author p ≟ₛ u) ≡ yes q →
  t-step S (tc-delete sid pid) ≡
  (tstore (ts-accs S)
          (t-update-post (λ r → record r { tp-status = deleted }) pid (ts-posts S))
          (ts-sess S) (ts-fols S) (ts-tls S) (ts-npid S) (ts-nsid S) ,
   tr-success)
t-delete S sid pid u vis p q h hpa hq
  with t-valid? S sid | h
... | just (u' , vis') | refl
  with t-post-at S pid | hpa
... | just p' | refl
  with tp-author p ≟ₛ u | hq
... | yes _ | refl = refl

-- `failed-delete-not-author`: a post the session's user did not author is
-- denied; the row is untouched.
t-delete-failed :
  ∀ S sid pid u vis p (np : ¬ (tp-author p ≡ u)) →
  t-valid? S sid ≡ just (u , vis) →
  t-post-at S pid ≡ just p →
  (tp-author p ≟ₛ u) ≡ no np →
  t-step S (tc-delete sid pid) ≡ (S , tr-denied)
t-delete-failed S sid pid u vis p np h hpa hnp
  with t-valid? S sid | h
... | just (u' , vis') | refl
  with t-post-at S pid | hpa
... | just p' | refl
  with tp-author p ≟ₛ u | hnp
... | no _ | refl = refl

-- `failed-delete-non-existant-post`: a missing post is denied.
t-delete-failed-missing :
  ∀ S sid pid u vis →
  t-valid? S sid ≡ just (u , vis) →
  t-post-at S pid ≡ nothing →
  t-step S (tc-delete sid pid) ≡ (S , tr-denied)
t-delete-failed-missing S sid pid u vis h hpa
  with t-valid? S sid | h
... | just (u' , vis') | refl
  with t-post-at S pid | hpa
... | nothing | refl = refl

--------------------------------------------------------------------------------
-- like / unlike

-- `like-post`: a readable post's like list gains the session's user (the
-- schema's primary key collapses a repeat, so the update is set-like).
t-like :
  ∀ S sid pid u vis →
  t-valid? S sid ≡ just (u , vis) →
  t-can-read? S u pid ≡ true →
  t-step S (tc-like sid pid) ≡
  (tstore (ts-accs S)
          (t-update-post (λ p → record p { tp-likes = t-add-like u (tp-likes p) })
                         pid (ts-posts S))
          (ts-sess S) (ts-fols S) (ts-tls S) (ts-npid S) (ts-nsid S) ,
   tr-success)
t-like S sid pid u vis h hcr
  with t-valid? S sid | h
... | just (u' , vis') | refl
  with t-can-read? S u pid | hcr
... | true | refl = refl

-- `unlike-post`: the like list loses the session's user.
t-unlike :
  ∀ S sid pid u vis →
  t-valid? S sid ≡ just (u , vis) →
  t-can-read? S u pid ≡ true →
  t-step S (tc-unlike sid pid) ≡
  (tstore (ts-accs S)
          (t-update-post (λ p → record p { tp-likes = t-remove-like u (tp-likes p) })
                         pid (ts-posts S))
          (ts-sess S) (ts-fols S) (ts-tls S) (ts-npid S) (ts-nsid S) ,
   tr-success)
t-unlike S sid pid u vis h hcr
  with t-valid? S sid | h
... | just (u' , vis') | refl
  with t-can-read? S u pid | hcr
... | true | refl = refl

-- `failed-like-post` / `failed-unlike-post`: a post the session cannot read
-- is denied.
t-like-failed :
  ∀ S sid pid u vis →
  t-valid? S sid ≡ just (u , vis) →
  t-can-read? S u pid ≡ false →
  t-step S (tc-like sid pid) ≡ (S , tr-denied)
t-like-failed S sid pid u vis h hcr
  with t-valid? S sid | h
... | just (u' , vis') | refl
  with t-can-read? S u pid | hcr
... | false | refl = refl

t-unlike-failed :
  ∀ S sid pid u vis →
  t-valid? S sid ≡ just (u , vis) →
  t-can-read? S u pid ≡ false →
  t-step S (tc-unlike sid pid) ≡ (S , tr-denied)
t-unlike-failed S sid pid u vis h hcr
  with t-valid? S sid | h
... | just (u' , vis') | refl
  with t-can-read? S u pid | hcr
... | false | refl = refl

--------------------------------------------------------------------------------
-- follow / unfollow

-- `follow-user`: the followee must be registered (the schema's foreign keys;
-- the spec's `follow-user` has no existence premise — a documented deviation);
-- the edge is added set-like.
t-follow :
  ∀ S sid followee u vis c →
  t-valid? S sid ≡ just (u , vis) →
  accs-lookup (ts-accs S) followee ≡ just c →
  t-step S (tc-follow sid followee) ≡
  (tstore (ts-accs S) (ts-posts S) (ts-sess S)
          (t-add-fol (ts-fols S) u followee)
          (ts-tls S) (ts-npid S) (ts-nsid S) ,
   tr-success)
t-follow S sid followee u vis c h hacc
  with t-valid? S sid | h
... | just (u' , vis') | refl
  with accs-lookup (ts-accs S) followee | hacc
... | just c' | refl = refl

-- the followee's absence: no edge is added; the store is untouched.
t-follow-deviation :
  ∀ S sid followee u vis →
  t-valid? S sid ≡ just (u , vis) →
  accs-lookup (ts-accs S) followee ≡ nothing →
  t-step S (tc-follow sid followee) ≡ (S , tr-denied)
t-follow-deviation S sid followee u vis h hacc
  with t-valid? S sid | h
... | just (u' , vis') | refl
  with accs-lookup (ts-accs S) followee | hacc
... | nothing | refl = refl

-- `unfollow-user`: the edge is removed if present; the store is otherwise
-- untouched.
t-unfollow :
  ∀ S sid followee u vis →
  t-valid? S sid ≡ just (u , vis) →
  t-step S (tc-unfollow sid followee) ≡
  (tstore (ts-accs S) (ts-posts S) (ts-sess S)
          (t-remove-fol (ts-fols S) u followee)
          (ts-tls S) (ts-npid S) (ts-nsid S) ,
   tr-success)
t-unfollow S sid followee u vis h
  with t-valid? S sid | h
... | just (u' , vis') | refl = refl

--------------------------------------------------------------------------------
-- timelines

-- `get-personal-timeline`: the stored newest-first list, filtered by what the
-- session can read plus the posts of authors the user follows, truncated to `n`.
t-timelines :
  ∀ S sid n u vis →
  t-valid? S sid ≡ just (u , vis) →
  t-step S (tc-personal sid n) ≡
  (S , tr-returned-timeline
       (t-take n (t-filter? (t-follows-author? S u)
                            (t-filter? (t-can-read? S u) (ts-tls S)))))
t-timelines S sid n u vis h
  with t-valid? S sid | h
... | just (u' , vis') | refl = refl

-- an invalid session's personal timeline is `expired`.
t-timelines-expired :
  ∀ S sid n →
  t-valid? S sid ≡ nothing →
  t-step S (tc-personal sid n) ≡ (S , tr-expired)
t-timelines-expired S sid n h
  with t-valid? S sid | h
... | nothing | refl = refl

-- `get-public-global-timeline`: the anonymous global timeline lists the
-- public posts of the stored timeline.
t-timelines-global-anon :
  ∀ S n →
  t-step S (tc-global nothing n) ≡
  (S , tr-returned-timeline (t-take n (t-filter? (t-is-public? S) (ts-tls S))))
t-timelines-global-anon S n = refl

-- `get-private-global-timeline`: the logged-in global timeline — the session
-- must be valid; the list is the stored timeline filtered by readability.
t-timelines-global-in :
  ∀ S sid n u vis →
  t-valid? S sid ≡ just (u , vis) →
  t-step S (tc-global (just sid) n) ≡
  (S , tr-returned-timeline (t-take n (t-filter? (t-can-read? S u) (ts-tls S))))
t-timelines-global-in S sid n u vis h
  with t-valid? S sid | h
... | just (u' , vis') | refl = refl

--------------------------------------------------------------------------------
-- timeline read invariants
--
-- Derived invariants of the three timeline expressions above, checked by
-- `run_timeline_scenario` and `prop_timeline_invariants` in `tests/step.rs`
-- (the restart variant `prop_timeline_invariants_restarts`, the take/filter
-- composition identity `prop_timeline_composition`) and by the unit tests
-- `timeline_reads_preserve_newest_first_order`,
-- `timeline_take_length_and_monotone`,
-- `timeline_personal_is_sublist_of_global` and `timeline_reads_are_inert`
-- in `src/step.rs`.  The invariants, in the
-- shape the checks verify them:
--
-- * subsequence of the stored newest-first list (`t-take-sublist`,
--   `t-filter?-sublist`, `t-take-filter-sublist`, `t-take-filter²-sub`),
-- * length at most `n` (`t-take-length`),
-- * no duplicate ids (`t-take-uniq`, `t-filter?-uniq`, `uniq-sublist`),
-- * monotone in `n`: a smaller read is a prefix of a larger one
--   (`t-take-mono`),
-- * membership: a returned id is in the stored list and passes the filters
--   (`t-filter?-∈⁺`, `t-filter?-∈⁻`, `t-personal-timeline-∈⇒`),
-- * the anonymous and personal global reads are subsets of the logged-in one
--   at full `n` (`t-filter?-is-pub⊑can-read`, `t-take-all`,
--   `t-take-filter⊑`),
-- * `take` and `filter` compose: truncating before or after the filter
--   agrees whenever the truncated filter is long enough
--   (`t-filter?-take-prefix`, `t-take-append`, `t-filter?-compose-take`),
-- * a read never changes the store — anonymous, logged-in and personal,
--   valid or expired (`wf-global-anon-inert`, `wf-global-in-inert`,
--   `wf-global-expired-inert`, `wf-personal-inert`,
--   `wf-personal-expired-inert`, §15.2 and §16.2).
--------------------------------------------------------------------------------

-- `true` and `false` are distinct constructors (the mirror of
-- `false≢true` in §8.3, for the impossible branches below).
true≢false : true ≡ false → ⊥
true≢false ()

-- Decidable equality on `Bool`, giving `f x ≡ true` as an unpinned
-- hypothesis: deciding it keeps `f x` neutral, which the membership lemmas
-- need (a plain `with f x` pins it and `refl` then fails).
_≟ᵇ_ : (x y : Bool) → Dec (x ≡ y)
true  ≟ᵇ true  = yes refl
true  ≟ᵇ false = no true≢false
false ≟ᵇ true  = no false≢true
false ≟ᵇ false = yes refl

-- Head-reduction of the filter, driven by the decision so `f x` stays
-- neutral: an element the test keeps heads the filtered list, one it drops
-- does not.
filter-true : ∀ f x xs → f x ≡ true → t-filter? f (x ∷ xs) ≡ x ∷ t-filter? f xs
filter-true f x xs eq
  with f x
... | true  = refl
... | false = ⊥-elim (false≢true eq)

filter-false : ∀ f x xs → f x ≢ true → t-filter? f (x ∷ xs) ≡ t-filter? f xs
filter-false f x xs neq
  with f x
... | true  = ⊥-elim (neq refl)
... | false = refl

-- `Sublist`: `xs` is a subsequence of `ys` — the order-preserving
-- "reads as a sublist of" relation the timeline checks verify (a returned
-- list is a sublist of the stored newest-first list).
data Sublist : List Nat → List Nat → Set where
  sub-nil   : ∀ {xs} → Sublist [] xs
  sub-here  : ∀ {x xs ys} → Sublist xs ys → Sublist (x ∷ xs) (x ∷ ys)
  sub-there : ∀ {x xs ys} → Sublist xs ys → Sublist xs (x ∷ ys)

-- `Prefix`: `xs` is a prefix of `ys` — the shape the monotone-in-`n` check
-- verifies between two reads of the same world.
data Prefix : List Nat → List Nat → Set where
  pre-nil  : ∀ {ys} → Prefix [] ys
  pre-cons : ∀ {x xs ys} → Prefix xs ys → Prefix (x ∷ xs) (x ∷ ys)

-- Membership survives a sublist: an id in the shorter list is in the longer.
∈-sublist : ∀ {xs ys} → Sublist xs ys → ∀ {x} → x ∈ xs → x ∈ ys
∈-sublist (sub-nil)      ()
∈-sublist (sub-here p)   here       = here
∈-sublist (sub-here p)   (there m) = there (∈-sublist p m)
∈-sublist (sub-there p)  m         = there (∈-sublist p m)

-- Uniqueness survives a sublist: the spec's `uniq newest-first` hypothesis
-- on the stored list gives every returned list its uniqueness.
uniq-sublist : ∀ {xs ys} → Sublist xs ys → uniq ys → uniq xs
uniq-sublist (sub-nil)    _           = tt
uniq-sublist (sub-here {x = x} {xs = xs} {ys = ys} p) (x∉ys , uq-ys) =
  (λ x∈xs → x∉ys (∈-sublist p x∈xs)) , uniq-sublist p uq-ys
uniq-sublist (sub-there p) uq = uniq-sublist p (proj₂ uq)

-- Transitivity of `≤` on the guard sizes (the standard library's is not
-- imported here).
≤-trans : ∀ {m n o} → m ≤ n → n ≤ o → m ≤ o
≤-trans z≤n      _        = z≤n
≤-trans (s≤s h)  (s≤s h₂) = s≤s (≤-trans h h₂)

-- Each natural is at most its successor.
n≤sn : ∀ n → n ≤ suc n
n≤sn zero    = z≤n
n≤sn (suc n) = s≤s (n≤sn n)

-- Length is monotone in a sublist — the guard plumbing for the subset
-- relation below.
sub-length : ∀ {xs ys} → Sublist xs ys → length xs ≤ length ys
sub-length {[]}       _             = z≤n
sub-length {x₀ ∷ xs′} (sub-here  q) = s≤s (sub-length q)
sub-length {x₀ ∷ xs′} (sub-there q) = ≤-trans (sub-length q) (n≤sn _)

-- TAKE
--
-- The truncation the three expressions apply on top of the filters: the
-- length bound, the sublist shape, monotonicity in `n` and uniqueness.

t-take-length : ∀ n xs → length (t-take n xs) ≤ n
t-take-length zero    xs       = z≤n
t-take-length (suc k) []       = z≤n
t-take-length (suc k) (x ∷ xs) = s≤s (t-take-length k xs)

t-take-sublist : ∀ n xs → Sublist (t-take n xs) xs
t-take-sublist zero    xs       = sub-nil
t-take-sublist (suc k) []       = sub-nil
t-take-sublist (suc k) (x ∷ xs) = sub-here (t-take-sublist k xs)

-- The first `n` entries of a sublist stay a sublist of the same target.
t-take-sub-of-sub : ∀ {A B} → Sublist A B → ∀ n → Sublist (t-take n A) B
t-take-sub-of-sub (sub-nil)        zero    = sub-nil
t-take-sub-of-sub (sub-nil)        (suc k) = sub-nil
t-take-sub-of-sub (sub-here s)     zero    = sub-nil
t-take-sub-of-sub (sub-here s)     (suc k) = sub-here (t-take-sub-of-sub s k)
t-take-sub-of-sub (sub-there s)    zero    = sub-nil
t-take-sub-of-sub (sub-there s)    (suc k) = sub-there (t-take-sub-of-sub s (suc k))

-- Monotone in `n`: a smaller read is a prefix of a larger one — the
-- monotone-in-`n` check between consecutive reads.
t-take-mono : ∀ m n xs → m ≤ n → Prefix (t-take m xs) (t-take n xs)
t-take-mono zero    n       xs       h       = pre-nil
t-take-mono (suc k) zero    xs       ()
t-take-mono (suc k) (suc j) []       (s≤s h) = pre-nil
t-take-mono (suc k) (suc j) (x ∷ xs) (s≤s h) =
  pre-cons (t-take-mono k j xs h)

-- `take` past the end of a list is the identity — the full-read shape the
-- subset checks use (`n` larger than the stored list).
t-take-all : ∀ n xs → length xs ≤ n → t-take n xs ≡ xs
t-take-all zero    []       h       = refl
t-take-all zero    (x ∷ xs) ()
t-take-all (suc k) []       h       = refl
t-take-all (suc k) (x ∷ xs) (s≤s h) =
  cong (x ∷_) (t-take-all k xs h)

-- Uniqueness of a read: the stored list has no duplicate id (the spec's
-- `uniq newest-first`), so neither does any truncation of it.
t-take-uniq : ∀ n xs → uniq xs → uniq (t-take n xs)
t-take-uniq n xs uq = uniq-sublist (t-take-sublist n xs) uq

-- FILTER

t-filter?-sublist : ∀ f xs → Sublist (t-filter? f xs) xs
t-filter?-sublist f []       = sub-nil
t-filter?-sublist f (x ∷ xs)
  with f x
... | true  = sub-here (t-filter?-sublist f xs)
... | false = sub-there (t-filter?-sublist f xs)

-- The take of a filter is a sublist of the source: the subsequence check
-- for the anonymous and logged-in global reads.
t-take-filter-sublist : ∀ n f xs → Sublist (t-take n (t-filter? f xs)) xs
t-take-filter-sublist n f xs = t-take-sub-of-sub (t-filter?-sublist f xs) n

-- A take of a *double* filter is a sublist of the source: the subsequence
-- check for the personal read.  Direct induction — the two filters peel
-- together, so no transitivity of `Sublist` is needed anywhere.
t-take-filter²-sub : ∀ f g n xs →
  Sublist (t-take n (t-filter? f (t-filter? g xs))) xs
t-take-filter²-sub f g zero    xs       = sub-nil
t-take-filter²-sub f g (suc k) []       = sub-nil
t-take-filter²-sub f g (suc k) (x ∷ xs)
  with g x
... | false = sub-there (t-take-filter²-sub f g (suc k) xs)
... | true
  with f x
... | true  = sub-here (t-take-filter²-sub f g k xs)
... | false = sub-there (t-take-filter²-sub f g (suc k) xs)

-- Membership in a filter: the element is in the source and passes the test
-- (the membership check for the anonymous and logged-in reads).  Deciding
-- `f x ≟ᵇ true` keeps `f x` neutral, so the equation survives the `here`
-- unification.  Layout: a nested `with` block runs to the end of the
-- definition, so the clause carrying it comes last.
t-filter?-∈⁺ : ∀ f y xs → y ∈ t-filter? f xs → y ∈ xs × f y ≡ true
t-filter?-∈⁺ f y []       ()
t-filter?-∈⁺ f y (x ∷ xs) m∈
  with f x ≟ᵇ true
... | no neq = let rec = t-filter?-∈⁺ f y xs (subst (λ ls → y ∈ ls) (filter-false f x xs neq) m∈) in (there (proj₁ rec) , proj₂ rec)
... | yes eq with subst (λ ls → y ∈ ls) (filter-true f x xs eq) m∈
...   | here    = here , eq
...   | there m = there (proj₁ (t-filter?-∈⁺ f y xs m)) , proj₂ (t-filter?-∈⁺ f y xs m)

-- Membership preservation, tail step: an element kept in the tail filter
-- survives the filtered cons whatever the head's test says (single `with`,
-- so no nesting is needed here).
∈-filter-cons : ∀ f y x xs → y ∈ t-filter? f xs → y ∈ t-filter? f (x ∷ xs)
∈-filter-cons f y x xs m∈
  with f x
... | true  = there m∈
... | false = m∈

-- Membership in a filter: an element of the source that passes the test is
-- in the filtered list (the other direction of the membership check).  The
-- only nested `with f x` sits in the final `here` clause — Agda cannot
-- resume `with m∈` once a nested block starts.
t-filter?-∈⁻ : ∀ f y xs → y ∈ xs → f y ≡ true → y ∈ t-filter? f xs
t-filter?-∈⁻ f y []       ()       hfy
t-filter?-∈⁻ f y (x ∷ xs) m∈ hfy
  with m∈
... | there m = ∈-filter-cons f y x xs (t-filter?-∈⁻ f y xs m hfy)
... | here
  with f x
... | true  = here
... | false = ⊥-elim (false≢true hfy)

-- Cons step, head kept by both filters: the multi-with pins both tests at
-- once, so both filter heads reduce and `sub-here` applies directly.
mono-cons-keep : ∀ f g x xs → f x ≡ true → g x ≡ true →
  Sublist (t-filter? f xs) (t-filter? g xs) →
  Sublist (t-filter? f (x ∷ xs)) (t-filter? g (x ∷ xs))
mono-cons-keep f g x xs hfx hgx sub
  with f x | g x
... | true  | true  = sub-here sub
... | true  | false = ⊥-elim (false≢true hgx)
... | false | _     = ⊥-elim (false≢true hfx)

-- Cons step, head dropped by the left filter (kept neutral via `≟ᵇ`, so the
-- left reduction is transported with `filter-false`).  The tail case split
-- lives in its own lemma: branch terms there are bare constructors, avoiding
-- fresh `t-filter?` occurrences that would stay stuck under the abstraction.
mono-cons-drop-tail : ∀ f g x xs →
  Sublist (t-filter? f xs) (t-filter? g xs) →
  Sublist (t-filter? f xs) (t-filter? g (x ∷ xs))
mono-cons-drop-tail f g x xs sub
  with g x
... | true  = sub-there sub
... | false = sub

mono-cons-drop : ∀ f g x xs → f x ≢ true →
  Sublist (t-filter? f xs) (t-filter? g xs) →
  Sublist (t-filter? f (x ∷ xs)) (t-filter? g (x ∷ xs))
mono-cons-drop f g x xs neq sub =
  subst (λ a → Sublist a (t-filter? g (x ∷ xs)))
        (sym (filter-false f x xs neq))
        (mono-cons-drop-tail f g x xs sub)

-- Pointwise test implication gives a sublist: the anonymous global read
-- only keeps what the logged-in one keeps, and the personal read's inner
-- filter only keeps what the outer one keeps.
t-filter?-monotone : ∀ (f g : Nat → Bool) xs →
  (∀ x → f x ≡ true → g x ≡ true) →
  Sublist (t-filter? f xs) (t-filter? g xs)
t-filter?-monotone f g []       h = sub-nil
t-filter?-monotone f g (x ∷ xs) h
  with f x ≟ᵇ true
... | yes eq = mono-cons-keep f g x xs eq (h x eq) (t-filter?-monotone f g xs h)
... | no neq = mono-cons-drop f g x xs neq (t-filter?-monotone f g xs h)

-- The subset relation between two filtered reads, at a full `n`: the point
-- is that a full read is the filter itself (`t-take-all`), so the relation
-- reduces to `t-filter?-monotone` — no induction over the list, and the
-- guard on the larger read's length also guards the smaller one's (a
-- sublist's length is monotone, `sub-length`).  This is the Agda shape of
-- the full-read subset checks.
t-take-filter⊑ : ∀ f g n xs →
  (∀ x → f x ≡ true → g x ≡ true) →
  length (t-filter? g xs) ≤ n →
  Sublist (t-take n (t-filter? f xs)) (t-take n (t-filter? g xs))
t-take-filter⊑ f g n xs hyp hlen =
  subst (λ ls → Sublist (t-take n (t-filter? f xs)) ls)
        (sym (t-take-all n (t-filter? g xs) hlen))
        (subst (λ ls → Sublist ls (t-filter? g xs))
               (sym (t-take-all n (t-filter? f xs)
                 (≤-trans (sub-length (t-filter?-monotone f g xs hyp)) hlen)))
               (t-filter?-monotone f g xs hyp))

-- Uniqueness of a filtered read.
t-filter?-uniq : ∀ f xs → uniq xs → uniq (t-filter? f xs)
t-filter?-uniq f xs uq = uniq-sublist (t-filter?-sublist f xs) uq

-- The `is-post-public` posts are exactly the readable ones the anonymous
-- global read keeps a subset of: the public predicate implies the readable
-- one, post by post.
t-is-public?-some-post : ∀ S x →
  t-is-public? S x ≡ true → ∃[ p ] posts-lookup (ts-posts S) x ≡ just p
t-is-public?-some-post S x h
  with posts-lookup (ts-posts S) x
... | nothing = ⊥-elim (false≢true h)
... | just p = p , refl

t-is-public?-status : ∀ S x p →
  t-is-public? S x ≡ true →
  posts-lookup (ts-posts S) x ≡ just p →
  tp-status p ≡ live
t-is-public?-status S x p h eq
  with posts-lookup (ts-posts S) x | eq
... | nothing | ()
... | just p' | refl
  with tp-status p' | tp-vis p'
... | deleted | everyone       = ⊥-elim (false≢true h)
... | deleted | followers-only = ⊥-elim (false≢true h)
... | live | _                = refl

t-is-public?-vis : ∀ S x p →
  t-is-public? S x ≡ true →
  posts-lookup (ts-posts S) x ≡ just p →
  tp-vis p ≡ everyone
t-is-public?-vis S x p h eq
  with posts-lookup (ts-posts S) x | eq
... | nothing | ()
... | just p' | refl
  with tp-status p' | tp-vis p'
... | deleted | everyone       = ⊥-elim (false≢true h)
... | deleted | followers-only = ⊥-elim (false≢true h)
... | live | followers-only    = ⊥-elim (false≢true h)
... | live | everyone          = refl

-- A public live post is readable by everyone: the post-based form of
-- `can-read-post` decides on the post `t-post-at` has produced.
t-can-read?-everyone-live : ∀ S u x p →
  posts-lookup (ts-posts S) x ≡ just p →
  tp-vis p ≡ everyone →
  tp-status p ≡ live →
  t-can-read? S u x ≡ true
t-can-read?-everyone-live S u x p eq hv hs
  with posts-lookup (ts-posts S) x | eq
... | nothing | ()
... | just p' | refl
  with tp-status p | hs
... | live | refl
  with tp-vis p | hv
... | everyone | refl = refl

t-is-public?-⇒-can-read? : ∀ S u x →
  t-is-public? S x ≡ true → t-can-read? S u x ≡ true
t-is-public?-⇒-can-read? S u x h
  with t-is-public?-some-post S x h
... | p , eq =
  t-can-read?-everyone-live S u x p eq
    (t-is-public?-vis S x p h eq) (t-is-public?-status S x p h eq)

t-filter?-is-pub⊑can-read : ∀ S u xs →
  Sublist (t-filter? (t-is-public? S) xs) (t-filter? (t-can-read? S u) xs)
t-filter?-is-pub⊑can-read S u xs =
  t-filter?-monotone (t-is-public? S) (t-can-read? S u) xs
                    (t-is-public?-⇒-can-read? S u)

-- COMPOSITION
--
-- `take` and `filter` compose: truncating before or after the filter agrees
-- whenever the truncated filter is long enough (`prop_timeline_composition`
-- in `tests/step.rs` checks the same identity on a generated world's stored
-- timeline).

t-filter?-take-prefix : ∀ f m xs →
  Prefix (t-filter? f (t-take m xs)) (t-filter? f xs)
t-filter?-take-prefix f zero    xs       = pre-nil
t-filter?-take-prefix f (suc k) []       = pre-nil
t-filter?-take-prefix f (suc k) (x ∷ xs)
  with f x
... | true  = pre-cons (t-filter?-take-prefix f k xs)
... | false = t-filter?-take-prefix f k xs

prefix-append : ∀ {xs ys} → Prefix xs ys → ∃[ zs ] ys ≡ xs ++ zs
prefix-append {ys = ys} pre-nil      = ys , refl
prefix-append (pre-cons p)
  with prefix-append p
... | (zs , eq) = zs , cong (_∷_ _) eq

t-take-append : ∀ n xs ys → n ≤ length xs → t-take n (xs ++ ys) ≡ t-take n xs
t-take-append zero    xs       ys       h       = refl
t-take-append (suc k) []       ys       ()
t-take-append (suc k) (x ∷ xs) []       (s≤s h) =
  cong (x ∷_) (t-take-append k xs [] h)
t-take-append (suc k) (x ∷ xs) (y ∷ ys) (s≤s h) =
  cong (x ∷_) (t-take-append k xs (y ∷ ys) h)

t-filter?-compose-take : ∀ f m xs n →
  n ≤ length (t-filter? f (t-take m xs)) →
  t-take n (t-filter? f (t-take m xs)) ≡ t-take n (t-filter? f xs)
t-filter?-compose-take f m xs n h
  with prefix-append (t-filter?-take-prefix f m xs)
... | (ys , eq) =
  sym (trans (cong (t-take n) eq)
             (t-take-append n (t-filter? f (t-take m xs)) ys h))

-- COROLLARIES FOR THE THREE TIMELINE EXPRESSIONS

-- The personal read is a sublist of the stored newest-first list.
t-timeline-personal-sub-tls : ∀ S u n →
  Sublist (t-take n (t-filter? (t-follows-author? S u)
                                (t-filter? (t-can-read? S u) (ts-tls S))))
          (ts-tls S)
t-timeline-personal-sub-tls S u n =
  t-take-filter²-sub (t-follows-author? S u) (t-can-read? S u) n (ts-tls S)

-- Membership in the personal read: a returned id is in the stored list,
-- readable and by a followed author — the membership check for personal
-- reads.
t-personal-timeline-∈⇒ : ∀ S u n y →
  y ∈ t-take n (t-filter? (t-follows-author? S u)
                          (t-filter? (t-can-read? S u) (ts-tls S))) →
  y ∈ ts-tls S × t-can-read? S u y ≡ true × t-follows-author? S u y ≡ true
t-personal-timeline-∈⇒ S u n y m∈
  with t-filter?-∈⁺ (t-follows-author? S u) y
       (t-filter? (t-can-read? S u) (ts-tls S))
       (∈-sublist (t-take-sublist n _) m∈)
... | (m1 , hfol)
  with t-filter?-∈⁺ (t-can-read? S u) y (ts-tls S) m1
... | (mTLS , hcan) = mTLS , hcan , hfol

-- The subset relation between the returned lists at full `n`: the anonymous
-- global read is a sublist of the logged-in one (public posts are readable),
-- and the personal one is too (its inner filter is the logged-in one's).
t-timelines-anon⊑global-in : ∀ S u n →
  length (t-filter? (t-can-read? S u) (ts-tls S)) ≤ n →
  Sublist (t-take n (t-filter? (t-is-public? S) (ts-tls S)))
          (t-take n (t-filter? (t-can-read? S u) (ts-tls S)))
t-timelines-anon⊑global-in S u n hlen =
  t-take-filter⊑ (t-is-public? S) (t-can-read? S u) n (ts-tls S)
    (λ x → t-is-public?-⇒-can-read? S u x) hlen

t-timelines-personal⊑global-in : ∀ S u n →
  length (t-filter? (t-can-read? S u) (ts-tls S)) ≤ n →
  Sublist (t-take n (t-filter? (t-follows-author? S u)
                                (t-filter? (t-can-read? S u) (ts-tls S))))
          (t-take n (t-filter? (t-can-read? S u) (ts-tls S)))
t-timelines-personal⊑global-in S u n hlen =
  subst (λ ls → Sublist (t-take n (t-filter? (t-follows-author? S u)
                                            (t-filter? (t-can-read? S u) (ts-tls S)))) ls)
        (sym (t-take-all n (t-filter? (t-can-read? S u) (ts-tls S)) hlen))
        (subst (λ ls → Sublist ls (t-filter? (t-can-read? S u) (ts-tls S)))
               (sym (t-take-all n (t-filter? (t-follows-author? S u)
                                             (t-filter? (t-can-read? S u) (ts-tls S)))
                     (≤-trans (sub-length (t-filter?-sublist
                                             (t-follows-author? S u)
                                             (t-filter? (t-can-read? S u) (ts-tls S))))
                              hlen)))
               (t-filter?-sublist (t-follows-author? S u)
                                   (t-filter? (t-can-read? S u) (ts-tls S))))

--------------------------------------------------------------------------------
-- read-post

-- `read-post-logged-in`: a valid session reads a post it can read; the result
-- carries the post's author, text, like count and replies.
t-read-post :
  ∀ S sid pid u vis p →
  t-valid? S sid ≡ just (u , vis) →
  t-post-at S pid ≡ just p →
  t-can-read-post? S u p ≡ true →
  t-step S (tc-read-post (just sid) pid) ≡ (S , t-return p)
t-read-post S sid pid u vis p h hpa hcr
  with t-valid? S sid | h
... | just (u' , vis') | refl
  with t-post-at S pid | hpa
... | just p' | refl
  with t-can-read-post? S u p | hcr
... | true | refl = refl

-- `cant-read-post-private` (and the deleted variant): a post the session
-- cannot read is denied.
t-read-post-failed :
  ∀ S sid pid u vis p →
  t-valid? S sid ≡ just (u , vis) →
  t-post-at S pid ≡ just p →
  t-can-read-post? S u p ≡ false →
  t-step S (tc-read-post (just sid) pid) ≡ (S , tr-denied)
t-read-post-failed S sid pid u vis p h hpa hcr
  with t-valid? S sid | h
... | just (u' , vis') | refl
  with t-post-at S pid | hpa
... | just p' | refl
  with t-can-read-post? S u p | hcr
... | false | refl = refl

-- `cant-read-post-public`: a missing post is denied.
t-read-post-failed-missing :
  ∀ S sid pid u vis →
  t-valid? S sid ≡ just (u , vis) →
  t-post-at S pid ≡ nothing →
  t-step S (tc-read-post (just sid) pid) ≡ (S , tr-denied)
t-read-post-failed-missing S sid pid u vis h hpa
  with t-valid? S sid | h
... | just (u' , vis') | refl
  with t-post-at S pid | hpa
... | nothing | refl = refl

-- `read-post-anonymously`: a public, live post is returned; the check lives
-- in `t-read-anon`, which the `with` abstraction reaches through.
t-read-post-anonymous :
  ∀ S pid p →
  t-post-at S pid ≡ just p →
  t-is-public-post? p ≡ true →
  t-step S (tc-read-post nothing pid) ≡ (S , t-return p)
t-read-post-anonymous S pid p hpa hip
  with t-post-at S pid | hpa
... | just p' | refl
  with t-is-public-post? p | hip
... | true | refl = refl

-- the anonymous read of a post that is not public: denied (the spec defines
-- no `Step` constructor for it — a documented deviation, mirroring
-- `src/step.rs`).
t-read-post-anonymous-denied :
  ∀ S pid p →
  t-post-at S pid ≡ just p →
  t-is-public-post? p ≡ false →
  t-step S (tc-read-post nothing pid) ≡ (S , tr-denied)
t-read-post-anonymous-denied S pid p hpa hip
  with t-post-at S pid | hpa
... | just p' | refl
  with t-is-public-post? p | hip
... | false | refl = refl

-- the anonymous read of a missing post: denied — the premise is
-- `cant-read-post-public`'s (`post-at ≡ nothing`), and as for the
-- not-public post the spec defines no `Step` constructor for it (a
-- documented deviation, mirroring `src/step.rs`).  `wf-post-at-no-post`
-- supplies the premise for every id of a store with no post row.
t-read-post-anonymous-missing :
  ∀ S pid →
  t-post-at S pid ≡ nothing →
  t-step S (tc-read-post nothing pid) ≡ (S , tr-denied)
t-read-post-anonymous-missing S pid h
  with t-post-at S pid | h
... | nothing | refl = refl

-- The trichotomy of the anonymous read: every store and id falls in exactly
-- one of the three cases the equations above decide — the post is missing
-- (`t-read-post-anonymous-missing`), or it exists and `t-is-public-post?`
-- decides `true` on it (`t-read-post-anonymous`) or `false` (`t-read-post-
-- anonymous-denied`).  One theorem per branch: the anonymous-shape property
-- `prop_read_post_anonymous_shapes` in `tests/step.rs` drives one id per
-- branch and checks the equation it lands in, and the decision table is
-- `t-is-public-post?-iff` (§8.3).
t-read-anon-cases :
  ∀ S pid →
    (t-post-at S pid ≡ nothing)
      ⊎ (∃[ p ] t-post-at S pid ≡ just p
                × (t-is-public-post? p ≡ true ⊎ t-is-public-post? p ≡ false))
t-read-anon-cases S pid
  with t-post-at S pid
... | nothing = inj₁ refl
... | just p  = inj₂ (p , refl , t-is-public-post?-dec p)

-- The trichotomy of the logged-in read: every store, session id and post id
-- falls in exactly one of the cases the equations above decide — the session
-- is invalid (`failed-access`, via `t-access-inert`), or it is valid and the
-- post is missing (`cant-read-post-public`, via
-- `t-read-post-failed-missing`), or it is valid, the post exists and
-- `t-can-read-post?` decides `true` (`read-post-logged-in`, via
-- `t-read-post`) or `false` (`cant-read-post-private` /
-- `cant-read-post-private-deleted`, via `t-read-post-failed`).  One theorem
-- per branch: the logged-in-shape property
-- `prop_read_post_logged_in_shapes` in `tests/step.rs` drives one id per
-- branch and checks the equation it lands in, and the decision table is
-- `t-can-read-post?-iff` (§8.3).
t-read-post-cases :
  ∀ S sid pid →
    (t-valid? S sid ≡ nothing)
      ⊎ (∃[ u ] ∃[ vis ]
          t-valid? S sid ≡ just (u , vis)
          × (t-post-at S pid ≡ nothing
             ⊎ (∃[ p ] t-post-at S pid ≡ just p
                     × (t-can-read-post? S u p ≡ true
                        ⊎ t-can-read-post? S u p ≡ false))))
t-read-post-cases S sid pid
  with t-valid? S sid
... | nothing = inj₁ refl
... | just (u , vis)
  with t-post-at S pid
... | nothing = inj₂ (u , vis , refl , inj₁ refl)
... | just p  = inj₂ (u , vis , refl , inj₂ (p , refl , t-can-read-post?-dec S u p))
--------------------------------------------------------------------------------
-- 9. Request parsing: decoding the body of `to-request`
--
-- The spec fixes the wire format (`Interface.agda`: the body lines joined by
-- `unlines-crlf`, a CRLF after every line, numeric fields in canonical
-- decimal).  This section models the backend's body parser: split the body
-- on CRLF pairs, drop the trailing empty line the format's final CRLF
-- produces, and decode the per-endpoint fields.  The property tests in
-- `tests/request_parsing.rs` check the same equations over generated data;
-- every lemma here is postulate-free.
--
-- The wire model is a list of characters: decimal digits (`dig`), CR, LF and
-- any other character (`ax`).  `parse_nat` is modelled by the bounded decode
-- `decode≤ BOUND` (the backend's `i32` narrowing); the endpoint parsers
-- mirror the per-route field extraction of the reference parser.
--
-- 9.1 and 9.2 are the character model and the CRLF splitting, 9.3 the endpoint
-- parsers and their round trips, 9.4 the command table, and 9.5 the
-- transport-level contracts of the header layer (`parse_route`, the
-- `Content-Length` walk, the body-length check) that the field parsers do not
-- see.
--------------------------------------------------------------------------------

-- 9.1 Character model and numeric decoding

data Ch : Set where
  dig : Fin 10 → Ch
  cr  : Ch
  lf  : Ch
  ax  : Ch

-- CR/LF-freeness: a line the splitter never breaks
pure : List Ch → Set
pure []       = ⊤
pure (cr ∷ _) = ⊥
pure (lf ∷ _) = ⊥
pure (_ ∷ xs) = pure xs

-- every line of a line list is CR/LF-free
data AllPure : List (List Ch) → Set where
  ap-nil  : AllPure []
  ap-cons : ∀ {x xs} → pure x → AllPure xs → AllPure (x ∷ xs)

-- `parse_nat`'s bound: the backend narrows the spec's `Nat` to `i32`, so
-- every value at or above 2^31 is rejected as `BadNumber`
BOUND : Nat
BOUND = 2147483648

-- the canonical decimal digits of a nat (the spec's postulated `show`)
td : Nat → List (Digit 10)
td n = proj₁ (toDigits 10 {base≥2 = tt} n)

-- `toDigits` never produces the empty digit list (its second witness)
td-ne : ∀ n → td n ≢ []
td-ne zero    ()
td-ne (suc m) eq =
  1+n≢0 (sym (trans (sym (cong fromDigits eq))
                     (proj₂ (toDigits 10 {base≥2 = tt} (suc m)))))

-- all-digit test and the value of a digit string
all-dig? : List Ch → Bool
all-dig? []           = true
all-dig? (dig _ ∷ xs) = all-dig? xs
all-dig? (_ ∷ _)      = false

val : List Ch → Nat
val []           = zero
val (dig d ∷ ds) = toℕ d + val ds * 10
val (_ ∷ _)      = zero

-- the canonical rendering: `render n` is the digit string of `n`
render : Nat → List Ch
render n = map dig (td n)

-- `val` inverts `render` on digit lists
val-map-dig : ∀ ds → val (map dig ds) ≡ fromDigits ds
val-map-dig []       = refl
val-map-dig (d ∷ ds)
  rewrite val-map-dig ds = refl

val-render : ∀ n → val (render n) ≡ n
val-render n = trans (val-map-dig (td n)) (proj₂ (toDigits 10 {base≥2 = tt} n))

-- `decode` is the unbounded core of `parse_nat`: reject the empty and the
-- non-digit strings, otherwise take the value
decode : List Ch → Maybe Nat
decode []       = nothing
decode (x ∷ xs)
  with all-dig? (x ∷ xs)
... | true  = just (val (x ∷ xs))
... | false = nothing

all-dig?-map : ∀ ds → all-dig? (map dig ds) ≡ true
all-dig?-map []       = refl
all-dig?-map (d ∷ ds) = all-dig?-map ds

-- on an all-digit cons, `decode` returns the value
decode-cons-all-dig : ∀ {x xs} → all-dig? (x ∷ xs) ≡ true →
                      decode (x ∷ xs) ≡ just (val (x ∷ xs))
decode-cons-all-dig {x} {xs} h
  with all-dig? (x ∷ xs) | h
... | true | refl = refl

-- on a non-empty digit list, `decode` returns the digits' value
decode-map-dig-cons : ∀ d rest → decode (map dig (d ∷ rest)) ≡ just (fromDigits (d ∷ rest))
decode-map-dig-cons d rest
  rewrite decode-cons-all-dig {dig d} {map dig rest} (all-dig?-map (d ∷ rest))
        | val-map-dig rest
  = refl

decode-map-dig-ne : ∀ {ds} → ds ≢ [] → decode (map dig ds) ≡ just (fromDigits ds)
decode-map-dig-ne {[]}       neq = ⊥-elim (neq refl)
decode-map-dig-ne {d ∷ rest} neq = decode-map-dig-cons d rest

-- the round trip: decoding the rendering recovers the nat
-- (`prop_parse_nat_roundtrip`)
decode-render : ∀ n → decode (render n) ≡ just n
decode-render n =
  trans (decode-map-dig-ne (td-ne n))
        (cong just (proj₂ (toDigits 10 {base≥2 = tt} n)))

-- the rendering is injective (`prop_render_injective`)
render-injective : ∀ n m → render n ≡ render m → n ≡ m
render-injective n m eq =
  trans (sym (val-render n)) (trans (cong val eq) (val-render m))

-- the empty string is rejected (`decode-empty-nothing`)
decode-empty-nothing : decode [] ≡ nothing
decode-empty-nothing = refl

-- every non-digit string is rejected (`decode-rejects-non-digit`,
-- `prop_parse_nat_rejects_noncanonical`)
decode-rejects-non-digit : ∀ {ds} → all-dig? ds ≡ false → decode ds ≡ nothing
decode-rejects-non-digit {[]} ()
decode-rejects-non-digit {x ∷ xs} h
  with all-dig? (x ∷ xs) | h
... | false | refl = refl

-- the bounded decode: the `i32` narrowing of `parse_nat`
b≤n∧n<b : ∀ {b n} → b ≤ n → n < b → ⊥
b≤n∧n<b {b} {n} h n<b with m≤n⇒m<n∨m≡n h
... | inj₁ b<n = <-irrefl refl (<-trans n<b b<n)
... | inj₂ b≡n = <-irrefl refl (subst (n <_) b≡n n<b)

decode≤just : Nat → Nat → Maybe Nat
decode≤just b v with v <? b
... | yes _ = just v
... | no  _ = nothing

decode≤ : Nat → List Ch → Maybe Nat
decode≤ b ds
  with decode ds
... | nothing = nothing
... | just v  = decode≤just b v

-- an in-range value decodes to itself under the bound
decode≤just-< : ∀ {b v} → v < b → decode≤just b v ≡ just v
decode≤just-< {b} {v} h
  with v <? b
... | yes _ = refl
... | no  f = ⊥-elim (f h)

decode≤-render : ∀ b n → decode≤ b (render n) ≡ decode≤just b n
decode≤-render b n
  with decode (render n) | decode-render n
... | just v | refl = refl

-- overflow is rejected (`decode≤-overflow`,
-- `prop_parse_nat_rejects_overflow`)
decode≤-overflow : ∀ b n → b ≤ n → decode≤ b (render n) ≡ nothing
decode≤-overflow b n h
  rewrite decode≤-render b n
  with n <? b
... | yes n<b = ⊥-elim (b≤n∧n<b h n<b)
... | no  _   = refl

-- `parse_nat` proper: the bounded decode of one line
parseNat : List Ch → Maybe Nat
parseNat = decode≤ BOUND

-- the bounded round trip for in-range nats
decodeNat-render : ∀ {n} → n < BOUND → parseNat (render n) ≡ just n
decodeNat-render {n} h
  rewrite decode≤-render BOUND n
        | decode≤just-< {BOUND} {n} h
  = refl

-- rendered strings are CR/LF-free (used by the splitting lemmas below)
map-dig-pure : ∀ ds → pure (map dig ds)
map-dig-pure []       = tt
map-dig-pure (d ∷ ds) = map-dig-pure ds

render-pure : ∀ n → pure (render n)
render-pure n = map-dig-pure (td n)

-- `parse_nat`'s own rejections: the bounded decode of 9.1 applied to one field.
-- The decoder is deliberately lenient about non-canonical digit strings — it
-- accepts `"007"` — because canonicity is what the spec's rendering guarantees
-- (`render-injective` states it over the canonical renderings `to-request`
-- emits), not a property the decoder enforces.

-- the bound instances the boundary lemmas below need
lt-0 : 0 < BOUND
lt-0 = s≤s (m≤n⇒m≤n+o 2147483647 ≤-refl)

lt-max : 2147483647 < BOUND
lt-max = n<1+n 2147483647

-- `decode≤-nothing`: the bridge from the unbounded to the bounded decode — a
-- string that does not decode at all is rejected under every bound
decode≤-nothing : ∀ b {ds} → decode ds ≡ nothing → decode≤ b ds ≡ nothing
decode≤-nothing b {ds} h
  rewrite h = refl

-- `parseNat-empty-nothing`: an empty field is rejected — it does not decode at
-- all, so the bridge rejects it under every bound
parseNat-empty-nothing : parseNat [] ≡ nothing
parseNat-empty-nothing = decode≤-nothing BOUND {[]} decode-empty-nothing

-- `parseNat-rejects-non-digit`: `decode-rejects-non-digit` under the bound
parseNat-rejects-non-digit : ∀ {ds} → all-dig? ds ≡ false → parseNat ds ≡ nothing
parseNat-rejects-non-digit {[]}     ()
parseNat-rejects-non-digit {x ∷ xs} h
  rewrite decode-rejects-non-digit {x ∷ xs} h = refl

-- `parseNat-rejects-overflow`: `decode≤-overflow` at `parseNat`'s bound
parseNat-rejects-overflow : ∀ n → BOUND ≤ n → parseNat (render n) ≡ nothing
parseNat-rejects-overflow n h = decode≤-overflow BOUND n h

-- `parseNat-zero`, `parseNat-max`, `parseNat-bound`: the boundary instances
-- (`parse_nat_boundaries` in `tests/request_parsing.rs`)
parseNat-zero : parseNat (render 0) ≡ just 0
parseNat-zero = decodeNat-render {0} lt-0

parseNat-max : parseNat (render 2147483647) ≡ just 2147483647
parseNat-max = decodeNat-render {2147483647} lt-max

parseNat-bound : parseNat (render 2147483648) ≡ nothing
parseNat-bound = parseNat-rejects-overflow 2147483648 ≤-refl

-- a CR/LF-free segment that is not a number: the carrier's non-digit character
-- (the wire's `x`) and a digit followed by one (the wire's `7x`).  These are
-- the segments the field-level rejections of 9.3 instantiate.
parseNat-ax-nothing : parseNat (ax ∷ []) ≡ nothing
parseNat-ax-nothing = parseNat-rejects-non-digit {ax ∷ []} refl

parseNat-dig-ax-nothing : ∀ d → parseNat (dig d ∷ ax ∷ []) ≡ nothing
parseNat-dig-ax-nothing d = parseNat-rejects-non-digit {dig d ∷ ax ∷ []} refl

-- 9.2 CRLF joining and splitting

-- append helpers (local, to keep the section self-contained)
++-identity-r : ∀ {A : Set} {xs : List A} → xs ++ [] ≡ xs
++-identity-r {xs = []}     = refl
++-identity-r {xs = x ∷ xs} = cong (x ∷_) (++-identity-r {xs = xs})

++-assoc : ∀ {A : Set} {xs ys zs : List A} → (xs ++ ys) ++ zs ≡ xs ++ (ys ++ zs)
++-assoc {xs = []}     = refl
++-assoc {xs = x ∷ xs} = cong (x ∷_) (++-assoc {xs = xs})

-- foldl characterisation of reverse, and its laws
rev-foldl : ∀ {A : Set} (acc : List A) (ys : List A) → foldl (flip _∷_) acc ys ≡ reverse ys ++ acc
rev-foldl acc []       = refl
rev-foldl acc (y ∷ ys)
  rewrite rev-foldl (y ∷ acc) ys
        | rev-foldl (y ∷ []) ys
        | ++-assoc {xs = reverse ys} {ys = y ∷ []} {zs = acc}
  = refl

rev-cons : ∀ {A : Set} (x : A) (xs : List A) → reverse (x ∷ xs) ≡ reverse xs ++ x ∷ []
rev-cons x xs = rev-foldl (x ∷ []) xs

rev-app : ∀ {A : Set} (xs ys : List A) → reverse (xs ++ ys) ≡ reverse ys ++ reverse xs
rev-app [] ys       rewrite ++-identity-r {xs = reverse ys} = refl
rev-app (x ∷ xs) ys
  rewrite rev-cons x (xs ++ ys)
        | rev-app xs ys
        | rev-cons x xs
        | ++-assoc {xs = reverse ys} {ys = reverse xs} {zs = x ∷ []}
  = refl

rev-reverse : ∀ {A : Set} (xs : List A) → reverse (reverse xs) ≡ xs
rev-reverse []       = refl
rev-reverse (x ∷ xs)
  rewrite rev-cons x xs
        | rev-app (reverse xs) (x ∷ [])
        | rev-cons x []
        | rev-reverse xs
  = refl

-- the CRLF separator
sep : List Ch
sep = cr ∷ lf ∷ []

-- `unlines-crlf` of a non-empty line list: a CRLF after every line, i.e.
-- `joinCRL xs ++ sep`
joinCRL : List (List Ch) → List Ch
joinCRL []           = []
joinCRL (x ∷ [])     = x
joinCRL (x ∷ y ∷ ys) = x ++ sep ++ joinCRL (y ∷ ys)

-- the accumulator splitter and its forward segment function: `G s acc` are
-- the CRLF-separated segments of `reverse acc ++ s`, trailing partial
-- segment last
go : List Ch → List Ch → List (List Ch) → List (List Ch)
go []       cur done = reverse done ++ (reverse cur ∷ [])
go (cr ∷ lf ∷ rest) cur done = go rest [] ((reverse cur) ∷ done)
go (x ∷ rest) cur done = go rest (x ∷ cur) done

splitCRL : List Ch → List (List Ch)
splitCRL s = go s [] []

G : List Ch → List Ch → List (List Ch)
G []               acc    = reverse acc ∷ []
G (cr ∷ lf ∷ rest) acc    = reverse acc ∷ G rest []
G (x ∷ rest)       acc    = G rest (x ∷ acc)

-- `go` computes `G`, up to the (reversed) accumulated done list.  The
-- clauses are per constructor of the head character: with the CRLF clause
-- overlapping the cons clause, `go (x ∷ rest)` with `x` a variable is
-- stuck, and `rewrite` only matches after literal-head reduction.
go-correct : ∀ s cur done → go s cur done ≡ reverse done ++ G s cur
go-correct []             cur done = refl
go-correct (cr ∷ lf ∷ rest) cur done
  rewrite go-correct rest [] ((reverse cur) ∷ done)
        | rev-cons (reverse cur) done
        | ++-assoc {xs = reverse done} {ys = reverse cur ∷ []} {zs = G rest []}
  = refl
go-correct (cr ∷ [])       cur done
  rewrite go-correct [] (cr ∷ cur) done
  = refl
go-correct (cr ∷ dig d ∷ rest) cur done
  rewrite go-correct rest (dig d ∷ cr ∷ cur) done
  = refl
go-correct (cr ∷ cr ∷ rest) cur done
  rewrite go-correct (cr ∷ rest) (cr ∷ cur) done
  = refl
go-correct (cr ∷ ax ∷ rest) cur done
  rewrite go-correct rest (ax ∷ cr ∷ cur) done
  = refl
go-correct (dig d ∷ rest)  cur done
  rewrite go-correct rest (dig d ∷ cur) done
  = refl
go-correct (lf ∷ rest)     cur done
  rewrite go-correct rest (lf ∷ cur) done
  = refl
go-correct (ax ∷ rest)     cur done
  rewrite go-correct rest (ax ∷ cur) done
  = refl

-- `G` never returns the empty segment list
G-ne : ∀ s acc → G s acc ≢ []
G-ne []               acc    ()
G-ne (cr ∷ lf ∷ rest)   acc  ()
G-ne (cr ∷ [])           acc  ()
G-ne (cr ∷ dig d ∷ rest) acc  x = G-ne rest (dig d ∷ cr ∷ acc) x
G-ne (cr ∷ cr ∷ rest)    acc  x = G-ne (cr ∷ rest) (cr ∷ acc) x
G-ne (cr ∷ ax ∷ rest)   acc  x = G-ne rest (ax ∷ cr ∷ acc) x
G-ne (dig d ∷ rest) acc  x = G-ne rest (dig d ∷ acc) x
G-ne (lf ∷ rest)     acc  x = G-ne rest (lf ∷ acc) x
G-ne (ax ∷ rest)     acc  x = G-ne rest (ax ∷ acc) x

-- `joinCRL` of a non-empty segment list: head, separator, tail
joinCRL-cons-ne : ∀ (x : List Ch) {ys} → ys ≢ [] → joinCRL (x ∷ ys) ≡ x ++ sep ++ joinCRL ys
joinCRL-cons-ne x {[]}       ne = ⊥-elim (ne refl)
joinCRL-cons-ne x {y ∷ ys}   _  = refl

-- `joinCRL` inverts `G`: joining the segments of (reverse acc ++ s)
-- recovers it
JG : ∀ s acc → joinCRL (G s acc) ≡ reverse acc ++ s
JG []             acc
  rewrite ++-identity-r {xs = reverse acc}
  = refl
JG (cr ∷ lf ∷ rest) acc
  rewrite joinCRL-cons-ne (reverse acc) (G-ne rest [])
        | JG rest []
  = refl
JG (cr ∷ [])       acc
  rewrite rev-cons cr acc
  = refl
JG (cr ∷ dig d ∷ rest) acc
  rewrite JG rest (dig d ∷ cr ∷ acc)
        | rev-cons (dig d) (cr ∷ acc)
        | rev-cons cr acc
        | ++-assoc {xs = reverse acc ++ cr ∷ []} {ys = dig d ∷ []} {zs = rest}
        | ++-assoc {xs = reverse acc} {ys = cr ∷ []} {zs = dig d ∷ rest}
  = refl
JG (cr ∷ cr ∷ rest) acc
  rewrite JG (cr ∷ rest) (cr ∷ acc)
        | rev-cons cr acc
        | ++-assoc {xs = reverse acc} {ys = cr ∷ []} {zs = cr ∷ rest}
  = refl
JG (cr ∷ ax ∷ rest) acc
  rewrite JG rest (ax ∷ cr ∷ acc)
        | rev-cons ax (cr ∷ acc)
        | rev-cons cr acc
        | ++-assoc {xs = reverse acc ++ cr ∷ []} {ys = ax ∷ []} {zs = rest}
        | ++-assoc {xs = reverse acc} {ys = cr ∷ []} {zs = ax ∷ rest}
  = refl
JG (dig d ∷ rest)  acc
  rewrite JG rest (dig d ∷ acc)
        | rev-cons (dig d) acc
        | ++-assoc {xs = reverse acc} {ys = dig d ∷ []} {zs = rest}
  = refl
JG (lf ∷ rest)     acc
  rewrite JG rest (lf ∷ acc)
        | rev-cons lf acc
        | ++-assoc {xs = reverse acc} {ys = lf ∷ []} {zs = rest}
  = refl
JG (ax ∷ rest)     acc
  rewrite JG rest (ax ∷ acc)
        | rev-cons ax acc
        | ++-assoc {xs = reverse acc} {ys = ax ∷ []} {zs = rest}
  = refl

-- consuming a CR/LF-free prefix does not split (per head constructor: the
-- CRLF clause of `G` makes a variable head stuck)
G-consume : ∀ {a} → pure a → ∀ acc b → G (a ++ b) acc ≡ G b (reverse a ++ acc)
G-consume {[]}         _  acc b = refl
G-consume {cr ∷ a'}    () acc b
G-consume {lf ∷ a'}    () acc b
G-consume {dig d ∷ a'} px acc b
  rewrite G-consume {a'} px (dig d ∷ acc) b
        | rev-cons (dig d) a'
        | ++-assoc {xs = reverse a'} {ys = dig d ∷ []} {zs = acc}
  = refl
G-consume {ax ∷ a'}    px acc b
  rewrite G-consume {a'} px (ax ∷ acc) b
        | rev-cons ax a'
        | ++-assoc {xs = reverse a'} {ys = ax ∷ []} {zs = acc}
  = refl

-- the CRLF pair straddling a suffix boundary
G-sep-app : ∀ (J : List Ch) acc → G ((sep ++ J) ++ sep) acc ≡ reverse acc ∷ G (J ++ sep) []
G-sep-app J acc = refl

-- `G` on a joined NON-EMPTY list of CR/LF-free lines (a CRLF after every
-- line): the lines plus the trailing empty segment the final CRLF produces.
-- The empty list is a different model case: `unlines-crlf [] = ""`, not
-- `sep`.
G-ucrlf : ∀ {h t} → pure h → AllPure t → G (joinCRL (h ∷ t) ++ sep) [] ≡ (h ∷ t) ++ [] ∷ []
G-ucrlf {h} {[]}    ph ap-nil
  rewrite G-consume {h} ph [] sep
        | ++-identity-r {xs = reverse h}
        | rev-reverse h
  = refl
G-ucrlf {h} {h' ∷ t} ph (ap-cons ph' pt)
  rewrite ++-assoc {xs = h} {ys = sep ++ joinCRL (h' ∷ t)} {zs = sep}
        | G-consume {h} ph [] ((sep ++ joinCRL (h' ∷ t)) ++ sep)
        | ++-identity-r {xs = reverse h}
        | G-sep-app (joinCRL (h' ∷ t)) (reverse h)
        | rev-reverse h
        | G-ucrlf {h'} {t} ph' pt
  = refl

-- `splitCRL` (unlines-crlf of a non-empty line list) recovers the line list
-- plus the trailing empty line (`prop_split_unlines_crlf`)
splitCRL-ucrlf : ∀ {h t} → pure h → AllPure t → splitCRL (joinCRL (h ∷ t) ++ sep) ≡ (h ∷ t) ++ [] ∷ []
splitCRL-ucrlf {h} {t} ph pt
  rewrite go-correct (joinCRL (h ∷ t) ++ sep) [] []
        | G-ucrlf {h} {t} ph pt
  = refl

-- the empty list splits the empty string into one empty segment
splitCRL-nil : splitCRL [] ≡ [] ∷ []
splitCRL-nil = refl

-- `joinCRL` inverts `splitCRL`: splitting and rejoining recovers the string
-- (`prop_join_split_identity`)
joinCRL-splitCRL : ∀ s → joinCRL (splitCRL s) ≡ s
joinCRL-splitCRL s
  rewrite go-correct s [] []
        | JG s []
  = refl

-- consuming a CR/LF-free prefix with `go` accumulates it into `cur`
go-pure : ∀ {p} cur done → pure p → go p cur done ≡ go [] (reverse p ++ cur) done
go-pure {[]}        cur done _  = refl
go-pure {dig d ∷ p} cur done px
  rewrite go-pure {p} (dig d ∷ cur) done px
        | rev-cons (dig d) p
        | ++-assoc {xs = reverse p} {ys = dig d ∷ []} {zs = cur}
  = refl
go-pure {ax ∷ p}    cur done px
  rewrite go-pure {p} (ax ∷ cur) done px
        | rev-cons ax p
        | ++-assoc {xs = reverse p} {ys = ax ∷ []} {zs = cur}
  = refl
go-pure {cr ∷ p}    cur done px = ⊥-elim px
go-pure {lf ∷ p}    cur done px = ⊥-elim px

-- a CR/LF-free line splits into itself
splitCRL-pure : ∀ {p} → pure p → splitCRL p ≡ p ∷ []
splitCRL-pure {p} pp
  rewrite go-pure {p} [] [] pp
        | ++-identity-r {xs = reverse p}
        | rev-reverse p
  = refl

-- `G` through a CRLF pair in the middle: the segments of `s` (under `acc`),
-- then those of `q`.  Induction on `s`; the `cr ∷ cr` case reduces to the
-- tail `cr ∷ s''`.
split-mid-G : ∀ s q acc → G (s ++ sep ++ q) acc ≡ G s acc ++ G q []
split-mid-G []       q acc = refl
split-mid-G (dig d ∷ s') q acc
  rewrite split-mid-G s' q (dig d ∷ acc)
  = refl
split-mid-G (lf ∷ s') q acc
  rewrite split-mid-G s' q (lf ∷ acc)
  = refl
split-mid-G (ax ∷ s') q acc
  rewrite split-mid-G s' q (ax ∷ acc)
  = refl
split-mid-G (cr ∷ [])       q acc = refl
split-mid-G (cr ∷ lf ∷ s'') q acc
  rewrite split-mid-G s'' q []
  = refl
split-mid-G (cr ∷ dig d ∷ s'') q acc
  rewrite split-mid-G s'' q (dig d ∷ cr ∷ acc)
  = refl
split-mid-G (cr ∷ ax ∷ s'') q acc
  rewrite split-mid-G s'' q (ax ∷ cr ∷ acc)
  = refl
split-mid-G (cr ∷ cr ∷ s'') q acc
  rewrite split-mid-G (cr ∷ s'') q (cr ∷ acc)
  = refl

-- splitting through a CRLF pair: the segments of `s`, then those of `q`
split-mid : ∀ s q → splitCRL (s ++ sep ++ q) ≡ splitCRL s ++ splitCRL q
split-mid s q
  rewrite go-correct (s ++ sep ++ q) [] []
        | go-correct s [] []
        | go-correct q [] []
        | split-mid-G s q []
  = refl

-- a CR/LF-free prefix splits off as its own segment
split-prefix : ∀ {p q} → pure p → splitCRL (p ++ sep ++ q) ≡ p ∷ splitCRL q
split-prefix {p} {q} pp
  = trans (split-mid p q) (cong₂ _++_ (splitCRL-pure pp) refl)

-- a trailing CRLF produces one trailing empty segment
split-sep : ∀ s → splitCRL (s ++ sep) ≡ splitCRL s ++ [] ∷ []
split-sep s
  = trans (split-mid s []) (cong₂ _++_ refl splitCRL-nil)

-- `splitCRL` never returns the empty list
splitCRL-ne : ∀ s → splitCRL s ≢ []
splitCRL-ne s eq = G-ne s [] (trans (sym (go-correct s [] [])) eq)

-- `go`-form versions of the splitting lemmas: after a `rewrite` step the goal
-- is normalized, which unfolds `splitCRL` away, so the equations used in the
-- round-trip chains must match the goal in `go` form
go-pure-seg : ∀ {p} → pure p → go p [] [] ≡ p ∷ []
go-pure-seg {p} pp = splitCRL-pure pp

go-prefix-seg : ∀ {p q} → pure p → go (p ++ sep ++ q) [] [] ≡ p ∷ go q [] []
go-prefix-seg {p} {q} pp = split-prefix {p} {q} pp

go-mid-seg : ∀ s q → go (s ++ sep ++ q) [] [] ≡ go s [] [] ++ go q [] []
go-mid-seg s q = split-mid s q

joinCRL-go : ∀ s → joinCRL (go s [] []) ≡ s
joinCRL-go s = joinCRL-splitCRL s

-- the parser's view of a body: split on CRLF, drop the trailing empty line
-- the format's final CRLF produces
lastSeg? : List (List Ch) → Maybe (List Ch)
lastSeg? []          = nothing
lastSeg? (xs ∷ [])   = just xs
lastSeg? (_ ∷ x ∷ r) = lastSeg? (x ∷ r)

initSeg : List (List Ch) → List (List Ch)
initSeg []           = []
initSeg (xs ∷ [])    = []
initSeg (xs ∷ x ∷ r) = xs ∷ initSeg (x ∷ r)

dropEmptyLast : List (List Ch) → List (List Ch)
dropEmptyLast xs with lastSeg? xs
... | nothing      = []
... | just []      = initSeg xs
... | just (y ∷ _) = xs

wireLines : List Ch → List (List Ch)
wireLines s = dropEmptyLast (splitCRL s)

-- the last segment of a snoc list
lastSeg?-snoc : ∀ ys y → lastSeg? (ys ++ y ∷ []) ≡ just y
lastSeg?-snoc []       y = refl
lastSeg?-snoc (x ∷ xs) y
  with xs
... | []       = refl
... | x' ∷ xs' = lastSeg?-snoc (x' ∷ xs') y

-- `initSeg` of a snoc list
initSeg-snoc : ∀ ys y → initSeg (ys ++ y ∷ []) ≡ ys
initSeg-snoc []       y = refl
initSeg-snoc (x ∷ xs) y
  with xs
... | []       = refl
... | x' ∷ xs' = cong (x ∷_) (initSeg-snoc (x' ∷ xs') y)

-- dropping the trailing empty line of `ys ++ [[]]` recovers `ys`
dropEmptyLast-app : ∀ ys → dropEmptyLast (ys ++ [] ∷ []) ≡ ys
dropEmptyLast-app ys
  rewrite lastSeg?-snoc ys []
        | initSeg-snoc ys []
  = refl

-- a wire body (one that ends in the format's final CRLF) splits into the
-- body without that CRLF
wireLines-suffix : ∀ s → wireLines (s ++ sep) ≡ splitCRL s
wireLines-suffix s
  = trans (cong dropEmptyLast (split-sep s)) (dropEmptyLast-app (splitCRL s))

-- The octet length of a wire body
--
-- `to-request` (`Interface.agda:52`) advertises the body's octet length in
-- the `Content-Length` header.  Over the section 9 character carrier — one
-- octet per carrier character; the Rust mirrors pin the real UTF-8 byte
-- length, exactly as §9 does for the spec's postulated `show` and
-- `octet-strlen` — the wire body `joinCRL (h ∷ t) ++ sep` is, character by
-- character, the sum over the lines of the line length plus the two bytes of
-- its trailing CRLF.  `joinCRL-sep-len` is that closed form: it is what
-- `prop_content_length_is_octet_length` (`tests/request_parsing.rs`) checks
-- the parsed body's length actually is (the property's `parse_action` half is
-- the round trip `rt-*` of 9.3).  `wireLines-rejoin` is the wireLines-level
-- corollary: the parser's line extraction of a wire body re-joins to the body,
-- so the octet length the parser measures is the body's own.

-- the octet length of a line list: each line contributes its length plus the
-- two bytes of its trailing CRLF
crlf-len : List (List Ch) → Nat
crlf-len []           = zero
crlf-len (x ∷ [])     = length x + 2
crlf-len (x ∷ y ∷ ys) = length x + 2 + crlf-len (y ∷ ys)

-- `length` distributes over `++`
length-++ : ∀ {A : Set} (xs ys : List A) → length (xs ++ ys) ≡ length xs + length ys
length-++ []       ys = refl
length-++ (x ∷ xs) ys = cong suc (length-++ xs ys)

-- the separator is two characters
length-sep : length sep ≡ 2
length-sep = refl

-- a wire body of two-or-more lines peels its head line off
joinCRL-sep-step : ∀ h h' t' →
  joinCRL (h ∷ h' ∷ t') ++ sep ≡ h ++ sep ++ (joinCRL (h' ∷ t') ++ sep)
joinCRL-sep-step h h' t' =
  trans (++-assoc {xs = h} {ys = sep ++ joinCRL (h' ∷ t')} {zs = sep})
        (cong (h ++_) (++-assoc {xs = sep} {ys = joinCRL (h' ∷ t')} {zs = sep}))

-- the octet length of a wire body (`prop_content_length_is_octet_length`)
joinCRL-sep-len : ∀ (h : List Ch) (t : List (List Ch)) →
  length (joinCRL (h ∷ t) ++ sep) ≡ crlf-len (h ∷ t)
joinCRL-sep-len h [] rewrite length-++ h sep = refl
joinCRL-sep-len h (h' ∷ t') =
  trans (cong length (joinCRL-sep-step h h' t'))
  (trans (cong length (sym (++-assoc {xs = h} {ys = sep} {zs = joinCRL (h' ∷ t') ++ sep})))
  (trans (length-++ (h ++ sep) (joinCRL (h' ∷ t') ++ sep))
  (trans (cong₂ _+_ (trans (length-++ h sep) (cong (length h +_) length-sep)) refl)
          (cong₂ _+_ refl (joinCRL-sep-len h' t')))))

-- the wireLines-level corollary: re-joining the parser's wire lines of a
-- wire body reproduces the body, so its octet length is unchanged
wireLines-rejoin : ∀ (h : List Ch) (t : List (List Ch)) →
  joinCRL (wireLines (joinCRL (h ∷ t) ++ sep)) ++ sep ≡ joinCRL (h ∷ t) ++ sep
wireLines-rejoin h t =
  cong (λ xs → xs ++ sep)
    (trans (cong joinCRL (wireLines-suffix (joinCRL (h ∷ t))))
           (joinCRL-splitCRL (joinCRL (h ∷ t))))

-- The parser's leniency about a missing final CRLF.  `parse_action`
-- (`request.rs:220-223`) pops the trailing empty line only when the body ends
-- in one, so a body that ends in a non-empty line keeps every line: its
-- extraction is the split itself.  (`dropEmptyLast` implements the same pop,
-- and `wireLines-suffix` is the other half: the CRLF-terminated body.)
wireLines-nosep : ∀ {p} (q : Ch) (r : List Ch) → pure p → pure (q ∷ r) →
  wireLines (p ++ sep ++ q ∷ r) ≡ p ∷ (q ∷ r) ∷ []
wireLines-nosep {p} q r pp pq
  rewrite split-prefix {p} {q ∷ r} pp
        | splitCRL-pure {q ∷ r} pq
  = refl

-- 9.3 Endpoint parsers and round trips
--
-- Each endpoint decodes its wire lines into fields.  Numeric fields go
-- through `parseNat` (the bounded decode), free text is the remainder
-- rejoined with CRLF (recovered by `joinCRL-splitCRL`), and `post-reply`
-- takes the tweet id from the last line.  The `rt-*` lemmas are the round
-- trip: parsing the body `to-request` produces recovers every field
-- (`prop_action_roundtrip`).

-- exactly one numeric line: logout
parseNum1 : List (List Ch) → Maybe Nat
parseNum1 []          = nothing
parseNum1 (xs ∷ [])   = parseNat xs
parseNum1 (_ ∷ _ ∷ _) = nothing

-- exactly two numeric lines: delete-tweet, like-tweet, unlike-tweet,
-- private-timeline
parseNum2 : List (List Ch) → Maybe (Σ Nat (λ _ → Nat))
parseNum2 (xs ∷ ys ∷ [])
  with parseNat xs | parseNat ys
... | just x | just y = just (x , y)
... | _       | _       = nothing
parseNum2 _             = nothing

-- one or two numeric lines, the token optional: get-tweet, global-timeline
parseOptTok : List (List Ch) → Maybe (Σ (Maybe Nat) (λ _ → Nat))
parseOptTok (xs ∷ [])
  with parseNat xs
... | just n  = just (nothing , n)
... | nothing = nothing
parseOptTok (xs ∷ ys ∷ [])
  with parseNat xs | parseNat ys
... | just x | just y = just (just x , y)
... | _       | _       = nothing
parseOptTok _           = nothing

-- token line + free-text remainder: post-tweet, follow-user, unfollow-user
parseTokText : List (List Ch) → Maybe (Σ Nat (λ _ → List Ch))
parseTokText []          = nothing
parseTokText (xs ∷ rest)
  with parseNat xs
... | just n  = just (n , joinCRL rest)
... | nothing = nothing

-- everything but the last line (as segments), plus the last line decoded
parseNumText : List (List Ch) → Maybe (Σ (List (List Ch)) (λ _ → Nat))
parseNumText []        = nothing
parseNumText (xs ∷ [])
  with parseNat xs
... | just n  = just ([] , n)
... | nothing = nothing
parseNumText (xs ∷ ys ∷ rest)
  with parseNumText (ys ∷ rest)
... | just (segs , n) = just (xs ∷ segs , n)
... | nothing         = nothing

-- token line + free-text remainder + trailing numeric line: post-reply.
-- The remainder is examined first (as in the Rust parser, which checks the
-- line count before decoding the token), so a one-line body reduces to
-- `nothing` without knowing the token line
parseTokTextNum : List (List Ch) → Maybe (Σ Nat (λ _ → Σ (List Ch) (λ _ → Nat)))
parseTokTextNum []          = nothing
parseTokTextNum (xs ∷ rest)
  with parseNumText rest | parseNat xs
... | just (segs , n) | just x = just (x , (joinCRL segs , n))
... | _               | _       = nothing

-- username line + password remainder: login, signup
parseUserPass : List (List Ch) → Maybe (Σ (List Ch) (λ _ → List Ch))
parseUserPass []          = nothing
parseUserPass (xs ∷ rest) = just (xs , joinCRL rest)

-- the wrong-field-count rejections (the error side of the round trip)
parseNum1-empty-nothing : parseNum1 [] ≡ nothing
parseNum1-empty-nothing = refl

-- logout takes exactly one line: a second line is rejected, not silently
-- dropped (the parser checks the line count before decoding the token)
parseNum1-wrong-count : ∀ xs ys r → parseNum1 (xs ∷ ys ∷ r) ≡ nothing
parseNum1-wrong-count _ _ _ = refl

parseNum2-empty-nothing : parseNum2 [] ≡ nothing
parseNum2-empty-nothing = refl

-- post-reply needs two lines: one line is rejected
parseTokTextNum-empty-nothing : ∀ {xs} → parseTokTextNum (xs ∷ []) ≡ nothing
parseTokTextNum-empty-nothing {xs} = refl

-- delete-tweet expects exactly two lines: three or more are rejected.  The
-- statement needs the third segment to be cons-headed: with a neutral third
-- segment the "exactly two" clause forces a case split on it and the result
-- is stuck
parseNum2-wrong-count : ∀ xs ys zs r → parseNum2 (xs ∷ ys ∷ zs ∷ r) ≡ nothing
parseNum2-wrong-count xs ys zs r = refl

-- get-tweet expects one or two lines: three are rejected
parseOptTok-wrong-count : ∀ xs ys zs r → parseOptTok (xs ∷ ys ∷ zs ∷ r) ≡ nothing
parseOptTok-wrong-count xs ys zs r = refl

-- on a non-empty segment list, `parseNumText` takes everything but the last
-- line as the text
parseNumText-snoc : ∀ {ls} (u : List Ch) (n : Nat) → ls ≢ [] →
                    parseNat u ≡ just n →
                    parseNumText (ls ++ u ∷ []) ≡ just (ls , n)
parseNumText-snoc {[]}     u n neq _ = ⊥-elim (neq refl)
parseNumText-snoc {x ∷ []}  u n _ h
  rewrite h = refl
parseNumText-snoc {x ∷ y ∷ ls'} u n neq h
  rewrite parseNumText-snoc {y ∷ ls'} u n (λ ()) h
        = refl

-- concrete-input instantiations of the parsers.  The round-trip chains below
-- compose these with the splitting lemmas via `trans`/`cong`: the `rewrite`
-- tactic normalizes the goal between steps, which unfolds `render`/`td`
-- inside it and breaks equation matching, while typechecking unifies up to
-- full delta
parseNum2-just : ∀ xs ys x y → parseNat xs ≡ just x → parseNat ys ≡ just y →
                 parseNum2 (xs ∷ ys ∷ []) ≡ just (x , y)
parseNum2-just xs ys x y hx hy
  rewrite hx | hy = refl

parseOptTok-just1 : ∀ xs x → parseNat xs ≡ just x →
                    parseOptTok (xs ∷ []) ≡ just (nothing , x)
parseOptTok-just1 xs x hx
  rewrite hx = refl

parseOptTok-just2 : ∀ xs ys x y → parseNat xs ≡ just x → parseNat ys ≡ just y →
                    parseOptTok (xs ∷ ys ∷ []) ≡ just (just x , y)
parseOptTok-just2 xs ys x y hx hy
  rewrite hx | hy = refl

parseTokText-just : ∀ xs rest x → parseNat xs ≡ just x →
                    parseTokText (xs ∷ rest) ≡ just (x , joinCRL rest)
parseTokText-just xs rest x hx
  rewrite hx = refl

parseTokTextNum-just : ∀ xs rest x segs n →
  parseNumText rest ≡ just (segs , n) → parseNat xs ≡ just x →
  parseTokTextNum (xs ∷ rest) ≡ just (x , (joinCRL segs , n))
parseTokTextNum-just xs rest x segs n hrest hx
  rewrite hrest | hx = refl

-- logout: one numeric line (`rt-num1`)
rt-num1 : ∀ {n} → n < BOUND →
  parseNum1 (wireLines (joinCRL (render n ∷ []) ++ sep)) ≡ just n
rt-num1 {n} h
  = trans (cong parseNum1 (wireLines-suffix (render n)))
          (trans (cong parseNum1 (go-pure-seg {render n} (render-pure n)))
                 (decodeNat-render {n} h))

-- delete-tweet/like/unlike/private-timeline: two numeric lines (`rt-num2`)
rt-num2 : ∀ {tk n} → tk < BOUND → n < BOUND →
  parseNum2 (wireLines (joinCRL (render tk ∷ render n ∷ []) ++ sep)) ≡ just (tk , n)
rt-num2 {tk} {n} htk hn
  = trans (cong parseNum2 (wireLines-suffix (render tk ++ sep ++ render n)))
          (trans (cong parseNum2 (go-prefix-seg {p = render tk} {q = render n} (render-pure tk)))
          (trans (cong (λ ls → parseNum2 (render tk ∷ ls)) (go-pure-seg {render n} (render-pure n)))
                 (parseNum2-just (render tk) (render n) tk n
                    (decodeNat-render {tk} htk) (decodeNat-render {n} hn))))

-- follow-user/unfollow-user: token + username (`rt-tok-text`)
rt-tok-text : ∀ {tk user} → tk < BOUND → pure user →
  parseTokText (wireLines (joinCRL (render tk ∷ user ∷ []) ++ sep)) ≡ just (tk , user)
rt-tok-text {tk} {user} htk huser
  = trans (cong parseTokText (wireLines-suffix (render tk ++ sep ++ user)))
          (trans (cong parseTokText (go-prefix-seg {p = render tk} {q = user} (render-pure tk)))
          (trans (cong (λ ls → parseTokText (render tk ∷ ls)) (go-pure-seg {user} huser))
                 (parseTokText-just (render tk) (user ∷ []) tk (decodeNat-render {tk} htk))))

-- get-tweet/global-timeline with a token: two numeric lines
-- (`rt-tok-text-num`)
rt-tok-text-num : ∀ {tk n} → tk < BOUND → n < BOUND →
  parseOptTok (wireLines (joinCRL (render tk ∷ render n ∷ []) ++ sep)) ≡ just (just tk , n)
rt-tok-text-num {tk} {n} htk hn
  = trans (cong parseOptTok (wireLines-suffix (render tk ++ sep ++ render n)))
          (trans (cong parseOptTok (go-prefix-seg {p = render tk} {q = render n} (render-pure tk)))
          (trans (cong (λ ls → parseOptTok (render tk ∷ ls)) (go-pure-seg {render n} (render-pure n)))
                 (parseOptTok-just2 (render tk) (render n) tk n
                    (decodeNat-render {tk} htk) (decodeNat-render {n} hn))))

-- get-tweet/global-timeline anonymous: one numeric line
rt-opttok-anon : ∀ {n} → n < BOUND →
  parseOptTok (wireLines (joinCRL (render n ∷ []) ++ sep)) ≡ just (nothing , n)
rt-opttok-anon {n} hn
  = trans (cong parseOptTok (wireLines-suffix (render n)))
          (trans (cong parseOptTok (go-pure-seg {render n} (render-pure n)))
                 (parseOptTok-just1 (render n) n (decodeNat-render {n} hn)))

-- post-tweet: token + text, the text itself possibly containing CRLF
-- (`rt-post-tweet`)
rt-post-tweet : ∀ {tk txt} → tk < BOUND →
  parseTokText (wireLines (joinCRL (render tk ∷ txt ∷ []) ++ sep)) ≡ just (tk , txt)
rt-post-tweet {tk} {txt} htk
  = trans (cong parseTokText (wireLines-suffix (render tk ++ sep ++ txt)))
          (trans (cong parseTokText (go-prefix-seg {p = render tk} {q = txt} (render-pure tk)))
          (trans (parseTokText-just (render tk) (go txt [] []) tk (decodeNat-render {tk} htk))
                 (cong (λ r → just (tk , r)) (joinCRL-go txt))))

-- post-reply: token + text + trailing tweet id (`rt-post-reply`)
rt-post-reply : ∀ {tk twt txt} → tk < BOUND → twt < BOUND →
  parseTokTextNum (wireLines (joinCRL (render tk ∷ txt ∷ render twt ∷ []) ++ sep)) ≡
  just (tk , (txt , twt))
rt-post-reply {tk} {twt} {txt} htk htwt
  = trans (cong parseTokTextNum (wireLines-suffix (render tk ++ sep ++ txt ++ sep ++ render twt)))
          (trans (cong parseTokTextNum (go-prefix-seg {p = render tk} {q = txt ++ sep ++ render twt} (render-pure tk)))
          (trans (cong (λ ls → parseTokTextNum (render tk ∷ ls)) (go-mid-seg txt (render twt)))
          (trans (cong (λ ls → parseTokTextNum (render tk ∷ (go txt [] [] ++ ls)))
                      (go-pure-seg {render twt} (render-pure twt)))
          (trans (parseTokTextNum-just (render tk) (go txt [] [] ++ render twt ∷ [])
                    tk (go txt [] []) twt
                    (parseNumText-snoc (render twt) twt (splitCRL-ne txt)
                       (decodeNat-render {twt} htwt))
                    (decodeNat-render {tk} htk))
                 (cong (λ r → just (tk , (r , twt))) (joinCRL-go txt))))))

-- login/signup: username + password, the password possibly containing CRLF
-- (`rt-user-pass`)
rt-user-pass : ∀ {user pass} → pure user →
  parseUserPass (wireLines (joinCRL (user ∷ pass ∷ []) ++ sep)) ≡ just (user , pass)
rt-user-pass {user} {pass} huser
  = trans (cong parseUserPass (wireLines-suffix (user ++ sep ++ pass)))
          (trans (cong parseUserPass (go-prefix-seg {p = user} {q = pass} huser))
                 (trans refl (cong (λ r → just (user , r)) (joinCRL-go pass))))

-- The field-level rejections: the error side of the round trips above.  A body
-- whose field count or whose numeric field the endpoint cannot read decodes to
-- `nothing`, which `parse_action` reports as `WrongFieldCount` or `BadNumber`
-- (`tests/request_parsing.rs`).  Each `rt-*-bad` corollary is the wire form of
-- one: `to-request`'s body with a field the parser rejects.

-- no body line at all: the three shapes whose first field is a line
-- (`empty_field_count_rejections`)
parseTokText-empty-nothing : parseTokText [] ≡ nothing
parseTokText-empty-nothing = refl

parseOptTok-empty-nothing : parseOptTok [] ≡ nothing
parseOptTok-empty-nothing = refl

parseUserPass-empty-nothing : parseUserPass [] ≡ nothing
parseUserPass-empty-nothing = refl

-- the token line itself is not a number: post-tweet, follow-user, unfollow-user
parseTokText-first-bad : ∀ xs rest → parseNat xs ≡ nothing →
                                 parseTokText (xs ∷ rest) ≡ nothing
parseTokText-first-bad xs rest h
  with parseNat xs | h
... | nothing | _ = refl

-- the second of two numeric lines is not a number: delete-tweet, like-tweet,
-- unlike-tweet, private-timeline
parseNum2-second-bad : ∀ xs ys → parseNat ys ≡ nothing →
                               parseNum2 (xs ∷ ys ∷ []) ≡ nothing
parseNum2-second-bad xs ys h
  with parseNat xs | parseNat ys | h
... | just _  | nothing | _ = refl
... | nothing | _       | _ = refl

-- get-tweet/global-timeline with a token: the second line is the tweet id
parseOptTok-second-bad : ∀ xs ys → parseNat ys ≡ nothing →
                                 parseOptTok (xs ∷ ys ∷ []) ≡ nothing
parseOptTok-second-bad xs ys h
  with parseNat xs | parseNat ys | h
... | just _  | nothing | _ = refl
... | nothing | _       | _ = refl

-- a bad line anywhere but the first: `parseNumText` recurses to the end
parseNumText-snoc-bad : ∀ {ls} (u : List Ch) → ls ≢ [] → parseNat u ≡ nothing →
                                parseNumText (ls ++ u ∷ []) ≡ nothing
parseNumText-snoc-bad {[]}      u neq _ = ⊥-elim (neq refl)
parseNumText-snoc-bad {x ∷ []}   u _  h
  with parseNat u | h
... | nothing | _ = refl
parseNumText-snoc-bad {x ∷ y ∷ ls'} u neq h
  rewrite parseNumText-snoc-bad {y ∷ ls'} u (λ ()) h
  = refl

-- post-reply: the tweet-id line decides, whatever the text is
parseTokTextNum-rest-bad : ∀ xs rest → parseNumText rest ≡ nothing →
                                   parseTokTextNum (xs ∷ rest) ≡ nothing
parseTokTextNum-rest-bad xs rest h
  with parseNumText rest | h
... | nothing | _ = refl

-- delete-tweet/like-tweet/unlike-tweet/private-timeline whose second line is
-- not a number (`bad_number_in_second_field`)
rt-num2-second-bad : ∀ {tk bad} → tk < BOUND → pure bad → parseNat bad ≡ nothing →
  parseNum2 (wireLines (joinCRL (render tk ∷ bad ∷ []) ++ sep)) ≡ nothing
rt-num2-second-bad {tk} {bad} htk hbad hbadn
  = trans (cong parseNum2 (wireLines-suffix (render tk ++ sep ++ bad)))
          (trans (cong parseNum2 (go-prefix-seg {p = render tk} {q = bad} (render-pure tk)))
                 (trans (cong (λ ls → parseNum2 (render tk ∷ ls)) (go-pure-seg {bad} hbad))
                        (parseNum2-second-bad (render tk) bad hbadn)))

-- get-tweet/global-timeline with a token whose tweet-id line is not a number
rt-opttok-second-bad : ∀ {tk bad} → tk < BOUND → pure bad → parseNat bad ≡ nothing →
  parseOptTok (wireLines (joinCRL (render tk ∷ bad ∷ []) ++ sep)) ≡ nothing
rt-opttok-second-bad {tk} {bad} htk hbad hbadn
  = trans (cong parseOptTok (wireLines-suffix (render tk ++ sep ++ bad)))
          (trans (cong parseOptTok (go-prefix-seg {p = render tk} {q = bad} (render-pure tk)))
                 (trans (cong (λ ls → parseOptTok (render tk ∷ ls)) (go-pure-seg {bad} hbad))
                        (parseOptTok-second-bad (render tk) bad hbadn)))

-- post-tweet/follow-user whose token line is not a number
rt-tok-text-first-bad : ∀ {bad user} → pure bad → pure user → parseNat bad ≡ nothing →
  parseTokText (wireLines (joinCRL (bad ∷ user ∷ []) ++ sep)) ≡ nothing
rt-tok-text-first-bad {bad} {user} hbad huser hbadn
  = trans (cong parseTokText (wireLines-suffix (bad ++ sep ++ user)))
          (trans (cong parseTokText (go-prefix-seg {p = bad} {q = user} hbad))
                 (trans (cong (λ ls → parseTokText (bad ∷ ls)) (go-pure-seg {user} huser))
                        (parseTokText-first-bad bad (user ∷ []) hbadn)))

-- post-reply whose tweet-id line (the last one) is not a number
rt-post-reply-last-bad : ∀ {tk txt bad} → tk < BOUND → pure txt → pure bad →
  parseNat bad ≡ nothing →
  parseTokTextNum (wireLines (joinCRL (render tk ∷ txt ∷ bad ∷ []) ++ sep)) ≡ nothing
rt-post-reply-last-bad {tk} {txt} {bad} htk htxt hbadp hbadn
  = trans (cong parseTokTextNum (wireLines-suffix (render tk ++ sep ++ txt ++ sep ++ bad)))
  (trans (cong parseTokTextNum (go-prefix-seg {p = render tk} {q = txt ++ sep ++ bad} (render-pure tk)))
  (trans (cong (λ ls → parseTokTextNum (render tk ∷ ls)) (go-mid-seg txt bad))
  (trans (cong (λ ls → parseTokTextNum (render tk ∷ (go txt [] [] ++ ls))) (go-pure-seg {bad} hbadp))
                 (parseTokTextNum-rest-bad (render tk) (go txt [] [] ++ bad ∷ [])
                    (parseNumText-snoc-bad {go txt [] []} bad (splitCRL-ne txt) hbadn)))))

-- The CRLF edge cases of the free-text fields (`crlf_text_edge_cases` in
-- `tests/request_parsing.rs`), each one named instance of the round trip above
-- at a text the carrier forbids the split to lose: the empty text (the field
-- is an empty line), the text that *is* a separator (the field occupies two
-- lines, and rejoining their split recovers it), and the separator-terminated
-- text (an empty line sits between the text and a following field).  These are
-- the shapes a wire writer is most likely to get wrong, so each is stated
-- rather than left to the generality of `rt-post-tweet`/`rt-post-reply`/
-- `rt-user-pass`.

-- post-tweet with the empty text: the body is the token line and one empty line
rt-post-tweet-empty-text : ∀ {tk} → tk < BOUND →
  parseTokText (wireLines (joinCRL (render tk ∷ [] ∷ []) ++ sep)) ≡ just (tk , [])
rt-post-tweet-empty-text {tk} htk = rt-post-tweet {txt = []} htk

-- post-tweet whose text is exactly one CRLF: two lines, both empty
rt-post-tweet-crlf-text : ∀ {tk} → tk < BOUND →
  parseTokText (wireLines (joinCRL (render tk ∷ sep ∷ []) ++ sep)) ≡ just (tk , sep)
rt-post-tweet-crlf-text {tk} htk = rt-post-tweet {txt = sep} htk

-- post-reply with the empty text: the token line, the empty text line, the id
rt-post-reply-empty-text : ∀ {tk twt} → tk < BOUND → twt < BOUND →
  parseTokTextNum (wireLines (joinCRL (render tk ∷ [] ∷ render twt ∷ []) ++ sep)) ≡
  just (tk , ([] , twt))
rt-post-reply-empty-text {tk} {twt} htk htwt = rt-post-reply {tk} {twt} {[]} htk htwt

-- post-reply whose text ends in CRLF: the empty line before the id belongs to
-- the text, which is what makes the last line the id unambiguous
rt-post-reply-crlf-text : ∀ {tk twt} → tk < BOUND → twt < BOUND →
  parseTokTextNum
    (wireLines (joinCRL (render tk ∷ sep ∷ render twt ∷ []) ++ sep)) ≡
  just (tk , (sep , twt))
rt-post-reply-crlf-text {tk} {twt} htk htwt = rt-post-reply {tk} {twt} {sep} htk htwt

-- login/signup with the empty password: the username line and one empty line
rt-login-empty-pass : ∀ {user} → pure user →
  parseUserPass (wireLines (joinCRL (user ∷ [] ∷ []) ++ sep)) ≡ just (user , [])
rt-login-empty-pass {user} huser = rt-user-pass {pass = []} huser

-- 9.4 `from-input`: the command an action dispatches to
--
-- `Interface.agda:346` maps every `Action` constructor to exactly one
-- `Command`.  `t-from-input` is that table over the model types of 8.1, and
-- each of its equations holds by definition; `prop_from_input`
-- (`tests/request_parsing.rs`) checks the Rust `From<Action> for Command`
-- against the same table on generated actions.
--
-- The backend's `LoginToken`/`TweetId` are `Nat` narrowed to `i32`; the
-- narrowing is a representational bound (section 9.1's `BOUND`), not a
-- change of this table, which is stated on `Nat`.

data TAction : Set where
  ta-post-tweet       : Nat → String → TAction
  ta-post-reply       : Nat → String → Nat → TAction
  ta-delete-tweet     : Nat → Nat → TAction
  ta-like             : Nat → Nat → TAction
  ta-unlike           : Nat → Nat → TAction
  ta-follow           : Nat → String → TAction
  ta-unfollow         : Nat → String → TAction
  ta-get-tweet        : Maybe Nat → Nat → TAction
  ta-global-timeline  : Maybe Nat → Nat → TAction
  ta-private-timeline : Nat → Nat → TAction
  ta-login            : String → String → TAction
  ta-logout           : Nat → TAction
  ta-signup           : String → String → TAction

t-from-input : TAction → TCommand
t-from-input (ta-post-tweet sid txt)     = tc-publish sid txt nothing
t-from-input (ta-post-reply sid txt twt) = tc-publish sid txt (just twt)
t-from-input (ta-delete-tweet sid twt)   = tc-delete sid twt
t-from-input (ta-like sid twt)           = tc-like sid twt
t-from-input (ta-unlike sid twt)         = tc-unlike sid twt
t-from-input (ta-follow sid user)        = tc-follow sid user
t-from-input (ta-unfollow sid user)      = tc-unfollow sid user
t-from-input (ta-get-tweet msid twt)     = tc-read-post msid twt
t-from-input (ta-global-timeline msid n) = tc-global msid n
t-from-input (ta-private-timeline sid n) = tc-personal sid n
t-from-input (ta-login user pass)        = tc-auth user pass
t-from-input (ta-logout sid)             = tc-revoke sid
t-from-input (ta-signup user pass)       = tc-register user pass

fi-post-tweet       : ∀ sid txt → t-from-input (ta-post-tweet sid txt) ≡ tc-publish sid txt nothing
fi-post-tweet _ _   = refl

-- `publish` carries the parent as `just twt` (`from-input`'s second equation)
fi-post-reply       : ∀ sid txt twt →
                      t-from-input (ta-post-reply sid txt twt) ≡ tc-publish sid txt (just twt)
fi-post-reply _ _ _ = refl

fi-delete-tweet     : ∀ sid twt → t-from-input (ta-delete-tweet sid twt) ≡ tc-delete sid twt
fi-delete-tweet _ _ = refl

fi-like             : ∀ sid twt → t-from-input (ta-like sid twt) ≡ tc-like sid twt
fi-like _ _         = refl

fi-unlike           : ∀ sid twt → t-from-input (ta-unlike sid twt) ≡ tc-unlike sid twt
fi-unlike _ _       = refl

fi-follow           : ∀ sid user → t-from-input (ta-follow sid user) ≡ tc-follow sid user
fi-follow _ _       = refl

fi-unfollow         : ∀ sid user → t-from-input (ta-unfollow sid user) ≡ tc-unfollow sid user
fi-unfollow _ _     = refl

-- The token stays optional: both `get-tweet` equations map to `read-post`
fi-get-tweet        : ∀ msid twt → t-from-input (ta-get-tweet msid twt) ≡ tc-read-post msid twt
fi-get-tweet _ _    = refl

fi-global-timeline  : ∀ msid n → t-from-input (ta-global-timeline msid n) ≡ tc-global msid n
fi-global-timeline _ _ = refl

fi-private-timeline : ∀ sid n → t-from-input (ta-private-timeline sid n) ≡ tc-personal sid n
fi-private-timeline _ _ = refl

fi-login            : ∀ user pass → t-from-input (ta-login user pass) ≡ tc-auth user pass
fi-login _ _        = refl

fi-logout           : ∀ sid → t-from-input (ta-logout sid) ≡ tc-revoke sid
fi-logout _         = refl

fi-signup           : ∀ user pass → t-from-input (ta-signup user pass) ≡ tc-register user pass
fi-signup _ _       = refl

--------------------------------------------------------------------------------
-- 9.5 Transport-level rejection contracts
--
-- `backend/src/request.rs` reads the parts of a request the section 9.3 field
-- parsers do not see: the blank line that separates the header block from the
-- body, the request line, the `Content-Length` header, and the body length
-- against it.  `Interface.agda` defines no parsing — it fixes only
-- `to-request` — so this layer is a transport contract rather than a
-- spec-pinned property; the lemmas below state that contract over the same
-- models as 9.1-9.3 (the character carrier for the body, `String` for the
-- header names), and every transport unit test in `tests/request_parsing.rs`
-- cites one.
--------------------------------------------------------------------------------

-- The request line: the three tokens the spec's `to-request`
-- (`Interface.agda:52`) emits — `POST`, `/api/<name>`, `HTTP/1.1` — and the
-- five shapes `parse_route` (`request.rs:150-166`) rejects: a method other
-- than `POST`, a version other than `HTTP/1.1`, tokens after the version, a
-- path that is not under `/api/`, or fewer than three tokens (an empty request
-- line).
data RLine : Set where
  line    : String → RLine
  method  : RLine
  version : RLine
  extra   : RLine
  path    : RLine
  short   : RLine

-- The route table: the 13 `<name>`s, one per `Action` constructor
-- (`Interface.agda:34`).
routes : List String
routes = "post-tweet" ∷ "post-reply" ∷ "delete-tweet" ∷ "like-tweet" ∷
         "unlike-tweet" ∷ "follow-user" ∷ "unfollow-user" ∷ "get-tweet" ∷
         "global-timeline" ∷ "private-timeline" ∷ "logout" ∷ "login" ∷ "signup" ∷ []

routes-13 : length routes ≡ 13
routes-13 = refl

-- The table lookup of `parse_route`'s `match name`: `just <name>` for a route,
-- `nothing` for anything else.
name? : String → List String → Maybe String
name? n []       = nothing
name? n (r ∷ rs) with n ≟ₛ r
... | yes _ = just n
... | no  _  = name? n rs

-- `parse_route`'s answer: the route name, or `BadRoute`.
route? : RLine → Maybe String
route? (line n) = name? n routes
route? method   = nothing
route? version  = nothing
route? extra    = nothing
route? path     = nothing
route? short    = nothing

-- each rejected shape is `BadRoute` (`malformed_request_line_is_bad_route`)
route?-method-rejected  : route? method  ≡ nothing
route?-method-rejected  = refl

route?-version-rejected : route? version ≡ nothing
route?-version-rejected = refl

route?-extra-rejected   : route? extra   ≡ nothing
route?-extra-rejected   = refl

route?-path-rejected    : route? path    ≡ nothing
route?-path-rejected    = refl

-- an empty request line has fewer than three tokens
route?-short-rejected   : route? short   ≡ nothing
route?-short-rejected   = refl

-- `route?-known`: every name of the table is accepted, as itself.  The thirteen
-- clauses are the thirteen `Action` constructors; each unifies `<name>` with
-- its route and computes the lookup.
route?-known : ∀ {n} → n ∈ routes → route? (line n) ≡ just n
route?-known {n} here = refl
route?-known {n} (there here) = refl
route?-known {n} (there (there here)) = refl
route?-known {n} (there (there (there here))) = refl
route?-known {n} (there (there (there (there here)))) = refl
route?-known {n} (there (there (there (there (there here))))) = refl
route?-known {n} (there (there (there (there (there (there here)))))) = refl
route?-known {n} (there (there (there (there (there (there (there here))))))) = refl
route?-known {n} (there (there (there (there (there (there (there (there here)))))))) = refl
route?-known {n} (there (there (there (there (there (there (there (there (there here))))))))) = refl
route?-known {n} (there (there (there (there (there (there (there (there (there (there here)))))))))) = refl
route?-known {n} (there (there (there (there (there (there (there (there (there (there (there here))))))))))) = refl
route?-known {n} (there (there (there (there (there (there (there (there (there (there (there (there here)))))))))))) = refl

-- `route?-unknown-rejected`: the lookup's `nothing` is exactly the names off
-- the table, so a request whose `<name>` is not one of the 13 is `BadRoute`.
route?-unknown-rejected : ∀ {n} → route? (line n) ≡ nothing → n ∉ routes
route?-unknown-rejected {n} eq m∈ = nothing≢just (trans (sym eq) (route?-known m∈))

-- The `Content-Length` header.  `content_length` (`request.rs:172-186`) walks
-- the header block in order and decodes *every* matching value: the first
-- value `parseNat` rejects fails the whole request, and otherwise the *last*
-- matching value is the length.  The model carries each line as its value if
-- the line is `Content-Length` and `nothing` otherwise (the name test is the
-- case-insensitive `eq_ignore_ascii_case` of the Rust, an ASCII-only
-- refinement of the carrier, as `octet-strlen` is for `Data.String`).

-- The three outcomes: the length, the absent header (`MissingContentLength`),
-- or a value that is not a decimal within the bound (`BadContentLength`).
data CLOut : Set where
  cl-ok   : Nat → CLOut
  cl-none : CLOut
  cl-bad  : CLOut

-- `content_length` (`request.rs:172-186`): the decode-all walk.  A malformed
-- value aborts the walk (`request.rs:181`'s `?`); otherwise the last decoded
-- value is the answer, and a block with no matching line has none.  `cl-cont`
-- combines one decoded value with the answer of the rest of the walk.
cl-cont : Maybe Nat → CLOut → CLOut
cl-cont nothing  _         = cl-bad
cl-cont (just n) cl-none   = cl-ok n
cl-cont (just n) cl-bad    = cl-bad
cl-cont (just n) (cl-ok m) = cl-ok m

cl-all : List (Maybe (List Ch)) → CLOut
cl-all []             = cl-none
cl-all (nothing ∷ hs) = cl-all hs
cl-all (just v ∷ hs)  = cl-cont (parseNat v) (cl-all hs)

-- a line that is not `Content-Length` is skipped
cl-all-skip : ∀ (hs : List (Maybe (List Ch))) → cl-all (nothing ∷ hs) ≡ cl-all hs
cl-all-skip hs = refl

-- a malformed value rejects at once, whatever follows it
cl-all-bad : ∀ (v : List Ch) (hs : List (Maybe (List Ch))) →
  parseNat v ≡ nothing → cl-all (just v ∷ hs) ≡ cl-bad
cl-all-bad v hs h
  with parseNat v | h
... | nothing | _ = refl

-- a single valid value is the length
cl-all-ok : ∀ (v : List Ch) (n : Nat) → parseNat v ≡ just n →
  cl-all (just v ∷ []) ≡ cl-ok n
cl-all-ok v n h
  with parseNat v | h
... | just x | refl = refl
... | nothing | ()

-- a header block of non-matching lines (`Host`, `Accept`, `Content-Type`): no
-- `Content-Length` at all
nones : Nat → List (Maybe (List Ch))
nones zero    = []
nones (suc n) = nothing ∷ nones n

cl-all-nones : ∀ n → cl-all (nones n) ≡ cl-none
cl-all-nones zero    = refl
cl-all-nones (suc n) = trans (cl-all-skip (nones n)) (cl-all-nones n)

-- a duplicate whose first value is malformed rejects even when the last is
-- right (`malformed_content_length_is_rejected`, and the `None` branch of
-- `prop_content_length_last_wins`)
cl-all-bad-earlier : ∀ (v w : List Ch) (hs : List (Maybe (List Ch))) →
  parseNat v ≡ nothing → cl-all (just v ∷ just w ∷ hs) ≡ cl-bad
cl-all-bad-earlier v w hs h = cl-all-bad v (just w ∷ hs) h

-- two valid duplicates: the last value is the length (the duplicate case of
-- `malformed_content_length_is_rejected`, and the `Some` branch of
-- `prop_content_length_last_wins`)
cl-all-ok-dup : ∀ (v w : List Ch) (n m : Nat) →
  parseNat v ≡ just n → parseNat w ≡ just m →
  cl-all (just v ∷ just w ∷ []) ≡ cl-ok m
cl-all-ok-dup v w n m hv hw
  = trans (cong (λ X → cl-cont (parseNat v) X) (cl-all-ok w m hw))
          (trans (cong (λ Y → cl-cont Y (cl-ok m)) hv)
                 refl)

-- The body-length check (`request.rs:214-218`): a body shorter than the
-- advertised length is truncated, a longer one is malformed (anything past the
-- body would belong to the next request), an equal one is the body.
data BodyErr : Set where
  truncated : BodyErr
  too-long  : BodyErr

body? : Nat → Nat → Maybe BodyErr
body? adv act with act <? adv
... | yes _ = just truncated
... | no  _ with adv <? act
...   | yes _ = just too-long
...   | no  _ = nothing

-- the three cases at the byte counts the transport tests use
-- (`wrong_content_length_is_rejected`)
body?-less   : body? 9 3 ≡ just truncated
body?-less   = refl

body?-long   : body? 1 3 ≡ just too-long
body?-long   = refl

body?-equal  : body? 7 7 ≡ nothing
body?-equal  = refl
--------------------------------------------------------------------------------
-- 10. Rocket dispatch: from the wire request to the command response
--
-- The handler in `backend/src/server.rs` rebuilds the raw request from the
-- request parts, parses the body with the section 9 parser, and answers with
-- the command `from-input` (`Interface.agda:346`) assigns to the parsed
-- action.  Over the wire, Rocket's own HTTP parsing enforces `Content-Length`
-- and rejects malformed request lines before the handler runs, so the
-- reachable responses are exactly the section 9.3 round trip composed with
-- the section 9.4 table; the transport-level rejections stay unit-tested at
-- the parser level (`tests/request_parsing.rs`).
--
-- Each `wd-*` lemma below states that composition for one endpoint: parsing
-- the wire body of `to_request` with the endpoint parser and mapping the
-- decoded action through `w-from-input` answers the command `from-input`
-- assigns to it — the dispatch identity, over the section 9 character
-- carrier (the carrier the section 9 parsers produce, so the round trip and
-- the table compose in one statement).  `prop_dispatch_roundtrip`
-- (`tests/server.rs`) checks the same identity over the network: for a
-- generated action, POSTing its `to_request` body answers the JSON of
-- `Command::from(a)`.  Every lemma here is postulate-free.
--------------------------------------------------------------------------------

-- `Maybe`'s map, local to this section (the builtin `Maybe` has none).
mapM : ∀ {X Y : Set} → (X → Y) → Maybe X → Maybe Y
mapM f (just x) = just (f x)
mapM _ nothing  = nothing

-- The action constructors of 9.4, over the character carrier: one per
-- `Action` constructor of `Interface.agda:34`, with the free-text fields
-- carried as `List Ch` (what the section 9 parsers decode).
data WAction : Set where
  wa-post-tweet       : Nat → List Ch → WAction
  wa-post-reply       : Nat → List Ch → Nat → WAction
  wa-delete-tweet     : Nat → Nat → WAction
  wa-like             : Nat → Nat → WAction
  wa-unlike           : Nat → Nat → WAction
  wa-follow           : Nat → List Ch → WAction
  wa-unfollow         : Nat → List Ch → WAction
  wa-get-tweet        : Maybe Nat → Nat → WAction
  wa-global-timeline  : Maybe Nat → Nat → WAction
  wa-private-timeline : Nat → Nat → WAction
  wa-login            : List Ch → List Ch → WAction
  wa-logout           : Nat → WAction
  wa-signup           : List Ch → List Ch → WAction

-- The command table of 9.4, over the character carrier: the same thirteen
-- equations as `t-from-input`, with the text fields carried as `List Ch`.
data WCommand : Set where
  wc-publish   : Nat → List Ch → Maybe Nat → WCommand
  wc-delete    : Nat → Nat → WCommand
  wc-read-post : Maybe Nat → Nat → WCommand
  wc-personal  : Nat → Nat → WCommand
  wc-global    : Maybe Nat → Nat → WCommand
  wc-auth      : List Ch → List Ch → WCommand
  wc-revoke    : Nat → WCommand
  wc-register  : List Ch → List Ch → WCommand
  wc-follow    : Nat → List Ch → WCommand
  wc-unfollow  : Nat → List Ch → WCommand
  wc-like      : Nat → Nat → WCommand
  wc-unlike    : Nat → Nat → WCommand

w-from-input : WAction → WCommand
w-from-input (wa-post-tweet sid txt)     = wc-publish sid txt nothing
w-from-input (wa-post-reply sid txt twt) = wc-publish sid txt (just twt)
w-from-input (wa-delete-tweet sid twt)   = wc-delete sid twt
w-from-input (wa-like sid twt)           = wc-like sid twt
w-from-input (wa-unlike sid twt)         = wc-unlike sid twt
w-from-input (wa-follow sid user)        = wc-follow sid user
w-from-input (wa-unfollow sid user)      = wc-unfollow sid user
w-from-input (wa-get-tweet msid twt)     = wc-read-post msid twt
w-from-input (wa-global-timeline msid n) = wc-global msid n
w-from-input (wa-private-timeline sid n) = wc-personal sid n
w-from-input (wa-login user pass)        = wc-auth user pass
w-from-input (wa-logout sid)             = wc-revoke sid
w-from-input (wa-signup user pass)       = wc-register user pass

-- post-tweet: token + text, the text itself possibly containing CRLF.
wd-post-tweet : ∀ {tk txt} → tk < BOUND →
  mapM (λ p → w-from-input (wa-post-tweet (proj₁ p) (proj₂ p)))
    (parseTokText (wireLines (joinCRL (render tk ∷ txt ∷ []) ++ sep)))
  ≡ just (wc-publish tk txt nothing)
wd-post-tweet {tk} {txt} htk
  rewrite rt-post-tweet {tk} {txt} htk
  = refl

-- post-reply: token + text + trailing tweet id, the text between them.
wd-post-reply : ∀ {tk twt txt} → tk < BOUND → twt < BOUND →
  mapM (λ p → w-from-input (wa-post-reply (proj₁ p) (proj₁ (proj₂ p)) (proj₂ (proj₂ p))))
    (parseTokTextNum (wireLines (joinCRL (render tk ∷ txt ∷ render twt ∷ []) ++ sep)))
  ≡ just (wc-publish tk txt (just twt))
wd-post-reply {tk} {twt} {txt} htk htwt
  rewrite rt-post-reply {tk} {twt} {txt} htk htwt
  = refl

-- delete-tweet: token + tweet id, two numeric lines.
wd-delete-tweet : ∀ {tk twt} → tk < BOUND → twt < BOUND →
  mapM (λ p → w-from-input (wa-delete-tweet (proj₁ p) (proj₂ p)))
    (parseNum2 (wireLines (joinCRL (render tk ∷ render twt ∷ []) ++ sep)))
  ≡ just (wc-delete tk twt)
wd-delete-tweet {tk} {twt} htk htwt
  rewrite rt-num2 {tk} {twt} htk htwt
  = refl

-- like-tweet: token + tweet id.
wd-like : ∀ {tk twt} → tk < BOUND → twt < BOUND →
  mapM (λ p → w-from-input (wa-like (proj₁ p) (proj₂ p)))
    (parseNum2 (wireLines (joinCRL (render tk ∷ render twt ∷ []) ++ sep)))
  ≡ just (wc-like tk twt)
wd-like {tk} {twt} htk htwt
  rewrite rt-num2 {tk} {twt} htk htwt
  = refl

-- unlike-tweet: token + tweet id.
wd-unlike : ∀ {tk twt} → tk < BOUND → twt < BOUND →
  mapM (λ p → w-from-input (wa-unlike (proj₁ p) (proj₂ p)))
    (parseNum2 (wireLines (joinCRL (render tk ∷ render twt ∷ []) ++ sep)))
  ≡ just (wc-unlike tk twt)
wd-unlike {tk} {twt} htk htwt
  rewrite rt-num2 {tk} {twt} htk htwt
  = refl

-- private-timeline: token + length, two numeric lines.
wd-private-timeline : ∀ {tk n} → tk < BOUND → n < BOUND →
  mapM (λ p → w-from-input (wa-private-timeline (proj₁ p) (proj₂ p)))
    (parseNum2 (wireLines (joinCRL (render tk ∷ render n ∷ []) ++ sep)))
  ≡ just (wc-personal tk n)
wd-private-timeline {tk} {n} htk hn
  rewrite rt-num2 {tk} {n} htk hn
  = refl

-- follow-user: token + username, the username CR/LF-free.
wd-follow : ∀ {tk user} → tk < BOUND → pure user →
  mapM (λ p → w-from-input (wa-follow (proj₁ p) (proj₂ p)))
    (parseTokText (wireLines (joinCRL (render tk ∷ user ∷ []) ++ sep)))
  ≡ just (wc-follow tk user)
wd-follow {tk} {user} htk huser
  rewrite rt-tok-text {tk} {user} htk huser
  = refl

-- unfollow-user: token + username.
wd-unfollow : ∀ {tk user} → tk < BOUND → pure user →
  mapM (λ p → w-from-input (wa-unfollow (proj₁ p) (proj₂ p)))
    (parseTokText (wireLines (joinCRL (render tk ∷ user ∷ []) ++ sep)))
  ≡ just (wc-unfollow tk user)
wd-unfollow {tk} {user} htk huser
  rewrite rt-tok-text {tk} {user} htk huser
  = refl

-- get-tweet with a token: two numeric lines.
wd-get-tweet-auth : ∀ {tk twt} → tk < BOUND → twt < BOUND →
  mapM (λ p → w-from-input (wa-get-tweet (proj₁ p) (proj₂ p)))
    (parseOptTok (wireLines (joinCRL (render tk ∷ render twt ∷ []) ++ sep)))
  ≡ just (wc-read-post (just tk) twt)
wd-get-tweet-auth {tk} {twt} htk htwt
  rewrite rt-tok-text-num {tk} {twt} htk htwt
  = refl

-- get-tweet anonymous: one numeric line.
wd-get-tweet-anon : ∀ {twt} → twt < BOUND →
  mapM (λ p → w-from-input (wa-get-tweet (proj₁ p) (proj₂ p)))
    (parseOptTok (wireLines (joinCRL (render twt ∷ []) ++ sep)))
  ≡ just (wc-read-post nothing twt)
wd-get-tweet-anon {twt} htwt
  rewrite rt-opttok-anon {twt} htwt
  = refl

-- global-timeline with a token: two numeric lines.
wd-global-timeline-auth : ∀ {tk n} → tk < BOUND → n < BOUND →
  mapM (λ p → w-from-input (wa-global-timeline (proj₁ p) (proj₂ p)))
    (parseOptTok (wireLines (joinCRL (render tk ∷ render n ∷ []) ++ sep)))
  ≡ just (wc-global (just tk) n)
wd-global-timeline-auth {tk} {n} htk hn
  rewrite rt-tok-text-num {tk} {n} htk hn
  = refl

-- global-timeline anonymous: one numeric line.
wd-global-timeline-anon : ∀ {n} → n < BOUND →
  mapM (λ p → w-from-input (wa-global-timeline (proj₁ p) (proj₂ p)))
    (parseOptTok (wireLines (joinCRL (render n ∷ []) ++ sep)))
  ≡ just (wc-global nothing n)
wd-global-timeline-anon {n} hn
  rewrite rt-opttok-anon {n} hn
  = refl

-- login: username + password, the password possibly containing CRLF.
wd-login : ∀ {user pass} → pure user →
  mapM (λ p → w-from-input (wa-login (proj₁ p) (proj₂ p)))
    (parseUserPass (wireLines (joinCRL (user ∷ pass ∷ []) ++ sep)))
  ≡ just (wc-auth user pass)
wd-login {user} {pass} huser
  rewrite rt-user-pass {user} {pass} huser
  = refl

-- logout: token only, one numeric line.
wd-logout : ∀ {n} → n < BOUND →
  mapM (λ p → w-from-input (wa-logout p))
    (parseNum1 (wireLines (joinCRL (render n ∷ []) ++ sep)))
  ≡ just (wc-revoke n)
wd-logout {n} hn
  rewrite rt-num1 {n} hn
  = refl

-- signup: username + password.
wd-signup : ∀ {user pass} → pure user →
  mapM (λ p → w-from-input (wa-signup (proj₁ p) (proj₂ p)))
    (parseUserPass (wireLines (joinCRL (user ∷ pass ∷ []) ++ sep)))
  ≡ just (wc-register user pass)
wd-signup {user} {pass} huser
  rewrite rt-user-pass {user} {pass} huser
  = refl

-- 10.1 Response serialization: the JSON shape of commands and errors
--
-- The spec fixes `Command` (`Twitter.agda:111`) and `from-input`
-- (`Interface.agda:346`), but no JSON encoding: the wire body of a response
-- is a transport contract of the backend.  `backend/src/server.rs` answers a
-- successful dispatch with serde's default externally tagged encoding of
-- `Command` (`step.rs`): the variant name (`Publish`, `ReadPost`, …) is the
-- single key, the variant's fields the value in declaration order, and
-- `Option` as the number or `null`.  The lemmas below model that encoding
-- over the section 8.1 `TCommand` (the `String` carrier of `step.rs`'s
-- `Command`), in the style of 9.5: postulate-free `refl` equations pinning
-- the shape, each cited by the test in `tests/response_serialization.rs`
-- that checks it.  The twelve `js-*` lemmas pin the exact object of every
-- constructor (`command_json_shape_is_externally_tagged`); `jmaybe-just`
-- and `jmaybe-nothing` pin the `Some`/`none` rendering the same test checks
-- in both shapes; `ser-key∈names` states the ∀-shaped fact
-- `prop_command_json_names_the_constructor` checks: every command
-- serializes under one of the twelve variant names.
--
-- The same subsection pins the error responses: `parse_error_response` maps
-- every `ParseError` to a status and the two-field JSON body
-- `{"error": …, "message": …}` (`ApiError`).  The six `er-*` lemmas copy the
-- Rust table and the six `er-body-*` lemmas its two-key body; the three
-- transport variants unreachable over the wire (`MissingContentLength`,
-- `BadContentLength`, `TruncatedBody` — Rocket's HTTP parsing rejects those
-- requests first) are checked at the function level by
-- `tests/response_serialization.rs` (the reachable ones are also checked
-- over the wire in `tests/server.rs`).

-- The JSON carrier: numbers, strings, `null`, and objects as field lists
-- (serde_json's value tree, restricted to what the responses contain).
data JValue : Set where
  jnum  : Nat → JValue
  jstr  : String → JValue
  jnull : JValue
  jobj  : List (String × JValue) → JValue

-- `Option<i32>` as serde renders it: `just n` is the number, `nothing` is
-- `null` (the `parent` field of `publish`, the `sid` of the two timeline
-- reads).
jmaybe : Maybe Nat → JValue
jmaybe (just n) = jnum n
jmaybe nothing  = jnull

-- The two rendering equations, at the shapes of the table test.
jmaybe-just : ∀ n → jmaybe (just n) ≡ jnum n
jmaybe-just _ = refl

jmaybe-nothing : jmaybe nothing ≡ jnull
jmaybe-nothing = refl

-- The externally tagged encoding of `Command` (`step.rs`): one clause per
-- constructor, the variant name as the single key, the fields in
-- declaration order (the argument order of `TCommand`).
ser-command : TCommand → JValue
ser-command (tc-publish sid txt parent) =
  jobj ( ("Publish" , jobj ( ("sid" , jnum sid)
                           ∷ ("text" , jstr txt)
                           ∷ ("parent" , jmaybe parent)
                           ∷ [] ))
       ∷ [] )
ser-command (tc-delete sid pid) =
  jobj ( ("Delete" , jobj ( ("sid" , jnum sid) ∷ ("pid" , jnum pid) ∷ [] ))
       ∷ [] )
ser-command (tc-read-post msid pid) =
  jobj ( ("ReadPost" , jobj ( ("sid" , jmaybe msid) ∷ ("pid" , jnum pid) ∷ [] ))
       ∷ [] )
ser-command (tc-personal sid n) =
  jobj ( ("ReadPersonalTimeline" , jobj ( ("sid" , jnum sid) ∷ ("n" , jnum n) ∷ [] ))
       ∷ [] )
ser-command (tc-global msid n) =
  jobj ( ("ReadGlobalTimeline" , jobj ( ("sid" , jmaybe msid) ∷ ("n" , jnum n) ∷ [] ))
       ∷ [] )
ser-command (tc-auth username password) =
  jobj ( ("Authenticate" , jobj ( ("username" , jstr username)
                                 ∷ ("password" , jstr password)
                                 ∷ [] ))
       ∷ [] )
ser-command (tc-revoke sid) =
  jobj ( ("RevokeToken" , jobj ( ("sid" , jnum sid) ∷ [] )) ∷ [] )
ser-command (tc-register username password) =
  jobj ( ("Register" , jobj ( ("username" , jstr username)
                             ∷ ("password" , jstr password)
                             ∷ [] ))
       ∷ [] )
ser-command (tc-follow sid followee) =
  jobj ( ("Follow" , jobj ( ("sid" , jnum sid) ∷ ("followee" , jstr followee) ∷ [] ))
       ∷ [] )
ser-command (tc-unfollow sid followee) =
  jobj ( ("Unfollow" , jobj ( ("sid" , jnum sid) ∷ ("followee" , jstr followee) ∷ [] ))
       ∷ [] )
ser-command (tc-like sid pid) =
  jobj ( ("Like" , jobj ( ("sid" , jnum sid) ∷ ("pid" , jnum pid) ∷ [] )) ∷ [] )
ser-command (tc-unlike sid pid) =
  jobj ( ("Unlike" , jobj ( ("sid" , jnum sid) ∷ ("pid" , jnum pid) ∷ [] )) ∷ [] )

-- The exact object of every constructor (the rows of
-- `command_json_shape_is_externally_tagged`; the optional fields in both
-- shapes go through `jmaybe`, pinned by its two equations above).
js-publish : ∀ sid txt parent →
  ser-command (tc-publish sid txt parent)
  ≡ jobj ( ("Publish" , jobj ( ("sid" , jnum sid)
                             ∷ ("text" , jstr txt)
                             ∷ ("parent" , jmaybe parent)
                             ∷ [] ))
         ∷ [] )
js-publish _ _ _ = refl

js-delete : ∀ sid pid →
  ser-command (tc-delete sid pid)
  ≡ jobj ( ("Delete" , jobj ( ("sid" , jnum sid) ∷ ("pid" , jnum pid) ∷ [] )) ∷ [] )
js-delete _ _ = refl

js-read-post : ∀ msid pid →
  ser-command (tc-read-post msid pid)
  ≡ jobj ( ("ReadPost" , jobj ( ("sid" , jmaybe msid) ∷ ("pid" , jnum pid) ∷ [] )) ∷ [] )
js-read-post _ _ = refl

js-personal-timeline : ∀ sid n →
  ser-command (tc-personal sid n)
  ≡ jobj ( ("ReadPersonalTimeline" , jobj ( ("sid" , jnum sid) ∷ ("n" , jnum n) ∷ [] )) ∷ [] )
js-personal-timeline _ _ = refl

js-global-timeline : ∀ msid n →
  ser-command (tc-global msid n)
  ≡ jobj ( ("ReadGlobalTimeline" , jobj ( ("sid" , jmaybe msid) ∷ ("n" , jnum n) ∷ [] )) ∷ [] )
js-global-timeline _ _ = refl

js-auth : ∀ username password →
  ser-command (tc-auth username password)
  ≡ jobj ( ("Authenticate" , jobj ( ("username" , jstr username)
                                  ∷ ("password" , jstr password)
                                  ∷ [] ))
         ∷ [] )
js-auth _ _ = refl

js-revoke : ∀ sid →
  ser-command (tc-revoke sid)
  ≡ jobj ( ("RevokeToken" , jobj ( ("sid" , jnum sid) ∷ [] )) ∷ [] )
js-revoke _ = refl

js-register : ∀ username password →
  ser-command (tc-register username password)
  ≡ jobj ( ("Register" , jobj ( ("username" , jstr username)
                              ∷ ("password" , jstr password)
                              ∷ [] ))
         ∷ [] )
js-register _ _ = refl

js-follow : ∀ sid followee →
  ser-command (tc-follow sid followee)
  ≡ jobj ( ("Follow" , jobj ( ("sid" , jnum sid) ∷ ("followee" , jstr followee) ∷ [] )) ∷ [] )
js-follow _ _ = refl

js-unfollow : ∀ sid followee →
  ser-command (tc-unfollow sid followee)
  ≡ jobj ( ("Unfollow" , jobj ( ("sid" , jnum sid) ∷ ("followee" , jstr followee) ∷ [] )) ∷ [] )
js-unfollow _ _ = refl

js-like : ∀ sid pid →
  ser-command (tc-like sid pid)
  ≡ jobj ( ("Like" , jobj ( ("sid" , jnum sid) ∷ ("pid" , jnum pid) ∷ [] )) ∷ [] )
js-like _ _ = refl

js-unlike : ∀ sid pid →
  ser-command (tc-unlike sid pid)
  ≡ jobj ( ("Unlike" , jobj ( ("sid" , jnum sid) ∷ ("pid" , jnum pid) ∷ [] )) ∷ [] )
js-unlike _ _ = refl

-- The twelve variant names, in declaration order (the mirror of the `NAMES`
-- array of `tests/response_serialization.rs`), and the table's size.
cmd-names : List String
cmd-names = "Publish" ∷ "Delete" ∷ "ReadPost" ∷ "ReadPersonalTimeline" ∷
            "ReadGlobalTimeline" ∷ "Authenticate" ∷ "RevokeToken" ∷ "Register" ∷
            "Follow" ∷ "Unfollow" ∷ "Like" ∷ "Unlike" ∷ []

names-12 : length cmd-names ≡ 12
names-12 = refl

-- The serialization key of a command: the variant name.
ser-key : TCommand → String
ser-key (tc-publish _ _ _)  = "Publish"
ser-key (tc-delete _ _)     = "Delete"
ser-key (tc-read-post _ _)  = "ReadPost"
ser-key (tc-personal _ _)   = "ReadPersonalTimeline"
ser-key (tc-global _ _)     = "ReadGlobalTimeline"
ser-key (tc-auth _ _)       = "Authenticate"
ser-key (tc-revoke _)       = "RevokeToken"
ser-key (tc-register _ _)   = "Register"
ser-key (tc-follow _ _)     = "Follow"
ser-key (tc-unfollow _ _)   = "Unfollow"
ser-key (tc-like _ _)       = "Like"
ser-key (tc-unlike _ _)     = "Unlike"

-- `ser-key∈names`: every command serializes under one of the twelve names
-- (the ∀-shaped fact `prop_command_json_names_the_constructor` checks on
-- generated commands; the twelve clauses are the twelve constructors, as
-- `route?-known`'s thirteen are the thirteen routes).
ser-key∈names : ∀ c → ser-key c ∈ cmd-names
ser-key∈names (tc-publish _ _ _)  = here
ser-key∈names (tc-delete _ _)     = there here
ser-key∈names (tc-read-post _ _)  = there (there here)
ser-key∈names (tc-personal _ _)   = there (there (there here))
ser-key∈names (tc-global _ _)     = there (there (there (there here)))
ser-key∈names (tc-auth _ _)       = there (there (there (there (there here))))
ser-key∈names (tc-revoke _)       = there (there (there (there (there (there here)))))
ser-key∈names (tc-register _ _)   = there (there (there (there (there (there (there here))))))
ser-key∈names (tc-follow _ _)     = there (there (there (there (there (there (there (there here)))))))
ser-key∈names (tc-unfollow _ _)   = there (there (there (there (there (there (there (there (there here))))))))
ser-key∈names (tc-like _ _)       = there (there (there (there (there (there (there (there (there (there here)))))))))
ser-key∈names (tc-unlike _ _)     = there (there (there (there (there (there (there (there (there (there (there here))))))))))

-- The six `ParseError` variants (`request.rs`), one per constructor, and
-- the two statuses `parse_error_response` answers with.
data PErr : Set where
  pe-bad-route              : PErr
  pe-missing-content-length : PErr
  pe-bad-content-length     : PErr
  pe-truncated-body         : PErr
  pe-wrong-field-count      : PErr
  pe-bad-number             : PErr

data Http : Set where
  http-400 : Http
  http-404 : Http

-- `parse_error_response` (`server.rs`): the status, the variant name and the
-- message of every `ParseError`, copied from the Rust table — an unknown
-- route or method is a 404, every other rejection a 400.
err-resp : PErr → Http × (String × String)
err-resp pe-bad-route =
  http-404 , ("BadRoute" , "the route or method is not one of the thirteen API endpoints")
err-resp pe-missing-content-length =
  http-400 , ("MissingContentLength" , "the request has no Content-Length header")
err-resp pe-bad-content-length =
  http-400 , ("BadContentLength" , "the body does not match the advertised Content-Length")
err-resp pe-truncated-body =
  http-400 , ("TruncatedBody" , "the request ends before the advertised body")
err-resp pe-wrong-field-count =
  http-400 , ("WrongFieldCount" , "the body does not have the field count the endpoint expects")
err-resp pe-bad-number =
  http-400 , ("BadNumber" , "a numeric field is not a canonical decimal within the i32 bound")

-- The six rows of `parse_error_response_maps_every_variant`
-- (`tests/response_serialization.rs`), status, name and message at once.
er-bad-route : err-resp pe-bad-route ≡
  (http-404 , ("BadRoute" , "the route or method is not one of the thirteen API endpoints"))
er-bad-route = refl

er-missing-content-length : err-resp pe-missing-content-length ≡
  (http-400 , ("MissingContentLength" , "the request has no Content-Length header"))
er-missing-content-length = refl

er-bad-content-length : err-resp pe-bad-content-length ≡
  (http-400 , ("BadContentLength" , "the body does not match the advertised Content-Length"))
er-bad-content-length = refl

er-truncated-body : err-resp pe-truncated-body ≡
  (http-400 , ("TruncatedBody" , "the request ends before the advertised body"))
er-truncated-body = refl

er-wrong-field-count : err-resp pe-wrong-field-count ≡
  (http-400 , ("WrongFieldCount" , "the body does not have the field count the endpoint expects"))
er-wrong-field-count = refl

er-bad-number : err-resp pe-bad-number ≡
  (http-400 , ("BadNumber" , "a numeric field is not a canonical decimal within the i32 bound"))
er-bad-number = refl

-- The error body: the two-field JSON object `{"error": …, "message": …}`
-- (`ApiError`'s serialization), built from the table above.
err-body : PErr → JValue
err-body e =
  jobj ( ("error" , jstr (proj₁ (proj₂ (err-resp e))))
       ∷ ("message" , jstr (proj₂ (proj₂ (err-resp e))))
       ∷ [] )

-- The body of every variant: the two keys in declaration order
-- (`api_error_json_shape` and the body assertion of
-- `parse_error_response_maps_every_variant`).
er-body-bad-route : err-body pe-bad-route ≡
  jobj ( ("error" , jstr "BadRoute")
       ∷ ("message" , jstr "the route or method is not one of the thirteen API endpoints")
       ∷ [] )
er-body-bad-route = refl

er-body-missing-content-length : err-body pe-missing-content-length ≡
  jobj ( ("error" , jstr "MissingContentLength")
       ∷ ("message" , jstr "the request has no Content-Length header")
       ∷ [] )
er-body-missing-content-length = refl

er-body-bad-content-length : err-body pe-bad-content-length ≡
  jobj ( ("error" , jstr "BadContentLength")
       ∷ ("message" , jstr "the body does not match the advertised Content-Length")
       ∷ [] )
er-body-bad-content-length = refl

er-body-truncated-body : err-body pe-truncated-body ≡
  jobj ( ("error" , jstr "TruncatedBody")
       ∷ ("message" , jstr "the request ends before the advertised body")
       ∷ [] )
er-body-truncated-body = refl

er-body-wrong-field-count : err-body pe-wrong-field-count ≡
  jobj ( ("error" , jstr "WrongFieldCount")
       ∷ ("message" , jstr "the body does not have the field count the endpoint expects")
       ∷ [] )
er-body-wrong-field-count = refl

er-body-bad-number : err-body pe-bad-number ≡
  jobj ( ("error" , jstr "BadNumber")
       ∷ ("message" , jstr "a numeric field is not a canonical decimal within the i32 bound")
       ∷ [] )
er-body-bad-number = refl

-- 10.2 The dispatch layer's wire contract: `rebuild`, the catcher, and the
-- `parse_action` pass-through
--
-- `backend/src/server.rs`'s handler answers a request in three steps:
-- `rebuild` reconstructs the raw request text from the parts Rocket hands the
-- handler, `parse_action` (section 9) decodes it, and the answer is either the
-- command `from-input` assigns or `parse_error_response`'s rejection.  The
-- section 10 `wd-*` lemmas pin the decode-and-dispatch identity for the
-- reachable requests; this subsection pins the two layers around it.
--
-- * `rebuild`'s output shape — the request line, every header verbatim, then
--   the body verbatim — over the same carriers the backend uses (`String` for
--   the method, target, and header text; the section 9 character carrier for
--   the wire body).  The spec's `to-request` (`Interface.agda:52`) is built
--   from postulated string operations (`unlines-crlf`, `show`, `octet-strlen`,
--   `host`), so a byte-for-byte model of it is out of reach postulate-free;
--   the lemmas below pin the structure `tests/route_dispatch.rs` checks, and
--   `rb-wireLines` ties `rebuild`'s verbatim body to the section 9 line
--   extraction the round trips invert.  String append is `Data.String._++_`
--   renamed to `sapp` and used in prefix form (the infix name `_++_` is
--   already `Data.List._++_` here, and the two are ambiguous as infix).
--
-- * the dispatch contract around the parser: the 404 catcher answers exactly
--   `parse_error_response`'s `BadRoute`, and a field-level rejection passes
--   through as `parse_error_response`'s 400.  The three transport rejections
--   (`MissingContentLength`, `BadContentLength`, `TruncatedBody`) are
--   unreachable over the wire — Rocket's HTTP parsing rejects those requests
--   before the handler runs — so they stay pinned at the function level by
--   `parse_error_response_maps_every_variant` (`tests/response_serialization.rs`)
--   and are not restated here.
--
-- Every lemma is postulate-free, each cited by the test in
-- `tests/route_dispatch.rs` that checks it.

-- The request line `rebuild` emits: `METHOD TARGET HTTP/1.1`.
req-line : String → String → String
req-line m t = sapp m (sapp " " (sapp t " HTTP/1.1"))

-- One header line: `NAME: VALUE`, the value verbatim.
hdr-line : String × String → String
hdr-line (n , v) = sapp n (sapp ": " v)

-- `rebuild`'s wire text as the two parts it emits: the header block — the
-- request line, then one line per header in the map's iteration order — and
-- the body, appended verbatim.  The blank line between block and body is the
-- split point; the CRLF terminators are the wire format's, pinned by
-- `rb-wireLines` and the section 9 join/split laws.
rb : String → String → List (String × String) → List Ch → List String × List Ch
rb m t hs b = (req-line m t ∷ map hdr-line hs) , b

-- `rb-block-shape` (`rebuild_matches_the_spec_request_line`,
-- `rebuild_headers_verbatim`): the block is the request line followed by the
-- header lines in order.
rb-block-shape : ∀ m t hs b →
  proj₁ (rb m t hs b) ≡ req-line m t ∷ map hdr-line hs
rb-block-shape _ _ _ _ = refl

-- `rb-body-verbatim` (`rebuild_matches_the_spec_request_line`,
-- `rebuild_empty_body`, `prop_rebuild_feeds_parse_action`): the body is
-- appended verbatim — empty or not, CRLF and all.
rb-body-verbatim : ∀ m t hs b → proj₂ (rb m t hs b) ≡ b
rb-body-verbatim _ _ _ _ = refl

-- `rb-no-headers` (`rebuild_no_headers`): an empty header map yields the
-- request line alone as the block.
rb-no-headers : ∀ m t b → rb m t [] b ≡ ((req-line m t ∷ []) , b)
rb-no-headers _ _ _ = refl

-- `rb-request-line` (`rebuild_matches_the_spec_request_line`,
-- `rebuild_target_verbatim`): the request line is `METHOD TARGET HTTP/1.1`
-- with the target embedded verbatim — `rebuild` does no encoding, so a query
-- string survives untouched.
rb-request-line : ∀ m t → req-line m t ≡ sapp m (sapp " " (sapp t " HTTP/1.1"))
rb-request-line _ _ = refl

-- `rb-hdr-line` (`rebuild_headers_verbatim`): each header line is `NAME: VALUE`
-- with the value untouched — spaces, `;`, and case survive.
rb-hdr-line : ∀ n v → hdr-line (n , v) ≡ sapp n (sapp ": " v)
rb-hdr-line _ _ = refl

-- `rb-wireLines` (`prop_rebuild_feeds_parse_action`): the body `rebuild`
-- emits verbatim is the wire body; the section 9 line extraction `wireLines`
-- of the CRLF-terminated wire body `joinCRL (h ∷ t) ++ sep` is the line list
-- the endpoint parser reads.  Composed with the `rt-*` round trips (9.3) this
-- is the body half of the dispatch identity through `rebuild`.
rb-wireLines : ∀ {h t} → pure h → AllPure t →
  wireLines (joinCRL (h ∷ t) ++ sep) ≡ h ∷ t
rb-wireLines {h} {t} ph pt
  = trans (cong dropEmptyLast (splitCRL-ucrlf ph pt)) (dropEmptyLast-app (h ∷ t))

-- The 404 catcher (`server.rs`'s `not_found`): the status and JSON body of an
-- unmatched route or method — exactly `parse_error_response`'s for `BadRoute`
-- (the module-doc claim and `catcher_json_is_bad_route_response`).
catcher : Http × JValue
catcher = (http-404 , err-body pe-bad-route)

-- `catcher-≡-er-bad-route` (`wrong_methods_are_404`,
-- `near_miss_routes_are_404`, `catcher_json_is_bad_route_response`): the
-- catcher's status and body are `parse_error_response`'s for `BadRoute`.
catcher-≡-er-bad-route :
  catcher ≡ ((proj₁ (err-resp pe-bad-route) , err-body pe-bad-route))
catcher-≡-er-bad-route = refl

-- The dispatcher's answer (`server.rs`'s `dispatch`): a parsed action's
-- command, or the `parse_error_response` of the rejection.
disp-ok : TAction → JValue
disp-ok a = ser-command (t-from-input a)

disp-err : PErr → Http × JValue
disp-err e = (proj₁ (err-resp e) , err-body e)

-- `disp-ok` (`prop_dispatch_matches_locally_parsed_spec_request`): the
-- successful answer is the command `from-input` assigns, serialized as in
-- 10.1; the `fi-*` (9.4) and `js-*` (10.1) lemmas give its shape.
disp-ok-≡ : ∀ a → disp-ok a ≡ ser-command (t-from-input a)
disp-ok-≡ _ = refl

-- `disp-err-wrong-field-count` (`dispatch_passes_wrong_field_count`): a
-- field-count rejection passes through as `parse_error_response`'s 400.
disp-err-wrong-field-count :
  disp-err pe-wrong-field-count ≡
  ((http-400 , jobj ( ("error" , jstr "WrongFieldCount")
                    ∷ ("message" , jstr "the body does not have the field count the endpoint expects")
                    ∷ [] )))
disp-err-wrong-field-count = refl

-- `disp-err-bad-number` (`dispatch_passes_bad_number`): a non-canonical
-- numeric token passes through as `parse_error_response`'s 400.
disp-err-bad-number :
  disp-err pe-bad-number ≡
  ((http-400 , jobj ( ("error" , jstr "BadNumber")
                    ∷ ("message" , jstr "a numeric field is not a canonical decimal within the i32 bound")
                    ∷ [] )))
disp-err-bad-number = refl

-- `near-miss-*` (`near_miss_routes_are_404`): the router matches the path
-- exactly, so a trailing slash, an uppercase name, a wrong prefix, or the
-- bare `/api/` is not one of the thirteen routes and `route?` rejects it.
near-miss-trailing-slash : route? (line "login/") ≡ nothing
near-miss-trailing-slash = refl

near-miss-uppercase : route? (line "LOGIN") ≡ nothing
near-miss-uppercase = refl

near-miss-bare-api : route? (line "") ≡ nothing
near-miss-bare-api = refl

near-miss-unknown : route? (line "delete-account") ≡ nothing
near-miss-unknown = refl

--------------------------------------------------------------------------------
-- 11. The authentication flow over the wire: signup, login, logout
--
-- `tests/auth_flow.rs` drives the three auth endpoints over the local Rocket
-- client against a database *file*, and checks every answer against a model
-- of the spec's `Step` constructors.  The wire half of that pipeline is
-- settled elsewhere: the signup and login bodies are
-- `unlines-crlf (username ∷ passwd ∷ [])` and decode to `register` and
-- `authenticate` (`wd-signup`, `wd-login`), the logout body is the one token
-- line and decodes to `revoke-token` (`wd-logout`), and the authenticated
-- read that observes a session is `wd-private-timeline` (section 10).  This
-- section states what the *flow* adds on top of those single-step equations,
-- in the shape the properties drive it:
--
--   * a `signup-failed` or a `login-failed` step leaves the world untouched,
--     so the rest of the sequence runs on the world it started with
--     (`wf-signup-failed-inert`, `wf-login-failed-inert`,
--     `wf-login-wrong-inert`) — the `failed-create-account`, `failed-login-1`
--     and `failed-login-2` constructors, observed over a sequence;
--   * every stored session id is below the counter (`wf-fresh`), and every
--     step of the flow keeps that true (`wf-fresh-register`,
--     `wf-fresh-auth`, `wf-fresh-revoke`) — so the id a `login` issues was
--     unused before the step (`wf-login-issues-unused`, `login`'s
--     `session-at before sid ≡ unused` premise) and the id it hands out
--     next stays unused (`wf-login-next-unused`), the reason a second login
--     for the same user gets a different id;
--   * `logout` invalidates the id for good: `wf-logout-post` states the
--     flip as the post-state of `t-step` (`wf-revoke-sess-flag`), the
--     session is no longer valid (`wf-logout-invalidates`), and every later
--     command carrying the id answers `expired` (`wf-read-after-logout`,
--     `wf-revoke-twice`) — `logout` plus `failed-access`;
--   * an account record survives the whole sequence: what `create-account`
--     stores is what `accs-lookup` answers for the name afterwards
--     (`wf-created-persists`, `wf-accs-persist`), and a duplicate signup
--     changes no name's answer (`wf-duplicate-inert-accs`) — 11.5, the
--     invariants `tests/step.rs`'s account properties check.
--
-- The session id a later step carries is the one this flow issued, and no
-- other step of the flow touches a session row it does not name: `login`
-- appends one fresh row and leaves the others alone (`t-login-success`),
-- `create-account` touches accounts only (`t-register-fresh`), and a command
-- whose session is invalid answers `expired` without changing the world
-- (`t-access-inert`).  Composed with the lemmas below, that is the
-- "a revoked id stays invalid for the rest of the flow" clause the property
-- checks.  Every lemma here is postulate-free.
--------------------------------------------------------------------------------

-- 11.1 The flow as a sequence

-- The three steps of the flow.  The authenticated read is the observer, not a
-- step: it changes nothing whatever it answers (`t-access-inert` for an
-- invalid session, `t-read-*` for a valid one).
data WFAuth : Set where
  wfa-signup : String → String → WFAuth
  wfa-login  : String → String → WFAuth
  wfa-logout : Nat → WFAuth

-- The command each step is: the `from-input` image of the endpoint's action.
wfa-command : WFAuth → TCommand
wfa-command (wfa-signup u pw) = tc-register u pw
wfa-command (wfa-login u pw)  = tc-auth u pw
wfa-command (wfa-logout sid)  = tc-revoke sid

-- The flow as a sequence: the store it leaves, and the answers it gave.
wf-seq : TStore → List WFAuth → TStore × List TResult
wf-seq S []         = (S , [])
wf-seq S (a ∷ cs) with t-step S (wfa-command a)
... | (S′ , r) with wf-seq S′ cs
...   | (S″ , rs) = (S″ , r ∷ rs)

-- The session ids in the store, in row order.
wf-sess-ids : TStore → List Nat
wf-sess-ids S = map proj₁ (ts-sess S)

-- `suc n ≢ n`: the counter moves past every id it has handed out.  Used
-- where a step would have to put `suc (ts-nsid S)` into the session list
-- whose head is `ts-nsid S` itself.
wf-suc≢ : ∀ {n : Nat} → suc n ≢ n
wf-suc≢ {n} eq = <-irrefl refl (subst (λ z → n < z) eq (n<1+n n))

-- 11.2 A failed step leaves the world untouched
--
-- The `failed-*` constructors of the spec state `Step before cmd before
-- result` — the same world on both sides.  Stated over the sequence, the
-- store the rest of the flow starts from is the one the failed step saw.

wf-signup-failed-inert :
  ∀ S cs u pw c →
  accs-lookup (ts-accs S) u ≡ just c →
  proj₁ (wf-seq S (wfa-signup u pw ∷ cs)) ≡ proj₁ (wf-seq S cs)
wf-signup-failed-inert S cs u pw c h
  with accs-lookup (ts-accs S) u | h
... | just cc | refl = refl

wf-login-failed-inert :
  ∀ S cs u pw →
  accs-lookup (ts-accs S) u ≡ nothing →
  proj₁ (wf-seq S (wfa-login u pw ∷ cs)) ≡ proj₁ (wf-seq S cs)
wf-login-failed-inert S cs u pw h
  with accs-lookup (ts-accs S) u | h
... | nothing | refl = refl

wf-login-wrong-inert :
  ∀ S cs u pw stored vis np →
  accs-lookup (ts-accs S) u ≡ just (stored , vis) →
  (stored ≟ₛ pw) ≡ no np →
  proj₁ (wf-seq S (wfa-login u pw ∷ cs)) ≡ proj₁ (wf-seq S cs)
wf-login-wrong-inert S cs u pw stored vis np h h'
  with accs-lookup (ts-accs S) u | h
... | just (st , vi) | refl
  with st ≟ₛ pw | h'
... | no _ | refl = refl

-- 11.3 The issued session id is fresh
--
-- The property checks, after every step that issues, that the id it issued
-- was not in the store before the step.  The invariant that makes that
-- check hold — and that keeps a second login issuing a different id — is
-- that every stored session id is below the counter: `login` issues
-- `ts-nsid S` and moves the counter to `suc (ts-nsid S)`, and no other step
-- hands an id out.  The three preservation lemmas say every step of the
-- flow keeps the invariant, so it holds for every store the flow visits.

wf-fresh : TStore → Set
wf-fresh S = ∀ {sid} → sid ∈ wf-sess-ids S → sid < ts-nsid S

-- Membership in a list is the head or the tail: the case split the
-- preservation needs when the head id is a variable.
wf-∈-cons : ∀ {x y : Nat} {xs : List Nat} →
  x ∈ y ∷ xs → (x ≡ y) ⊎ (x ∈ xs)
wf-∈-cons {x} {y} {xs} (here {xs}) = inj₁ refl
wf-∈-cons {x} {y} {xs} (there m) = inj₂ m

-- The head-or-tail split as an eliminator: to prove `P` from a membership
-- in `y ∷ xs`, prove it from the head equation and from the tail membership.
wf-∈-elim : ∀ {x y : Nat} {xs : List Nat} {P : Set} →
  (x ≡ y → P) → (x ∈ xs → P) → x ∈ y ∷ xs → P
wf-∈-elim {x} {y} {xs} {P} h t m∈
  with wf-∈-cons m∈
... | inj₁ p = h p
... | inj₂ m = t m

-- `create-account` touches accounts only, so the session ids and the
-- counter are the ones the step saw.
wf-fresh-register :
  ∀ S u pw → wf-fresh S → wf-fresh (proj₁ (t-step S (tc-register u pw)))
wf-fresh-register S u pw hf
  with accs-lookup (ts-accs S) u
... | just _ = hf
... | nothing = hf

-- The success branch's store, stated directly: the appended row
-- `(ts-nsid S , u , false)` is below the counter the step moves to, and the
-- older rows are below the old counter, hence below the new one.
wf-auth-succ :
  ∀ S u (hf : wf-fresh S) →
  ∀ {sid} → sid ∈ wf-sess-ids
    (tstore (ts-accs S) (ts-posts S)
      ((ts-nsid S , u , false) ∷ ts-sess S)
      (ts-fols S) (ts-tls S) (ts-npid S) (suc (ts-nsid S))) →
  sid < suc (ts-nsid S)
wf-auth-succ S u hf {sid} m∈ = wf-∈-elim
  (λ p → subst (λ z → z < suc (ts-nsid S)) (sym p) (n<1+n (ts-nsid S)))
  (λ m → <-trans (hf m) (n<1+n (ts-nsid S)))
  m∈

-- `login` keeps it: a failed attempt changes nothing, and the success
-- branch appends the row `(ts-nsid S , u , false)` — below the counter it
-- moves to — and leaves the older rows below the old counter, hence below
-- the new one.
wf-fresh-auth :
  ∀ S u pw → wf-fresh S → wf-fresh (proj₁ (t-step S (tc-auth u pw)))
wf-fresh-auth S u pw hf
  with accs-lookup (ts-accs S) u
... | nothing = hf
... | just (st , vi)
  with st ≟ₛ pw
... | no _ = hf
... | yes _ = wf-auth-succ S u hf

-- `logout` keeps the ids of the rows (it flips flags only), so the
-- invariant survives it too.
wf-revoke-sess-ids :
  ∀ (rows : List (Nat × String × Bool)) (sid : Nat) →
  map proj₁ (t-revoke-sess rows sid) ≡ map proj₁ rows
wf-revoke-sess-ids [] sid = refl
wf-revoke-sess-ids ((s , u , r) ∷ es) sid
  with s ≟ₙ sid | wf-revoke-sess-ids es sid
... | yes _ | ih = cong (s ∷_) ih
... | no  _ | ih = cong (s ∷_) ih

-- The post-state of a `logout` with a valid session, stated directly: the
-- ids of the rows are the ones they were (`wf-revoke-sess-ids`), so the
-- invariant carries over row for row.
wf-revoke-fresh :
  ∀ S sid (hf : wf-fresh S) →
  ∀ {sid'} → sid' ∈ wf-sess-ids
    (tstore (ts-accs S) (ts-posts S) (t-revoke-sess (ts-sess S) sid)
      (ts-fols S) (ts-tls S) (ts-npid S) (ts-nsid S)) →
  sid' < ts-nsid S
wf-revoke-fresh S sid hf {sid'} m∈ =
  hf (subst (λ xs → sid' ∈ xs) (wf-revoke-sess-ids (ts-sess S) sid) m∈)

wf-fresh-revoke :
  ∀ S sid → wf-fresh S → wf-fresh (proj₁ (t-step S (tc-revoke sid)))
wf-fresh-revoke S sid hf
  with t-valid? S sid
... | nothing = hf
... | just _ = wf-revoke-fresh S sid hf

-- `login`'s premise `session-at before sid ≡ unused`: the success branch
-- of `t-step` issues `ts-nsid S`, and the invariant says every stored id is
-- below the counter, so the issued id was unused before the step.  This is
-- the check the property runs after every step that issues.
wf-login-issues-unused :
  ∀ S → wf-fresh S → ts-nsid S ∉ wf-sess-ids S
wf-login-issues-unused S hf m∈ = <-irrefl refl (hf m∈)

-- The success branch's store, stated directly: the id `suc (ts-nsid S)` is
-- neither the appended row's (`wf-suc≢`) nor below the old counter's
-- invariant (`wf-fresh`).
wf-next-unused :
  ∀ S u (hf : wf-fresh S) →
  ¬ (suc (ts-nsid S) ∈ wf-sess-ids
     (tstore (ts-accs S) (ts-posts S)
       ((ts-nsid S , u , false) ∷ ts-sess S)
       (ts-fols S) (ts-tls S) (ts-npid S) (suc (ts-nsid S))))
wf-next-unused S u hf m∈ = wf-∈-elim
  (λ p → wf-suc≢ p)
  (λ m → <-irrefl refl (<-trans (hf m) (n<1+n (ts-nsid S))))
  m∈

-- The step keeps the premise true for the *next* id: after a successful
-- login the id `suc (ts-nsid S)` — the one the counter hands out next — is
-- still unused, so a second login for the same user issues a different
-- session.
wf-login-next-unused :
  ∀ S u pw vis →
  accs-lookup (ts-accs S) u ≡ just (pw , vis) →
  (pw ≟ₛ pw) ≡ yes refl →
  wf-fresh S →
  ¬ (suc (ts-nsid S) ∈ wf-sess-ids (proj₁ (t-step S (tc-auth u pw))))
wf-login-next-unused S u pw vis h h' hf
  with accs-lookup (ts-accs S) u | h
... | just (st , vi) | refl
  with st ≟ₛ pw | h'
... | yes _ | refl = wf-next-unused S u hf


-- 11.4 `logout` invalidates the session for good
--
-- `logout` keeps the row and flips its flag (`t-logout`), so the session is
-- `revoked` afterwards, `can-have-valid-session` (`spec/Twitter.agda:263`)
-- has no case for it, and every later command carrying the id answers
-- `expired` (`failed-access`).
--
-- The session id is a variable here, and `sid ≟ₙ sid` is stuck for one, so
-- the lemmas take that decision as a hypothesis — the same shape as the
-- `(stored ≟ₛ pw) ≡ yes refl` premise of `t-login-success`.
-- `wf-logout-post` states the flip as the post-state of `t-step`: a valid
-- session `(sid , u , false)` at the head of the session list, logged out
-- with its own id, leaves the store `wf-revoked-store` — the row kept and
-- flipped (`wf-revoke-sess-flag`), the rest run through the same flip — and
-- answers `success`.  The invalidity lemmas below consume that post-state:
-- the session is no longer valid (`wf-logout-invalidates`), and every later
-- command carrying the id answers `expired` (`wf-read-after-logout`,
-- `wf-revoke-twice`).

-- The flip `logout` performs on the row with the given id: that row is kept
-- and revoked, every other row keeps its flag.
wf-revoke-sess-flag :
  ∀ (rest : List (Nat × String × Bool)) (sid : Nat) (u : String) →
  (sid ≟ₙ sid) ≡ yes refl →
  t-revoke-sess ((sid , u , false) ∷ rest) sid ≡
  (sid , u , true) ∷ t-revoke-sess rest sid
wf-revoke-sess-flag rest sid u hsid
  with sid ≟ₙ sid | hsid
... | yes _ | refl = refl

-- The store after a `logout` of the session with id `sid`, for the user `u`
-- whose row `(sid , u , false)` is at the head of the session list: the row
-- is kept and its flag flipped, the rest run the same flip and keep their
-- ids, and every other field of the store is kept.  This is exactly the
-- post-state `wf-logout-post` states for `t-step`.
wf-revoked-store : TStore → Nat → String → List (Nat × String × Bool) → TStore
wf-revoked-store S sid u rest =
  tstore (ts-accs S) (ts-posts S) ((sid , u , true) ∷ t-revoke-sess rest sid)
    (ts-fols S) (ts-tls S) (ts-npid S) (ts-nsid S)

-- The flip as the post-state of `t-step`: a valid session at the head of
-- the session list, logged out with its own id, leaves `wf-revoked-store`
-- and answers `success`.
wf-logout-post :
  ∀ S rest sid u vis →
  ts-sess S ≡ (sid , u , false) ∷ rest →
  (sid ≟ₙ sid) ≡ yes refl →
  t-valid? S sid ≡ just (u , vis) →
  t-step S (tc-revoke sid) ≡ (wf-revoked-store S sid u rest , tr-success)
wf-logout-post S rest sid u vis hsess hsid hvalid =
  trans (t-logout S sid u vis hvalid)
        (cong (λ ss → (tstore (ts-accs S) (ts-posts S) ss
                         (ts-fols S) (ts-tls S) (ts-npid S) (ts-nsid S)
                       , tr-success))
              (trans (cong (λ s → t-revoke-sess s sid) hsess)
                     (wf-revoke-sess-flag rest sid u hsid)))

-- A session whose row is `revoked` is not valid, whatever else the store
-- holds: `t-valid?` answers `nothing` for it, which is the premise
-- `t-access-inert` takes for `failed-access`.
wf-revoked-not-valid :
  ∀ S rest sid u →
  (sid ≟ₙ sid) ≡ yes refl →
  t-valid? (tstore (ts-accs S) (ts-posts S)
    ((sid , u , true) ∷ t-revoke-sess rest sid)
    (ts-fols S) (ts-tls S) (ts-npid S) (ts-nsid S)) sid ≡ nothing
wf-revoked-not-valid S rest sid u hsid
  with sid ≟ₙ sid | hsid
... | yes _ | refl = refl

-- The same fact for the store the flow leaves after the logout.
wf-logout-invalidates :
  ∀ S sid u rest →
  (sid ≟ₙ sid) ≡ yes refl →
  t-valid? (wf-revoked-store S sid u rest) sid ≡ nothing
wf-logout-invalidates S sid u rest hsid = wf-revoked-not-valid S rest sid u hsid

-- The authenticated read that observes the session: after the logout of a
-- valid session it answers `expired` and the world is untouched.
wf-read-after-logout :
  ∀ S rest sid u vis n →
  ts-sess S ≡ (sid , u , false) ∷ rest →
  (sid ≟ₙ sid) ≡ yes refl →
  t-valid? S sid ≡ just (u , vis) →
  t-step (proj₁ (t-step S (tc-revoke sid))) (tc-personal sid n) ≡
  (proj₁ (t-step S (tc-revoke sid)) , tr-expired)
wf-read-after-logout S rest sid u vis n hsess hsid hvalid =
  trans (cong (λ s → t-step (proj₁ s) (tc-personal sid n))
              (wf-logout-post S rest sid u vis hsess hsid hvalid))
        (trans (t-access-inert (wf-revoked-store S sid u rest)
                               (tc-personal sid n) sid refl
                               (wf-logout-invalidates S sid u rest hsid))
               (cong (λ s → (s , tr-expired))
                     (sym (cong proj₁
                       (wf-logout-post S rest sid u vis hsess hsid hvalid)))))

-- Logging out twice is the same `failed-access`: the second logout carries
-- the id the first one revoked.
wf-revoke-twice :
  ∀ S rest sid u vis →
  ts-sess S ≡ (sid , u , false) ∷ rest →
  (sid ≟ₙ sid) ≡ yes refl →
  t-valid? S sid ≡ just (u , vis) →
  t-step (proj₁ (t-step S (tc-revoke sid))) (tc-revoke sid) ≡
  (proj₁ (t-step S (tc-revoke sid)) , tr-expired)
wf-revoke-twice S rest sid u vis hsess hsid hvalid =
  trans (cong (λ s → t-step (proj₁ s) (tc-revoke sid))
              (wf-logout-post S rest sid u vis hsess hsid hvalid))
        (trans (t-access-inert (wf-revoked-store S sid u rest)
                               (tc-revoke sid) sid refl
                               (wf-logout-invalidates S sid u rest hsid))
               (cong (λ s → (s , tr-expired))
                     (sym (cong proj₁
                       (wf-logout-post S rest sid u vis hsess hsid hvalid)))))

-- 11.5 Account creation and lookup invariants
--
-- The account-lookup invariants `tests/step.rs`'s `prop_account_persistence`
-- checks after every step of the auth sequence: the record `create-account`
-- stores is what `accs-lookup` answers for the name for the rest of the flow,
-- an account is never lost or altered by a later step, and a duplicate
-- signup changes no name's answer.  The single-step shapes are §8.6's
-- `t-create-account-frame` and `t-register-duplicate-inert`.

-- The account just created under its own name: the head row of the store
-- `create-account` leaves answers to the registered name — the schema's
-- primary key decides the self-equality `u ≟ₛ u`, whose `no` branch
-- reflexivity rules out (`t-create-account-frame`'s head clause, factored
-- out).
wf-accs-head-self :
  ∀ (c : String × Visibility)
    (xs : List (String × (String × Visibility))) (u : String) →
  accs-lookup ((u , c) ∷ xs) u ≡ just c
wf-accs-head-self c xs u
  with u ≟ₛ u
... | yes _ = refl
... | no ne = ⊥-elim (ne refl)

-- The signup step of the persistence induction, for a signup of a *different*
-- name: the lookup decides duplicate or fresh; the fresh row is prepended and
-- `t-accs-lookup-cons-no` keeps the account.  The tail of the sequence is the
-- induction hypothesis `ih`, passed as a premise so the induction stays
-- structural.
wf-signup-diff-persist :
  ∀ cs S u₀ pw₀ u c →
  u₀ ≢ u →
  accs-lookup (ts-accs S) u ≡ just c →
  (∀ S′ u′ c′ →
     accs-lookup (ts-accs S′) u′ ≡ just c′ →
     accs-lookup (ts-accs (proj₁ (wf-seq S′ cs))) u′ ≡ just c′) →
  accs-lookup (ts-accs (proj₁ (wf-seq S (wfa-signup u₀ pw₀ ∷ cs)))) u ≡
  just c
wf-signup-diff-persist cs S u₀ pw₀ u c ne h ih
  with accs-lookup (ts-accs S) u₀
... | just _ = ih S u c h
... | nothing = ih (tstore ((u₀ , (pw₀ , everyone)) ∷ ts-accs S) (ts-posts S) (ts-sess S) (ts-fols S) (ts-tls S) (ts-npid S) (ts-nsid S)) u c (trans (t-accs-lookup-cons-no (pw₀ , everyone) (ts-accs S) u₀ u ne) h)

-- An account survives the whole flow: `accs-lookup` answers the same record
-- for it after every sequence of signup, login and logout.  Each case splits
-- on the head step's own decision — `accs-lookup (ts-accs S) u₀` for signup
-- and login, `t-valid? S sid` for logout — which refines the step and leaves
-- the tail of the sequence to the induction.  A fresh signup of the
-- invariant's own name is contradictory: transporting the account equation
-- along `u₀ ≡ u` and co-driving it with the lookup leaves no `nothing`
-- branch (`failed-create-account`'s premise).
wf-accs-persist :
  ∀ cs S u c →
  accs-lookup (ts-accs S) u ≡ just c →
  accs-lookup (ts-accs (proj₁ (wf-seq S cs))) u ≡ just c
wf-accs-persist [] S u c h = h
wf-accs-persist (wfa-signup u₀ pw₀ ∷ cs) S u c h
  with u₀ ≟ₛ u
... | no ne = wf-signup-diff-persist cs S u₀ pw₀ u c ne h (wf-accs-persist cs)
... | yes eq
  with accs-lookup (ts-accs S) u₀ | subst (λ w → accs-lookup (ts-accs S) w ≡ just c) (sym eq) h
... | just _ | refl = wf-accs-persist cs S u c h
wf-accs-persist (wfa-login u₀ pw₀ ∷ cs) S u c h
  with accs-lookup (ts-accs S) u₀
... | nothing = wf-accs-persist cs S u c h
... | just (st , vi)
  with st ≟ₛ pw₀
... | no _ = wf-accs-persist cs S u c h
... | yes _ = wf-accs-persist cs (tstore (ts-accs S) (ts-posts S) ((ts-nsid S , u₀ , false) ∷ ts-sess S) (ts-fols S) (ts-tls S) (ts-npid S) (suc (ts-nsid S))) u c h
wf-accs-persist (wfa-logout sid₀ ∷ cs) S u c h
  with t-valid? S sid₀
... | nothing = wf-accs-persist cs S u c h
... | just _ = wf-accs-persist cs (tstore (ts-accs S) (ts-posts S) (t-revoke-sess (ts-sess S) sid₀) (ts-fols S) (ts-tls S) (ts-npid S) (ts-nsid S)) u c h

-- The record a fresh signup stores is what `accs-lookup` answers for the
-- name for the rest of the flow: `create-account`'s row `(u , (pw ,
-- everyone))` is the head the self-decision finds (`wf-accs-head-self`), and
-- `wf-accs-persist` carries it through the rest of the sequence.
wf-created-persists :
  ∀ cs S u pw →
  accs-lookup (ts-accs S) u ≡ nothing →
  accs-lookup (ts-accs (proj₁ (wf-seq S (wfa-signup u pw ∷ cs)))) u ≡
  just (pw , everyone)
wf-created-persists cs S u pw h₀
  with accs-lookup (ts-accs S) u | h₀
... | nothing | refl = wf-accs-persist cs (tstore ((u , (pw , everyone)) ∷ ts-accs S) (ts-posts S) (ts-sess S) (ts-fols S) (ts-tls S) (ts-npid S) (ts-nsid S)) u (pw , everyone) (wf-accs-head-self (pw , everyone) (ts-accs S) u)

-- A duplicate signup changes no name's answer over the whole sequence: the
-- head step leaves the world untouched (`wf-signup-failed-inert`), so the
-- answers after `dup ∷ cs` are the answers after `cs` — the tail runs on the
-- same account table.
wf-duplicate-inert-accs :
  ∀ cs S u pw c u′ →
  accs-lookup (ts-accs S) u ≡ just c →
  accs-lookup (ts-accs (proj₁ (wf-seq S (wfa-signup u pw ∷ cs)))) u′ ≡
  accs-lookup (ts-accs (proj₁ (wf-seq S cs))) u′
wf-duplicate-inert-accs cs S u pw c u′ h
  rewrite wf-signup-failed-inert S cs u pw c h = refl

-- The world invariant `only-valid-sessions` (spec `World` record, :84) at
-- the store level: every `active` session is owned by a name `account-at`
-- answers for.  The flow keeps it at every step — `create-account` only adds
-- accounts (`wf-signup-valid-sessions`), `login` only issues a session to an
-- account (`wf-login-valid-sessions`), `logout` only flips a flag
-- (`wf-logout-valid-sessions`) — and the induction carries it through the
-- whole sequence (`wf-valid-sessions-flow`).  ↔ the session-owner check of
-- `prop_account_persistence`.
wf-valid-sessions : TStore → Set
wf-valid-sessions S =
  ∀ {sid u} → t-session-at S sid ≡ active u → ∃[ acc ] t-account-at S u ≡ just acc

-- `active` and `revoked`/`unused` are distinct constructors.
wf-active≢revoked : ∀ {u : String} → active u ≢ revoked
wf-active≢revoked ()

wf-active≢unused : ∀ {u : String} → active u ≢ unused
wf-active≢unused ()

-- `create-account` keeps the invariant: a fresh signup only adds an account,
-- so every session that was active still is and still has an account — for
-- the registered name itself the new row is the answer (`wf-accs-head-self`,
-- transported along the name equation), for every other name the head row
-- keeps the tail's answer (`t-accs-lookup-cons-no`).  The clause form
-- introduces the session and its owner directly (`wf-valid-sessions`
-- unfolds to a `∀`), so each branch drives one decision.
wf-signup-new :
  ∀ S u pw →
  wf-valid-sessions S →
  wf-valid-sessions
    (tstore ((u , (pw , everyone)) ∷ ts-accs S) (ts-posts S) (ts-sess S)
            (ts-fols S) (ts-tls S) (ts-npid S) (ts-nsid S))
wf-signup-new S u pw hvs {sid} {u′} hsess
  with u′ ≟ₛ u
... | yes eq =
  (pw , everyone)
  , subst (λ w → accs-lookup ((u , (pw , everyone)) ∷ ts-accs S) w
             ≡ just (pw , everyone))
          (sym eq)
          (wf-accs-head-self (pw , everyone) (ts-accs S) u)
... | no ne =
  let (acc , hacc) = hvs hsess
  in (acc , trans (t-accs-lookup-cons-no (pw , everyone) (ts-accs S) u u′
           (λ p → ne (sym p)))
        hacc)

wf-signup-valid-sessions :
  ∀ S u pw →
  wf-valid-sessions S →
  wf-valid-sessions (proj₁ (t-step S (tc-register u pw)))
wf-signup-valid-sessions S u pw hvs
  with accs-lookup (ts-accs S) u
... | just _ = hvs
... | nothing = wf-signup-new S u pw hvs

-- `login` keeps the invariant.  The step equations are stated with the
-- account equation as a premise (the §8.6 idiom); the equation-free form is
-- recovered by inspecting the lookup (`wf-inspect` — the scrutinee does not
-- refine the goal), and the invariant is transported through `subst`.
wf-inspect : ∀ {a} {A : Set a} (x : A) → ∃[ y ] (y ≡ x)
wf-inspect x = x , refl

tstep-no :
  ∀ S u pw → accs-lookup (ts-accs S) u ≡ nothing →
  t-step S (tc-auth u pw) ≡ (S , tr-login-failed)
tstep-no S u pw h
  with accs-lookup (ts-accs S) u | h
... | nothing | refl = refl

tstep-failed :
  ∀ S u pw st vis → accs-lookup (ts-accs S) u ≡ just (st , vis) → st ≢ pw →
  t-step S (tc-auth u pw) ≡ (S , tr-login-failed)
tstep-failed S u pw st vis h hne
  with accs-lookup (ts-accs S) u | h
... | just (st′ , vis′) | refl
  with st′ ≟ₛ pw
... | yes p = ⊥-elim (hne p)
... | no _ = refl

tstep-succ :
  ∀ S u pw st vis → accs-lookup (ts-accs S) u ≡ just (st , vis) → st ≡ pw →
  t-step S (tc-auth u pw) ≡
  (tstore (ts-accs S) (ts-posts S)
          ((ts-nsid S , u , false) ∷ ts-sess S)
          (ts-fols S) (ts-tls S) (ts-npid S) (suc (ts-nsid S))
  , tr-issued-session (ts-nsid S))
tstep-succ S u pw st vis h heq
  with accs-lookup (ts-accs S) u | h
... | just (st′ , vis′) | refl
  with st′ ≟ₛ pw
... | yes _ = refl
... | no np = ⊥-elim (np heq)

-- The success store keeps the invariant: the new row is `active u` for the
-- account's owner `u`, and the account table is untouched, so the account
-- equation `h` is the answer.  Every other session is the one it was (the
-- head decision `ts-nsid S ≟ₙ sid` is driven, and then `t-session-at` of
-- the new store is `t-session-at` of the old one).
wf-login-succ-eq :
  ∀ S u st vis →
  accs-lookup (ts-accs S) u ≡ just (st , vis) →
  wf-valid-sessions S →
  wf-valid-sessions
    (tstore (ts-accs S) (ts-posts S)
            ((ts-nsid S , u , false) ∷ ts-sess S)
            (ts-fols S) (ts-tls S) (ts-npid S) (suc (ts-nsid S)))
wf-login-succ-eq S u st vis h hvs {sid} {u′} hsess
  with ts-nsid S ≟ₙ sid
... | no _ = hvs hsess
... | yes _
  with hsess
... | refl = (st , vis) , h

wf-login-just :
  ∀ S u pw st vis →
  accs-lookup (ts-accs S) u ≡ just (st , vis) →
  wf-valid-sessions S →
  wf-valid-sessions (proj₁ (t-step S (tc-auth u pw)))
wf-login-just S u pw st vis h hvs
  with st ≟ₛ pw
... | no np =
  subst (λ p → wf-valid-sessions (proj₁ p))
        (sym (tstep-failed S u pw st vis h np)) hvs
... | yes p =
  subst (λ p → wf-valid-sessions (proj₁ p))
        (sym (tstep-succ S u pw st vis h p))
        (wf-login-succ-eq S u st vis h hvs)

wf-login-valid-sessions :
  ∀ S u pw →
  wf-valid-sessions S →
  wf-valid-sessions (proj₁ (t-step S (tc-auth u pw)))
wf-login-valid-sessions S u pw hvs
  with wf-inspect (accs-lookup (ts-accs S) u)
... | (nothing , eq) =
  subst (λ p → wf-valid-sessions (proj₁ p))
        (sym (tstep-no S u pw (sym eq))) hvs
... | (just (st , vis) , eq) =
  wf-login-just S u pw st vis (sym eq) hvs

-- The flip `logout` performs, read off the looked-up row: the row with the
-- revoked id answers `just (u , true)` when it was there, `nothing` when it
-- was not.
wf-revoke-flag : Maybe (String × Bool) → Maybe (String × Bool)
wf-revoke-flag nothing        = nothing
wf-revoke-flag (just (u , _)) = just (u , true)

-- `sess-lookup` on a cons head, one stage at a time: the decision the head
-- row's own key makes sits directly under the cons, so a single `with`
-- drives it.  Chaining these lemmas keeps every refinement stage explicit —
-- a `t-revoke-sess` reduction exposes the tail's decision only after the
-- head's own has been driven, which no single `with` pass can catch.
wf-sess-lookup-cons-yes :
  ∀ (s k : Nat) (u : String) (r : Bool)
    (xs : List (Nat × String × Bool)) →
  s ≡ k → sess-lookup ((s , u , r) ∷ xs) k ≡ just (u , r)
wf-sess-lookup-cons-yes s k u r xs eq
  with s ≟ₙ k
... | yes _ = refl
... | no ne = ⊥-elim (ne eq)

wf-sess-lookup-cons-no :
  ∀ (s k : Nat) (u : String) (r : Bool)
    (xs : List (Nat × String × Bool)) →
  s ≢ k → sess-lookup ((s , u , r) ∷ xs) k ≡ sess-lookup xs k
wf-sess-lookup-cons-no s k u r xs ne
  with s ≟ₙ k
... | yes eq = ⊥-elim (ne eq)
... | no _ = refl

-- The flip read off the looked-up row: the head row's equation chains the
-- two single-stage lemmas above (the `no` branch falls through to the tail,
-- the `yes` branch flips the head's own flag).
wf-revoke-sess-lookup :
  ∀ (es : List (Nat × String × Bool)) (sid : Nat) →
  sess-lookup (t-revoke-sess es sid) sid ≡ wf-revoke-flag (sess-lookup es sid)
wf-revoke-sess-lookup [] sid = refl
wf-revoke-sess-lookup ((s , u , r) ∷ es) sid
  with s ≟ₙ sid
... | no ne =
  trans (wf-sess-lookup-cons-no s sid u r (t-revoke-sess es sid) ne)
        (wf-revoke-sess-lookup es sid)
... | yes pe =
  wf-sess-lookup-cons-yes s sid u true (t-revoke-sess es sid) pe

-- The flip changes the answer of every id but its own.  The head's equation
-- `s ≡ sid` and the side condition `sid₀ ≢ sid` give `s ≢ sid₀`, so both
-- lookups fall through to the tail (helper-chained); the remaining branch
-- drives the head's own decision against `sid₀`.
wf-revoke-sess-lookup-other :
  ∀ (es : List (Nat × String × Bool)) (sid sid₀ : Nat) →
  sid₀ ≢ sid →
  sess-lookup (t-revoke-sess es sid) sid₀ ≡ sess-lookup es sid₀
wf-revoke-sess-lookup-other [] sid sid₀ ne = refl
wf-revoke-sess-lookup-other ((s , u , r) ∷ es) sid sid₀ ne
  with s ≟ₙ sid
... | yes ps =
  trans (wf-sess-lookup-cons-no s sid₀ u true (t-revoke-sess es sid)
          (λ p → ne (trans (sym p) ps)))
    (trans (wf-revoke-sess-lookup-other es sid sid₀ ne)
       (sym (wf-sess-lookup-cons-no s sid₀ u r es
             (λ p → ne (trans (sym p) ps)))))
... | no _
  with s ≟ₙ sid₀
... | yes pe = refl
... | no ne' = wf-revoke-sess-lookup-other es sid sid₀ ne

wf-status : Maybe (String × Bool) → SessionStatus
wf-status nothing           = unused
wf-status (just (u , false)) = active u
wf-status (just (u , true))  = revoked

-- `t-session-at` reads off the looked-up row: driving the lookup refines both
-- sides to the same constructor.
wf-t-session-at :
  ∀ S sid →
  t-session-at S sid ≡ wf-status (sess-lookup (ts-sess S) sid)
wf-t-session-at S sid
  with sess-lookup (ts-sess S) sid
... | nothing = refl
... | just (u , false) = refl
... | just (u , true) = refl

-- The revoked id's own answer, read off the flip: `revoked` or `unused`,
-- never `active`.
wf-revoke-kills-eq :
  ∀ S sid →
  t-session-at (tstore (ts-accs S) (ts-posts S)
    (t-revoke-sess (ts-sess S) sid)
    (ts-fols S) (ts-tls S) (ts-npid S) (ts-nsid S)) sid ≡
  wf-status (wf-revoke-flag (sess-lookup (ts-sess S) sid))
wf-revoke-kills-eq S sid =
  trans (wf-t-session-at
    (tstore (ts-accs S) (ts-posts S)
      (t-revoke-sess (ts-sess S) sid)
      (ts-fols S) (ts-tls S) (ts-npid S) (ts-nsid S)) sid)
  (cong wf-status (wf-revoke-sess-lookup (ts-sess S) sid))

wf-revoke-kills :
  ∀ S sid {u : String} →
  wf-status (wf-revoke-flag (sess-lookup (ts-sess S) sid)) ≡ active u → ⊥
wf-revoke-kills S sid {u} h
  with sess-lookup (ts-sess S) sid
... | just (u₁ , _) = ⊥-elim (wf-active≢revoked (sym h))
... | nothing = ⊥-elim (wf-active≢unused (sym h))

-- The flip changes the session answer of every id but its own.
wf-revoke-sess-session-at-no :
  ∀ S sid sid₀ →
  sid₀ ≢ sid →
  t-session-at (tstore (ts-accs S) (ts-posts S)
    (t-revoke-sess (ts-sess S) sid)
    (ts-fols S) (ts-tls S) (ts-npid S) (ts-nsid S)) sid₀ ≡
  t-session-at S sid₀
wf-revoke-sess-session-at-no S sid sid₀ ne =
  trans (wf-t-session-at
    (tstore (ts-accs S) (ts-posts S)
      (t-revoke-sess (ts-sess S) sid)
      (ts-fols S) (ts-tls S) (ts-npid S) (ts-nsid S)) sid₀)
  (trans (cong wf-status
    (wf-revoke-sess-lookup-other (ts-sess S) sid sid₀ ne))
  (sym (wf-t-session-at S sid₀)))

-- The flip keeps the invariant: a session other than the revoked one is the
-- one it was (`wf-revoke-sess-session-at-no`), and the revoked id itself
-- answers `revoked` or `unused` after the flip — never `active`, so the
-- session equation is contradictory (`wf-revoke-kills`, fed by the session
-- equation transported along `sid₀ ≡ sid`).
wf-revoke-preserves :
  ∀ S sid →
  wf-valid-sessions S →
  wf-valid-sessions
    (tstore (ts-accs S) (ts-posts S)
            (t-revoke-sess (ts-sess S) sid)
            (ts-fols S) (ts-tls S) (ts-npid S) (ts-nsid S))
wf-revoke-preserves S sid hvs {sid₀} {u₀} hsess
  with sid₀ ≟ₙ sid
... | yes p =
  ⊥-elim (wf-revoke-kills S sid
    (trans (sym (wf-revoke-kills-eq S sid))
      (subst (λ w → t-session-at
        (tstore (ts-accs S) (ts-posts S)
          (t-revoke-sess (ts-sess S) sid)
          (ts-fols S) (ts-tls S) (ts-npid S) (ts-nsid S)) w
        ≡ active u₀)
        p hsess)))
... | no ne =
  hvs (trans (sym (wf-revoke-sess-session-at-no S sid sid₀ ne)) hsess)

-- `logout` keeps the invariant: an unused or revoked id is `failed-access`
-- (the world untouched), and a valid session's flip keeps every other
-- session's answer and revokes the logged-out one.
wf-logout-valid-sessions :
  ∀ S sid →
  wf-valid-sessions S →
  wf-valid-sessions (proj₁ (t-step S (tc-revoke sid)))
wf-logout-valid-sessions S sid hvs
  with t-valid? S sid
... | nothing = hvs
... | just _ = wf-revoke-preserves S sid hvs

-- The flow keeps the invariant: every step preserves it, so it holds for
-- every store the flow visits.
wf-valid-sessions-flow :
  ∀ cs S → wf-valid-sessions S → wf-valid-sessions (proj₁ (wf-seq S cs))
wf-valid-sessions-flow [] S hvs = hvs
wf-valid-sessions-flow (wfa-signup u pw ∷ cs) S hvs =
  wf-valid-sessions-flow cs _ (wf-signup-valid-sessions S u pw hvs)
wf-valid-sessions-flow (wfa-login u pw ∷ cs) S hvs =
  wf-valid-sessions-flow cs _ (wf-login-valid-sessions S u pw hvs)
wf-valid-sessions-flow (wfa-logout sid ∷ cs) S hvs =
  wf-valid-sessions-flow cs _ (wf-logout-valid-sessions S sid hvs)
--------------------------------------------------------------------------------
-- 12. The tweet-creation flow over the wire: post-tweet, post-reply, get-tweet
--
-- `tests/tweet_flow.rs` drives the tweet endpoints over the local Rocket
-- client against a database *file*, and checks every answer against a model
-- of the spec's `Step` constructors.  The wire half of that pipeline is
-- settled in section 10: the post-tweet and post-reply bodies decode to
-- `publish` (`wd-post-tweet`, `wd-post-reply`), and the get-tweet body
-- decodes to `read-post`, with or without a token (`wd-get-tweet-auth`,
-- `wd-get-tweet-anon`).  This section states what the *flow* adds on top of
-- those single-step equations, in the shape the properties drive it:
--
--   * a publish that answers `failed-reply` or `failed-access`, a follow of
--     an unregistered name, and every get-tweet answer leave the world
--     untouched (`wf-publish-denied-inert`, `wf-publish-expired-inert`,
--     `wf-follow-denied-inert`, `wf-read-anon-inert`, `wf-read-auth-inert`)
--     — the `failed-reply`, `failed-access` and `read-post` constructors,
--     observed over a sequence;
--   * every stored post id is below the counter (`wf-fresh-pid`), and every
--     step of the flow keeps that true (`wf-fresh-signup`, `wf-fresh-pid-auth`,
--     `wf-fresh-follow`, `wf-fresh-read-anon`, `wf-fresh-read-auth`,
--     `wf-fresh-publish`) — so the id a publish issues was unused before the
--     step (`wf-publish-issues-unused`, the check the properties run after
--     every step that issues) and the id the counter hands out next stays
--     unused (`wf-publish-next-unused`, `wf-reply-next-unused`), the reason
--     a second publish for the same account gets a different id;
--   * a top-level post takes the account's default visibility
--     (`wf-post-default-vis`) and a reply takes `t-reply-vis` of the parent
--     (`wf-reply-everyone-parent-vis`, `wf-reply-followers-only-parent-vis`) — the
--     visibility clauses of `successful-post` / `successful-reply` that the
--     properties check on the stored rows; the parent's reply list gains the
--     new id (`wf-reply-updates-parent`);
--   * a post the flow just published can be read back: an `everyone` post is
--     returned to an anonymous reader with its author, text, like count and
--     (empty) reply list (`wf-read-after-publish`);
--   * a post id the store never issued — the pre-state's empty `ts-posts`,
--     which is where the ids below the `AUTOINCREMENT` floor, at the top of
--     the `i32` narrowing and above the counter live — is missing for every
--     id at once (`wf-post-at-no-post`), so both `get-tweet` bodies deny it
--     and leave the store alone (§12.2's `wf-read-anon-inert`,
--     `wf-read-auth-inert`; §12.6).
--
-- Every lemma here is postulate-free.
--------------------------------------------------------------------------------

-- 12.1 The flow as a sequence

-- The five steps of the tweet flow.  The publish and read steps carry the
-- session id and the (optional) parent/post id as variables, so the lemmas
-- below drive the stuck decisions the dispatcher makes on them.
data WFTweet : Set where
  wft-signup  : String → String → WFTweet
  wft-login   : String → String → WFTweet
  wft-follow  : Nat → String → WFTweet
  wft-publish : Nat → String → Maybe Nat → WFTweet
  wft-get     : Maybe Nat → Nat → WFTweet

-- The command each step is: the `from-input` image of the endpoint's action
-- (`wd-post-tweet`, `wd-post-reply`, `wd-get-tweet-auth`,
-- `wd-get-tweet-anon` decode the bodies to exactly these).
wft-command : WFTweet → TCommand
wft-command (wft-signup u pw)       = tc-register u pw
wft-command (wft-login u pw)        = tc-auth u pw
wft-command (wft-follow sid f)      = tc-follow sid f
wft-command (wft-publish sid txt p) = tc-publish sid txt p
wft-command (wft-get msid pid)      = tc-read-post msid pid

-- The flow as a sequence: the store it leaves, and the answers it gave.
wft-seq : TStore → List WFTweet → TStore × List TResult
wft-seq S []         = (S , [])
wft-seq S (a ∷ cs) with t-step S (wft-command a)
... | (S′ , r) with wft-seq S′ cs
...   | (S″ , rs) = (S″ , r ∷ rs)

-- 12.2 A denied or expired step leaves the world untouched
--
-- The `failed-reply` and `failed-access` constructors of the spec state
-- `Step before cmd before result` — the same world on both sides.  Stated
-- over the sequence, the store the rest of the flow starts from is the one
-- the failed step saw.

wf-publish-expired-inert :
  ∀ S cs sid txt parent →
  t-valid? S sid ≡ nothing →
  proj₁ (wft-seq S (wft-publish sid txt parent ∷ cs)) ≡ proj₁ (wft-seq S cs)
wf-publish-expired-inert S cs sid txt parent h
  with t-valid? S sid | h
... | nothing | refl = refl

wf-publish-denied-inert :
  ∀ S cs sid txt ppid u dv →
  t-valid? S sid ≡ just (u , dv) →
  t-can-read? S u ppid ≡ false →
  proj₁ (wft-seq S (wft-publish sid txt (just ppid) ∷ cs)) ≡ proj₁ (wft-seq S cs)
wf-publish-denied-inert S cs sid txt ppid u dv h hcr
  with t-valid? S sid | h
... | just (u' , dv') | refl
  with t-can-read? S u ppid | hcr
... | false | refl = refl

-- Following an unregistered name is `Denied` (the schema's foreign keys; the
-- spec's `follow-user` has no existence premise — a documented deviation,
-- mirroring `src/step.rs`), and it leaves the world untouched.
wf-follow-denied-inert :
  ∀ S cs sid followee u dv →
  t-valid? S sid ≡ just (u , dv) →
  accs-lookup (ts-accs S) followee ≡ nothing →
  proj₁ (wft-seq S (wft-follow sid followee ∷ cs)) ≡ proj₁ (wft-seq S cs)
wf-follow-denied-inert S cs sid followee u dv h hacc
  with t-valid? S sid | h
... | just (u' , dv') | refl
  with accs-lookup (ts-accs S) followee | hacc
... | nothing | refl = refl

-- `get-tweet` never changes the store: whatever it answers — the anonymous
-- read of a public post, the denied reads, the expired session — the rest
-- of the sequence runs on the world it saw.  Every branch of the read-post
-- dispatcher leaves the store alone (`t-read-*`), so each branch's goal is
-- the sequence on the unchanged store, and closes by reduction.
-- `prop_read_post_anonymous_shapes`, `prop_read_post_anonymous` and
-- `prop_read_post_anonymous_restarts` in `tests/step.rs` check the same
-- inertness over real reads: the whole stored world is identical before and
-- after every anonymous read, and survives a database reopen.
wf-read-anon-inert :
  ∀ S cs pid →
  proj₁ (wft-seq S (wft-get nothing pid ∷ cs)) ≡ proj₁ (wft-seq S cs)
wf-read-anon-inert S cs pid
  with t-post-at S pid
... | nothing = refl
... | just p
  with t-is-public-post? p
... | true  = refl
... | false = refl

wf-read-auth-inert :
  ∀ S cs sid pid →
  proj₁ (wft-seq S (wft-get (just sid) pid ∷ cs)) ≡ proj₁ (wft-seq S cs)
wf-read-auth-inert S cs sid pid
  with t-valid? S sid
... | nothing = refl
... | just (u , vis)
  with t-post-at S pid
... | nothing = refl
... | just p
  with t-can-read-post? S u p
... | false = refl
... | true = refl

-- 12.3 The issued post id is fresh
--
-- The properties check, after every step that issues, that the id it issued
-- was not in the store before the step.  The invariant that makes that check
-- hold — and that keeps a second publish issuing a different id — is that
-- every stored post id is below the counter: `publish` issues `ts-npid S`
-- and moves the counter to `suc (ts-npid S)`, and no other step of the flow
-- hands a post id out.  The preservation lemmas say every step keeps the
-- invariant, so it holds for every store the flow visits.

-- The post ids in the store, in row order.
wf-post-ids : TStore → List Nat
wf-post-ids S = map tp-id (ts-posts S)

wf-fresh-pid : TStore → Set
wf-fresh-pid S = ∀ {pid} → pid ∈ wf-post-ids S → pid < ts-npid S

-- Prepending the row a publish issues keeps the invariant: the new row is
-- below the counter it moves to, and the older rows are below the old
-- counter, hence below the new one.  The head-or-tail split the proof needs
-- is `wf-∈-elim` (section 11).
wf-fresh-prepend :
  ∀ (new : TPost) (old : List TPost) →
  (∀ {pid} → pid ∈ map tp-id old → pid < tp-id new) →
  ∀ {pid} → pid ∈ map tp-id (new ∷ old) → pid < suc (tp-id new)
wf-fresh-prepend new old hf {pid} m∈ = wf-∈-elim
  (λ p → subst (λ z → z < suc (tp-id new)) (sym p) (n<1+n (tp-id new)))
  (λ m → <-trans (hf m) (n<1+n (tp-id new)))
  m∈

-- The reply update touches `tp-replies` only, so the ids of the rows are the
-- ones they were: the invariant carries through the parent row untouched.
wf-update-replies-ids :
  ∀ (hd : Nat) (pid : Nat) (rows : List TPost) →
  map tp-id (t-update-post (λ pp → record pp { tp-replies = hd ∷ tp-replies pp })
                           pid rows) ≡ map tp-id rows
wf-update-replies-ids hd pid [] = refl
wf-update-replies-ids hd pid (p ∷ ps)
  with tp-id p ≟ₙ pid | wf-update-replies-ids hd pid ps
... | yes _ | ih = refl
... | no  _ | ih = cong (tp-id p ∷_) ih

-- The reply post-state keeps the invariant: the new row is below the counter
-- it moves to, and the parent row keeps its id
-- (`wf-update-replies-ids`), so the older rows are below the old counter,
-- hence below the new one.
wf-reply-fresh :
  ∀ S u txt ppid dv ppost →
  wf-fresh-pid S →
  ∀ {pid} →
  pid ∈ map tp-id
    (tpost (ts-npid S) u txt (t-reply-vis dv (tp-vis ppost))
           live [] [] (just ppid)
    ∷ t-update-post (λ pp → record pp { tp-replies = (ts-npid S) ∷ tp-replies pp })
                    ppid (ts-posts S)) →
  pid < suc (ts-npid S)
wf-reply-fresh S u txt ppid dv ppost hf {pid} m∈ = wf-∈-elim
  (λ p → subst (λ z → z < suc (ts-npid S)) (sym p) (n<1+n (ts-npid S)))
  (λ m → <-trans
    (hf (subst (λ xs → pid ∈ xs)
               (wf-update-replies-ids (ts-npid S) ppid (ts-posts S))
               m))
    (n<1+n (ts-npid S)))
  m∈

-- The five preservation lemmas.  `signup`, `login`, `follow` and every read
-- branch leave the posts and the counter alone; a successful publish
-- prepends the row it issues.
wf-fresh-signup :
  ∀ S u pw → wf-fresh-pid S → wf-fresh-pid (proj₁ (t-step S (tc-register u pw)))
wf-fresh-signup S u pw hf
  with accs-lookup (ts-accs S) u
... | just _ = hf
... | nothing = hf

wf-fresh-pid-auth :
  ∀ S u pw → wf-fresh-pid S → wf-fresh-pid (proj₁ (t-step S (tc-auth u pw)))
wf-fresh-pid-auth S u pw hf
  with accs-lookup (ts-accs S) u
... | nothing = hf
... | just (st , vi)
  with st ≟ₛ pw
... | no _ = hf
... | yes _ = hf

wf-fresh-follow :
  ∀ S sid followee →
  wf-fresh-pid S → wf-fresh-pid (proj₁ (t-step S (tc-follow sid followee)))
wf-fresh-follow S sid followee hf
  with t-valid? S sid
... | nothing = hf
... | just (u , vis)
  with accs-lookup (ts-accs S) followee
... | nothing = hf
... | just _ = hf

wf-fresh-read-anon :
  ∀ S pid →
  wf-fresh-pid S → wf-fresh-pid (proj₁ (t-step S (tc-read-post nothing pid)))
wf-fresh-read-anon S pid hf
  with t-post-at S pid
... | nothing = hf
... | just p
  with t-is-public-post? p
... | true = hf
... | false = hf

wf-fresh-read-auth :
  ∀ S sid pid →
  wf-fresh-pid S → wf-fresh-pid (proj₁ (t-step S (tc-read-post (just sid) pid)))
wf-fresh-read-auth S sid pid hf
  with t-valid? S sid
... | nothing = hf
... | just (u , vis)
  with t-post-at S pid
... | nothing = hf
... | just p
  with t-can-read-post? S u p
... | false = hf
... | true = hf

wf-fresh-publish :
  ∀ S sid txt parent →
  wf-fresh-pid S →
  wf-fresh-pid (proj₁ (t-step S (tc-publish sid txt parent)))
wf-fresh-publish S sid txt parent hf
  with t-valid? S sid
... | nothing = hf
... | just (u , dv)
  with parent
... | nothing =
  wf-fresh-prepend (tpost (ts-npid S) u txt dv live [] [] nothing) (ts-posts S) hf
... | just ppid
  with t-can-read? S u ppid
... | false = hf
... | true
  with t-post-at S ppid
... | nothing = hf
... | just ppost = wf-reply-fresh S u txt ppid dv ppost hf

-- The id a publish issues was unused before the step — the check the
-- properties run after every step that issues — and the id the counter hands
-- out next stays unused, so a second publish for the same account gets a
-- different id.
wf-publish-issues-unused :
  ∀ S → wf-fresh-pid S → ts-npid S ∉ wf-post-ids S
wf-publish-issues-unused S hf m∈ = <-irrefl refl (hf m∈)

-- The id the counter hands out next after a top-level post is still unused.
wf-publish-next-unused :
  ∀ S u txt dv →
  wf-fresh-pid S →
  ¬ (suc (ts-npid S) ∈ wf-post-ids
     (tstore (ts-accs S)
             (tpost (ts-npid S) u txt dv live [] [] nothing ∷ ts-posts S)
             (ts-sess S) (ts-fols S) ((ts-npid S) ∷ ts-tls S)
             (suc (ts-npid S)) (ts-nsid S)))
wf-publish-next-unused S u txt dv hf m∈ = wf-∈-elim
  (λ p → wf-suc≢ p)
  (λ m → <-irrefl refl (<-trans (hf m) (n<1+n (ts-npid S))))
  m∈

-- The id the counter hands out next after a reply is still unused.
wf-reply-next-unused :
  ∀ S u txt ppid dv ppost →
  wf-fresh-pid S →
  ¬ (suc (ts-npid S) ∈ wf-post-ids
     (tstore (ts-accs S)
             (tpost (ts-npid S) u txt (t-reply-vis dv (tp-vis ppost))
                    live [] [] (just ppid)
             ∷ t-update-post (λ pp → record pp { tp-replies = (ts-npid S) ∷ tp-replies pp })
                             ppid (ts-posts S))
             (ts-sess S) (ts-fols S) ((ts-npid S) ∷ ts-tls S)
             (suc (ts-npid S)) (ts-nsid S)))
wf-reply-next-unused S u txt ppid dv ppost hf m∈ = wf-∈-elim
  (λ p → wf-suc≢ p)
  (λ m → <-irrefl refl (<-trans
    (hf (subst (λ xs → suc (ts-npid S) ∈ xs)
               (wf-update-replies-ids (ts-npid S) ppid (ts-posts S))
               m))
    (n<1+n (ts-npid S))))
  m∈

-- 12.4 The stored visibility of a new post
--
-- `successful-post`: a top-level post takes the account's default
-- visibility.  `successful-reply`: a reply takes `t-reply-vis` of the
-- parent's visibility — an `everyone` parent passes the account's default
-- through, a `followers-only` parent forces `followers-only`.  These are the
-- visibility clauses the properties check on the stored rows; the post-state
-- they talk about is the one `t-publish-post` / `t-publish-reply` state.

wf-post-default-vis :
  ∀ S sid txt u dv →
  t-valid? S sid ≡ just (u , dv) →
  ∃[ p ] ((ts-posts (proj₁ (t-step S (tc-publish sid txt nothing)))
           ≡ p ∷ ts-posts S)
          × (tp-vis p ≡ dv))
wf-post-default-vis S sid txt u dv h =
  tpost (ts-npid S) u txt dv live [] [] nothing ,
  (cong (λ s → ts-posts (proj₁ s)) (t-publish-post S sid txt u dv h) , refl)

wf-reply-everyone-parent-vis :
  ∀ S sid txt ppid u dv ppost →
  t-valid? S sid ≡ just (u , dv) →
  t-can-read? S u ppid ≡ true →
  t-post-at S ppid ≡ just ppost →
  tp-vis ppost ≡ everyone →
  ∃[ p ] ((ts-posts (proj₁ (t-step S (tc-publish sid txt (just ppid))))
           ≡ p ∷ (t-update-post (λ pp → record pp { tp-replies = (ts-npid S) ∷ tp-replies pp })
                                 ppid (ts-posts S)))
          × (tp-vis p ≡ dv))
wf-reply-everyone-parent-vis S sid txt ppid u dv ppost h hcr hpa hvis =
  tpost (ts-npid S) u txt (t-reply-vis dv (tp-vis ppost)) live [] [] (just ppid) ,
  (cong (λ s → ts-posts (proj₁ s))
        (t-publish-reply S sid txt ppid u dv ppost h hcr hpa) ,
   subst (λ v → t-reply-vis dv v ≡ dv) (sym hvis) refl)

wf-reply-followers-only-parent-vis :
  ∀ S sid txt ppid u dv ppost →
  t-valid? S sid ≡ just (u , dv) →
  t-can-read? S u ppid ≡ true →
  t-post-at S ppid ≡ just ppost →
  tp-vis ppost ≡ followers-only →
  ∃[ p ] ((ts-posts (proj₁ (t-step S (tc-publish sid txt (just ppid))))
           ≡ p ∷ (t-update-post (λ pp → record pp { tp-replies = (ts-npid S) ∷ tp-replies pp })
                                 ppid (ts-posts S)))
          × (tp-vis p ≡ followers-only))
wf-reply-followers-only-parent-vis S sid txt ppid u dv ppost h hcr hpa hvis =
  tpost (ts-npid S) u txt (t-reply-vis dv (tp-vis ppost)) live [] [] (just ppid) ,
  (cong (λ s → ts-posts (proj₁ s))
        (t-publish-reply S sid txt ppid u dv ppost h hcr hpa) ,
   subst (λ v → t-reply-vis dv v ≡ followers-only) (sym hvis) refl)

-- After a reply, the parent's reply list gains the new id: the post-state is
-- the pre-state posts with the new row prepended and the parent row's
-- `tp-replies` updated in place — `t-update-post`'s head clause prepends to
-- the row it finds, which is the reply-list clause the model mirrors.
wf-reply-updates-parent :
  ∀ S sid txt ppid u dv ppost →
  t-valid? S sid ≡ just (u , dv) →
  t-can-read? S u ppid ≡ true →
  t-post-at S ppid ≡ just ppost →
  ts-posts (proj₁ (t-step S (tc-publish sid txt (just ppid)))) ≡
  tpost (ts-npid S) u txt (t-reply-vis dv (tp-vis ppost)) live [] [] (just ppid)
  ∷ t-update-post (λ pp → record pp { tp-replies = (ts-npid S) ∷ tp-replies pp })
                  ppid (ts-posts S)
wf-reply-updates-parent S sid txt ppid u dv ppost h hcr hpa =
  cong (λ s → ts-posts (proj₁ s))
       (t-publish-reply S sid txt ppid u dv ppost h hcr hpa)

-- 12.5 Reading a post the flow just published
--
-- The session id is a variable and `ts-npid S ≟ₙ ts-npid S` is stuck for
-- one, so the read-after-publish lemma takes that decision as a hypothesis —
-- the same shape as the `(sid ≟ₙ sid) ≡ yes refl` premise of `wf-logout-post`
-- (section 11).  An `everyone` post the flow just published is returned to
-- an anonymous reader: the answer carries the author, the text, the like
-- count — zero, a fresh post has no likes — and the reply list, empty.
wf-read-after-publish :
  ∀ S sid txt u →
  t-valid? S sid ≡ just (u , everyone) →
  (ts-npid S ≟ₙ ts-npid S) ≡ yes refl →
  t-step (proj₁ (t-step S (tc-publish sid txt nothing)))
         (tc-read-post nothing (ts-npid S)) ≡
  (proj₁ (t-step S (tc-publish sid txt nothing)) ,
   tr-returned-post u txt 0 [])
wf-read-after-publish S sid txt u h hlookup
  rewrite t-publish-post S sid txt u everyone h
  rewrite hlookup
  = refl

-- 12.6 A post id the store never issued
--
-- The store the tweet flow starts from holds accounts and no posts, and no
-- step of this flow removes a post row: an id the flow has not seen in a
-- `created-post` answer is missing from the store, so `post-at` answers
-- `nothing` for it. That is the premise of `cant-read-post-public` and
-- `cant-read-post-private-deleted` — `t-read-post-failed-missing` — and
-- `wf-read-anon-inert`/`wf-read-auth-inert` say the read leaves the store
-- alone whatever it answers. Over a sequence, on a store that holds no post
-- row at all — the pre-state, and every store the flow visits before its
-- first publish — both `get-tweet` bodies deny and change nothing.
--
-- The ids `tests/tweet_flow.rs` and `tests/mutation_flow.rs` drive are the
-- ones the backend can never issue: `0` is below the `AUTOINCREMENT` floor
-- (ids count from one), `2147483647` is the top of the backend's `i32`
-- narrowing of the spec's `Nat` (`request.rs:27-29`, section 9.1's `BOUND`),
-- and the rest are above the counter (`CreateNew`). The two lemmas below are
-- stated on a store whose `ts-posts` is empty — the pre-state, and every
-- store a flow visits before its first publish — which is exactly the
-- situation of those ids: no post row exists under any id, so the
-- missing-post premise of the `failed-*` constructors holds for all of them
-- at once. `cant-read-post-*` needs nothing more, since `wf-read-anon-inert`
-- and `wf-read-auth-inert` (§12.2) already say a read leaves the store alone
-- whatever it answers; §13.4 feeds these two to the mutation lemmas.

-- `post-at` answers `nothing` for every id of a store with no post row: the
-- missing-post premise `post-at S pid ≡ nothing` of `failed-delete-non-existant-post`,
-- `failed-like-post`, `failed-unlike-post` and `cant-read-post-*`, for all ids
-- at once.
wf-post-at-no-post : ∀ S pid → ts-posts S ≡ [] → t-post-at S pid ≡ nothing
wf-post-at-no-post S pid h rewrite h = refl

-- And `can-read-post` is false for every id of such a store, which is the
-- premise `failed-like-post` and `failed-unlike-post` take when the post does
-- not exist (`t-can-read?` looks the post up first).
wf-can-read?-no-post : ∀ S u pid → ts-posts S ≡ [] → t-can-read? S u pid ≡ false
wf-can-read?-no-post S u pid h
  with ts-posts S | h
... | [] | refl = refl

--------------------------------------------------------------------------------
-- 13. The mutation flow over the wire: delete-tweet, like-tweet, unlike-tweet
--
-- `tests/mutation_flow.rs` drives the three mutation endpoints over the local
-- Rocket client against a database *file*, and checks every answer and the
-- whole stored world against a model of the spec's `Step` constructors.  The
-- wire half of that pipeline is settled in section 10: the two-line bodies of
-- `delete-tweet`, `like-tweet` and `unlike-tweet` decode to `delete`, `like`
-- and `unlike` (`wd-delete-tweet`, `wd-like`, `wd-unlike`, over the section 9
-- numeric decoder `rt-num2`).  This section states what the *flow* adds on top
-- of the single-step equations of section 8.6 — `t-delete` (`delete-post`),
-- `t-delete-failed` (`failed-delete-not-author`), `t-delete-failed-missing`
-- (`failed-delete-non-existant-post`), `t-like` (`like-post`), `t-unlike`
-- (`unlike-post`), `t-like-failed` / `t-unlike-failed` (`failed-like-post`,
-- `failed-unlike-post`) and `t-access-inert` (`failed-access`) — in the shape
-- the properties drive it:
--
--   * a delete, a like or an unlike that answers `denied` or `expired` — a
--     post the session cannot read, a post that does not exist, a post the
--     session's user did not author, a session that is not valid — leaves the
--     world untouched (`wf-delete-expired-inert`, `wf-delete-missing-inert`,
--     `wf-delete-non-author-inert`, `wf-like-expired-inert`,
--     `wf-like-denied-inert`, `wf-unlike-expired-inert`,
--     `wf-unlike-denied-inert`), which is the properties' "the stored world
--     equals the modelled one after every step" check on the `failed-*` and
--     `failed-access` constructors, observed over a sequence;
--   * a successful mutation's post-state, over the sequence: `delete` flips
--     the status and nothing else — the row, its text, its visibility, its
--     like list and its reply list stay, and the timeline entry and the post
--     id stay used (`wf-delete-tombstone`); `like` puts the session's user in
--     the post's like list and changes nothing else (`wf-like-update`);
--     `unlike` takes the user out and changes nothing else
--     (`wf-unlike-update`).  Those three are the post-state equations of
--     `delete-post`, `like-post` and `unlike-post` composed with the rest of
--     the flow, and the properties read the same equations off the stored rows;
--   * a post id the store never issued is missing for every id at once, so a
--     delete, a like and an unlike of one all deny and leave the world
--     untouched — the `likes` table cannot gain a row under an id no post
--     carries (`wf-delete-no-post-inert`, `wf-like-no-post-inert`,
--     `wf-unlike-no-post-inert`; §13.4).
--
-- The like list is a set: `Post.likes` is deduplicated (`no-duplicate-likes`)
-- and the `likes` table's primary key `(post_id, username)` collapses a
-- repeated row, so re-liking stores nothing new and unliking an absent liker
-- stores nothing — the deduplication is section 5's
-- (`prop_duplicate_inserts_are_deduplicated`, `likes_primary_key_is_unique`),
-- not a fact about `t-add-like`/`t-remove-like` for abstract usernames, whose
-- string comparisons are stuck (section 8.6's convention).
--
-- Every lemma here is postulate-free.
--------------------------------------------------------------------------------

-- 13.1 The flow as a sequence

-- The eight steps of the mutation flow: the setup endpoints of the tweet flow
-- (section 12) plus the three mutations under test.  The session and post ids
-- are variables, so the lemmas below drive the stuck decisions the dispatcher
-- makes on them.
data WFMut : Set where
  wfm-signup  : String → String → WFMut
  wfm-login   : String → String → WFMut
  wfm-follow  : Nat → String → WFMut
  wfm-publish : Nat → String → Maybe Nat → WFMut
  wfm-delete  : Nat → Nat → WFMut
  wfm-like    : Nat → Nat → WFMut
  wfm-unlike  : Nat → Nat → WFMut
  wfm-get     : Maybe Nat → Nat → WFMut

-- The command each step is: the `from-input` image of the endpoint's action
-- (`wd-delete-tweet`, `wd-like`, `wd-unlike` decode the mutation bodies to
-- exactly these; the setup endpoints are section 12's `wft-command`).
wfm-command : WFMut → TCommand
wfm-command (wfm-signup u pw)       = tc-register u pw
wfm-command (wfm-login u pw)        = tc-auth u pw
wfm-command (wfm-follow sid f)      = tc-follow sid f
wfm-command (wfm-publish sid txt p) = tc-publish sid txt p
wfm-command (wfm-delete sid pid)    = tc-delete sid pid
wfm-command (wfm-like sid pid)      = tc-like sid pid
wfm-command (wfm-unlike sid pid)    = tc-unlike sid pid
wfm-command (wfm-get msid pid)      = tc-read-post msid pid

-- The flow as a sequence: the store it leaves, and the answers it gave.
wfm-seq : TStore → List WFMut → TStore × List TResult
wfm-seq S []         = (S , [])
wfm-seq S (a ∷ cs) with t-step S (wfm-command a)
... | (S′ , r) with wfm-seq S′ cs
...   | (S″ , rs) = (S″ , r ∷ rs)

-- 13.2 A denied or expired step leaves the world untouched
--
-- The `failed-delete-*`, `failed-like-post`, `failed-unlike-post` and
-- `failed-access` constructors of the spec state `Step before cmd before
-- result` — the same world on both sides.  Stated over the sequence, the
-- store the rest of the flow starts from is the one the failed step saw.

wf-delete-expired-inert :
  ∀ S cs sid pid →
  t-valid? S sid ≡ nothing →
  proj₁ (wfm-seq S (wfm-delete sid pid ∷ cs)) ≡ proj₁ (wfm-seq S cs)
wf-delete-expired-inert S cs sid pid h
  with t-valid? S sid | h
... | nothing | refl = refl

wf-delete-missing-inert :
  ∀ S cs sid pid u vis →
  t-valid? S sid ≡ just (u , vis) →
  t-post-at S pid ≡ nothing →
  proj₁ (wfm-seq S (wfm-delete sid pid ∷ cs)) ≡ proj₁ (wfm-seq S cs)
wf-delete-missing-inert S cs sid pid u vis h hpa
  with t-valid? S sid | h
... | just (u' , vis') | refl
  with t-post-at S pid | hpa
... | nothing | refl = refl

wf-delete-non-author-inert :
  ∀ S cs sid pid u vis p (np : ¬ (tp-author p ≡ u)) →
  t-valid? S sid ≡ just (u , vis) →
  t-post-at S pid ≡ just p →
  (tp-author p ≟ₛ u) ≡ no np →
  proj₁ (wfm-seq S (wfm-delete sid pid ∷ cs)) ≡ proj₁ (wfm-seq S cs)
wf-delete-non-author-inert S cs sid pid u vis p np h hpa hnp
  with t-valid? S sid | h
... | just (u' , vis') | refl
  with t-post-at S pid | hpa
... | just p' | refl
  with tp-author p ≟ₛ u | hnp
... | no _ | refl = refl

wf-like-expired-inert :
  ∀ S cs sid pid →
  t-valid? S sid ≡ nothing →
  proj₁ (wfm-seq S (wfm-like sid pid ∷ cs)) ≡ proj₁ (wfm-seq S cs)
wf-like-expired-inert S cs sid pid h
  with t-valid? S sid | h
... | nothing | refl = refl

wf-like-denied-inert :
  ∀ S cs sid pid u vis →
  t-valid? S sid ≡ just (u , vis) →
  t-can-read? S u pid ≡ false →
  proj₁ (wfm-seq S (wfm-like sid pid ∷ cs)) ≡ proj₁ (wfm-seq S cs)
wf-like-denied-inert S cs sid pid u vis h hcr
  with t-valid? S sid | h
... | just (u' , vis') | refl
  with t-can-read? S u pid | hcr
... | false | refl = refl

wf-unlike-expired-inert :
  ∀ S cs sid pid →
  t-valid? S sid ≡ nothing →
  proj₁ (wfm-seq S (wfm-unlike sid pid ∷ cs)) ≡ proj₁ (wfm-seq S cs)
wf-unlike-expired-inert S cs sid pid h
  with t-valid? S sid | h
... | nothing | refl = refl

wf-unlike-denied-inert :
  ∀ S cs sid pid u vis →
  t-valid? S sid ≡ just (u , vis) →
  t-can-read? S u pid ≡ false →
  proj₁ (wfm-seq S (wfm-unlike sid pid ∷ cs)) ≡ proj₁ (wfm-seq S cs)
wf-unlike-denied-inert S cs sid pid u vis h hcr
  with t-valid? S sid | h
... | just (u' , vis') | refl
  with t-can-read? S u pid | hcr
... | false | refl = refl

-- 13.3 The post-state of a successful mutation, over the sequence
--
-- Each lemma below says that the store the flow leaves after the mutation is
-- the one the corresponding `Step` constructor prescribes — the post-state
-- equation of section 8.6 (`t-delete`, `t-like`, `t-unlike`) — carried
-- through the rest of the sequence.  The properties check the same equations
-- on the stored rows: after a delete the post is a tombstone with its text,
-- visibility, like list, reply list, parent and timeline entry intact; after a
-- like or an unlike the like list of the post is the one the model says and no
-- other part of the world moved.

-- The flipped status and nothing else: `delete-post`'s "rest of post
-- unchanged" clause, one field of the row.
wf-delete-tombstone :
  ∀ S cs sid pid u vis p (q : tp-author p ≡ u) →
  t-valid? S sid ≡ just (u , vis) →
  t-post-at S pid ≡ just p →
  (tp-author p ≟ₛ u) ≡ yes q →
  proj₁ (wfm-seq S (wfm-delete sid pid ∷ cs)) ≡
  proj₁ (wfm-seq (tstore (ts-accs S)
                         (t-update-post (λ r → record r { tp-status = deleted })
                                        pid (ts-posts S))
                         (ts-sess S) (ts-fols S) (ts-tls S) (ts-npid S) (ts-nsid S))
                 cs)
wf-delete-tombstone S cs sid pid u vis p q h hpa hq
  with t-valid? S sid | h
... | just (u' , vis') | refl
  with t-post-at S pid | hpa
... | just p' | refl
  with tp-author p ≟ₛ u | hq
... | yes _ | refl = refl

-- The session's user joins the like list, and no other part of the world
-- moves: `like-post`'s "rest of post unchanged" and "everything else
-- unchanged" clauses.
wf-like-update :
  ∀ S cs sid pid u vis →
  t-valid? S sid ≡ just (u , vis) →
  t-can-read? S u pid ≡ true →
  proj₁ (wfm-seq S (wfm-like sid pid ∷ cs)) ≡
  proj₁ (wfm-seq (tstore (ts-accs S)
                         (t-update-post (λ r → record r { tp-likes = t-add-like u (tp-likes r) })
                                        pid (ts-posts S))
                         (ts-sess S) (ts-fols S) (ts-tls S) (ts-npid S) (ts-nsid S))
                 cs)
wf-like-update S cs sid pid u vis h hcr
  with t-valid? S sid | h
... | just (u' , vis') | refl
  with t-can-read? S u pid | hcr
... | true | refl = refl

-- The session's user leaves the like list, and no other part of the world
-- moves: `unlike-post`'s two "unchanged" clauses.
wf-unlike-update :
  ∀ S cs sid pid u vis →
  t-valid? S sid ≡ just (u , vis) →
  t-can-read? S u pid ≡ true →
  proj₁ (wfm-seq S (wfm-unlike sid pid ∷ cs)) ≡
  proj₁ (wfm-seq (tstore (ts-accs S)
                         (t-update-post (λ r → record r { tp-likes = t-remove-like u (tp-likes r) })
                                        pid (ts-posts S))
                         (ts-sess S) (ts-fols S) (ts-tls S) (ts-npid S) (ts-nsid S))
                 cs)
wf-unlike-update S cs sid pid u vis h hcr
  with t-valid? S sid | h
... | just (u' , vis') | refl
  with t-can-read? S u pid | hcr
... | true | refl = refl

-- 13.4 A post id the store never issued
--
-- `failed-delete-non-existant-post`, `failed-like-post` and
-- `failed-unlike-post` all take the same premise in the case that matters
-- here: the post does not exist, so `can-read-post` is false and the delete
-- has nothing to flip. On a store with no post row — the pre-state of
-- `tests/mutation_flow.rs`, before its first `post-tweet` — that premise
-- holds for *every* id at once (§12.6's `wf-post-at-no-post`), which covers
-- the ids the backend can never issue: `0` is below the `AUTOINCREMENT`
-- floor, `2147483647` is the top of the `i32` narrowing of the spec's `Nat`
-- (`request.rs:27-29`, section 9.1's `BOUND`), and the rest are above the
-- counter (`CreateNew`). The unit test below drives exactly those ids over
-- the wire and checks that all three endpoints deny and that the stored
-- world — accounts, sessions, posts, follows, like rows — is the one it was.
--
-- The `get-tweet` steps of the same test need no lemma of their own: this
-- flow maps them to the same command (`wfm-command (wfm-get …) =
-- tc-read-post …`), so §12.2's `wf-read-anon-inert`/`wf-read-auth-inert` say
-- they deny and change nothing on any store, postless or not.

-- A delete of a post the store never issued denies and leaves the world
-- untouched: `failed-delete-non-existant-post`, over the sequence, with the
-- missing-post premise discharged by §12.6.
wf-delete-no-post-inert :
  ∀ S cs sid pid u vis →
  ts-posts S ≡ [] →
  t-valid? S sid ≡ just (u , vis) →
  proj₁ (wfm-seq S (wfm-delete sid pid ∷ cs)) ≡ proj₁ (wfm-seq S cs)
wf-delete-no-post-inert S cs sid pid u vis h hvalid =
  wf-delete-missing-inert S cs sid pid u vis hvalid (wf-post-at-no-post S pid h)

-- A like of a post the store never issued denies and leaves the world
-- untouched — in particular it stores no like row, so the `likes` table
-- cannot gain a row under an id no post carries: `failed-like-post`, over the
-- sequence, with the unreadable premise discharged by §12.6.
wf-like-no-post-inert :
  ∀ S cs sid pid u vis →
  ts-posts S ≡ [] →
  t-valid? S sid ≡ just (u , vis) →
  proj₁ (wfm-seq S (wfm-like sid pid ∷ cs)) ≡ proj₁ (wfm-seq S cs)
wf-like-no-post-inert S cs sid pid u vis h hvalid =
  wf-like-denied-inert S cs sid pid u vis hvalid (wf-can-read?-no-post S u pid h)

-- An unlike of a post the store never issued denies and leaves the world
-- untouched: `failed-unlike-post`, over the sequence, with the unreadable
-- premise discharged by §12.6.
wf-unlike-no-post-inert :
  ∀ S cs sid pid u vis →
  ts-posts S ≡ [] →
  t-valid? S sid ≡ just (u , vis) →
  proj₁ (wfm-seq S (wfm-unlike sid pid ∷ cs)) ≡ proj₁ (wfm-seq S cs)
wf-unlike-no-post-inert S cs sid pid u vis h hvalid =
  wf-unlike-denied-inert S cs sid pid u vis hvalid (wf-can-read?-no-post S u pid h)

--------------------------------------------------------------------------------
-- 14. The follow flow over the wire: follow-user, unfollow-user
--
-- `tests/follow_flow.rs` drives the two follow endpoints over the local
-- Rocket client against a database *file*, and checks every answer and the
-- whole stored world against a model of the spec's `Step` constructors.  The
-- wire half of that pipeline is settled in section 10: the two-line bodies of
-- `follow-user` and `unfollow-user` decode to `follow` and `unfollow`
-- (`wd-follow`, `wd-unfollow`, over the section 9 token+text decoder
-- `rt-tok-text`, the username CR/LF-free).  This section states what the
-- *flow* adds on top of the single-step equations of section 8.6 — `t-follow`
-- (`follow-user`), `t-follow-deviation` (the unregistered-followee deviation:
-- the schema's foreign keys, while the spec's `follow-user` has no existence
-- premise), `t-unfollow` (`unfollow-user`) and `t-access-inert`
-- (`failed-access`) — in the shape the properties drive it:
--
--   * a follow or an unfollow that answers `denied` or `expired` — an
--     unregistered followee, a session that is not valid — leaves the world
--     untouched (`wf-follow-unregistered-inert`, `wf-follow-expired-inert`,
--     `wf-unfollow-expired-inert`), which is the properties' "the stored world
--     equals the modelled one after every step" check on the `failed-*` and
--     `failed-access` constructors, observed over a sequence.  The
--     unregistered case is the §12 `wf-follow-denied-inert` fact restated
--     over this flow's sequence: the follow flow's steps add `logout` and
--     `unfollow` to the tweet flow's, so the same `accs-lookup` decision
--     drives the same inertness on `wff-seq`;
--   * the post-state of the two successful mutations, over the sequence:
--     `follow` adds the edge to `ts-fols` and changes nothing else
--     (`wf-follow-success`); `unfollow` removes it and changes nothing else
--     (`wf-unfollow-success`).  Those are the post-state equations of
--     `follow-user` and `unfollow-user` composed with the rest of the flow,
--     and the properties read the same equations off the stored rows.
--   * the edge set is set-like: `follow`'s write is `t-add-fol` (an existing
--     edge stays one edge) and `unfollow`'s is `t-remove-fol` (an absent edge
--     stays absent), so a repeated follow stores nothing new and an unfollow
--     of a name the user does not follow stores nothing.  The storage half of
--     that is the `follows` primary key `(follower, followee)` collapsing a
--     repeat — section 5's (`prop_duplicate_inserts_are_deduplicated`,
--     `uniq-dedup-on`) — and the no-registration-premise half of `unfollow`
--     is `t-unfollow` itself: the `DELETE` has no foreign key to violate, so
--     an unfollow of an unregistered name is `Success` and stores nothing.
--
-- Every lemma here is postulate-free.
--------------------------------------------------------------------------------

-- 14.1 The flow as a sequence

-- The seven steps of the follow flow: the setup endpoints of the auth and
-- tweet flows (sections 11, 12), `logout` (section 11), and the two follow
-- endpoints under test.  The session ids and post ids are variables, so the
-- lemmas below drive the stuck decisions the dispatcher makes on them.
data WFFollow : Set where
  wff-signup   : String → String → WFFollow
  wff-login    : String → String → WFFollow
  wff-logout   : Nat → WFFollow
  wff-follow   : Nat → String → WFFollow
  wff-unfollow : Nat → String → WFFollow
  wff-publish  : Nat → String → WFFollow
  wff-get      : Maybe Nat → Nat → WFFollow

-- The command each step is: the `from-input` image of the endpoint's action
-- (`wd-follow`, `wd-unfollow` decode the follow bodies to exactly these; the
-- setup endpoints are sections 11 and 12's commands).
wff-command : WFFollow → TCommand
wff-command (wff-signup u pw)        = tc-register u pw
wff-command (wff-login u pw)         = tc-auth u pw
wff-command (wff-logout sid)         = tc-revoke sid
wff-command (wff-follow sid f)       = tc-follow sid f
wff-command (wff-unfollow sid f)     = tc-unfollow sid f
wff-command (wff-publish sid txt)    = tc-publish sid txt nothing
wff-command (wff-get msid pid)       = tc-read-post msid pid

-- The flow as a sequence: the store it leaves, and the answers it gave.
wff-seq : TStore → List WFFollow → TStore × List TResult
wff-seq S []         = (S , [])
wff-seq S (a ∷ cs) with t-step S (wff-command a)
... | (S′ , r) with wff-seq S′ cs
...   | (S″ , rs) = (S″ , r ∷ rs)

-- 14.2 A denied or expired step leaves the world untouched
--
-- The `failed-access` constructor and the unregistered-followee deviation
-- state `Step before cmd before result` — the same world on both sides.
-- Stated over the sequence, the store the rest of the flow starts from is the
-- one the failed step saw.

-- Following an unregistered name is `Denied` (the schema's foreign keys; the
-- spec's `follow-user` has no existence premise — a documented deviation,
-- mirroring `src/step.rs`), and it leaves the world untouched.  This is the
-- §12 `wf-follow-denied-inert` fact over this flow's sequence.
wf-follow-unregistered-inert :
  ∀ S cs sid followee u dv →
  t-valid? S sid ≡ just (u , dv) →
  accs-lookup (ts-accs S) followee ≡ nothing →
  proj₁ (wff-seq S (wff-follow sid followee ∷ cs)) ≡ proj₁ (wff-seq S cs)
wf-follow-unregistered-inert S cs sid followee u dv h hacc
  with t-valid? S sid | h
... | just (u' , dv') | refl
  with accs-lookup (ts-accs S) followee | hacc
... | nothing | refl = refl

-- `failed-access`: an invalid session answers `expired` for both endpoints
-- and leaves the world untouched (`t-access-inert`).
wf-follow-expired-inert :
  ∀ S cs sid followee →
  t-valid? S sid ≡ nothing →
  proj₁ (wff-seq S (wff-follow sid followee ∷ cs)) ≡ proj₁ (wff-seq S cs)
wf-follow-expired-inert S cs sid followee h
  with t-valid? S sid | h
... | nothing | refl = refl

wf-unfollow-expired-inert :
  ∀ S cs sid followee →
  t-valid? S sid ≡ nothing →
  proj₁ (wff-seq S (wff-unfollow sid followee ∷ cs)) ≡ proj₁ (wff-seq S cs)
wf-unfollow-expired-inert S cs sid followee h
  with t-valid? S sid | h
... | nothing | refl = refl

-- 14.3 The post-state of a successful follow / unfollow, over the sequence
--
-- Each lemma below says that the store the flow leaves after the mutation is
-- the one the corresponding `Step` constructor prescribes — the post-state
-- equation of section 8.6 (`t-follow`, `t-unfollow`) — carried through the
-- rest of the sequence.  The properties check the same equations on the
-- stored rows: after a follow the edge set is the one the model says and no
-- other part of the world moved; after an unfollow the same, with the edge
-- taken out.

-- The edge joins the follow set, and no other part of the world moves:
-- `follow-user`'s four "everything else unchanged" clauses, over the
-- sequence.
wf-follow-success :
  ∀ S cs sid followee u vis c →
  t-valid? S sid ≡ just (u , vis) →
  accs-lookup (ts-accs S) followee ≡ just c →
  proj₁ (wff-seq S (wff-follow sid followee ∷ cs)) ≡
  proj₁ (wff-seq (tstore (ts-accs S) (ts-posts S) (ts-sess S)
                         (t-add-fol (ts-fols S) u followee)
                         (ts-tls S) (ts-npid S) (ts-nsid S))
                 cs)
wf-follow-success S cs sid followee u vis c h hacc
  with t-valid? S sid | h
... | just (u' , vis') | refl
  with accs-lookup (ts-accs S) followee | hacc
... | just c' | refl = refl

-- The edge leaves the follow set (if it was there), and no other part of the
-- world moves: `unfollow-user`'s four "everything else unchanged" clauses.
wf-unfollow-success :
  ∀ S cs sid followee u vis →
  t-valid? S sid ≡ just (u , vis) →
  proj₁ (wff-seq S (wff-unfollow sid followee ∷ cs)) ≡
  proj₁ (wff-seq (tstore (ts-accs S) (ts-posts S) (ts-sess S)
                         (t-remove-fol (ts-fols S) u followee)
                         (ts-tls S) (ts-npid S) (ts-nsid S))
                 cs)
wf-unfollow-success S cs sid followee u vis h
  with t-valid? S sid | h
... | just (u' , vis') | refl = refl
--------------------------------------------------------------------------------
-- 15. The global-timeline flow over the wire: get-global-timeline
--
-- `tests/global_timeline_flow.rs` drives the global-timeline endpoint over
-- the local Rocket client against a database *file*, and checks every answer
-- and the whole stored world against a model of the spec's `Step`
-- constructors.  The wire half of that pipeline is settled in section 10: the
-- two-line body of the logged-in form and the one-line body of the anonymous
-- form decode to `tc-global` (`wd-global-timeline-auth`,
-- `wd-global-timeline-anon`, over the section 9 numeric decoders).  This
-- section states what the *flow* adds on top of the single-step equations of
-- section 8.6 — `t-timelines-global-anon` (`get-public-global-timeline`),
-- `t-timelines-global-in` (`get-private-global-timeline`) and the `tc-global`
-- clause of `t-access-inert` (`failed-access`) — in the shape the properties
-- drive it:
--
--   * a global read — anonymous, logged-in, or with an expired session — is
--     inert: it leaves the world untouched (`wf-global-anon-inert`,
--     `wf-global-in-inert`, `wf-global-expired-inert`).  That is the
--     properties' "the stored world equals the modelled one after every
--     step" check on a read step, observed over a sequence: the read's
--     post-state is its pre-state, so the rest of the flow starts from the
--     same world;
--   * the answer a read step gives, over the sequence: the head of the result
--     list is exactly the section 8.6 timeline expression —
--     `t-take n (t-filter? (t-is-public? S) (ts-tls S))` anonymously,
--     `t-take n (t-filter? (t-can-read? S u) (ts-tls S))` logged-in, and
--     `tr-expired` for an invalid session (`wf-global-anon-answer`,
--     `wf-global-in-answer`, `wf-global-expired-answer`).  The properties
--     read the same list off the wire and check it against the model's `take`
--     of the `filter` of the stored newest-first timeline.
--
-- The order of the returned list is the stored `timelines` table's `seq`
-- order (`seq = pid`, newest-first), filtered first and truncated last — the
-- composition `take n ∘ filter (can-read-post before sid)` of the spec, which
-- is what `t-timelines-global-anon` / `t-timelines-global-in` already state
-- for a single step.  Section 15 carries those equations through the rest of
-- the flow's sequence; it adds no new single-step `∀` (the spec's `∀` for
-- this endpoint is section 8.6's).
--
-- Every lemma here is postulate-free.
--------------------------------------------------------------------------------

-- 15.1 The flow as a sequence

-- The eight steps of the global-timeline flow: the setup endpoints of the
-- auth, tweet, mutation and follow flows (sections 11–14) and the
-- global-timeline read under test.  The session ids and post ids are
-- variables, so the lemmas below drive the stuck decisions the dispatcher
-- makes on them.
data WFTimeline : Set where
  wgt-signup   : String → String → WFTimeline
  wgt-login    : String → String → WFTimeline
  wgt-logout   : Nat → WFTimeline
  wgt-publish  : Nat → String → Maybe Nat → WFTimeline
  wgt-delete   : Nat → Nat → WFTimeline
  wgt-follow   : Nat → String → WFTimeline
  wgt-unfollow : Nat → String → WFTimeline
  wgt-global   : Maybe Nat → Nat → WFTimeline

-- The command each step is: the `from-input` image of the endpoint's action
-- (`wd-global-timeline-auth`, `wd-global-timeline-anon` decode the two read
-- bodies to exactly these; the setup endpoints are sections 11–14's commands).
wgt-command : WFTimeline → TCommand
wgt-command (wgt-signup u pw)        = tc-register u pw
wgt-command (wgt-login u pw)         = tc-auth u pw
wgt-command (wgt-logout sid)         = tc-revoke sid
wgt-command (wgt-publish sid txt mp) = tc-publish sid txt mp
wgt-command (wgt-delete sid pid)     = tc-delete sid pid
wgt-command (wgt-follow sid f)       = tc-follow sid f
wgt-command (wgt-unfollow sid f)     = tc-unfollow sid f
wgt-command (wgt-global msid n)      = tc-global msid n

-- The flow as a sequence: the store it leaves, and the answers it gave.
wgt-seq : TStore → List WFTimeline → TStore × List TResult
wgt-seq S []         = (S , [])
wgt-seq S (a ∷ cs) with t-step S (wgt-command a)
... | (S′ , r) with wgt-seq S′ cs
...   | (S″ , rs) = (S″ , r ∷ rs)

-- 15.2 A global read leaves the world untouched
--
-- All three forms of the read — anonymous, logged-in, expired — state
-- `Step before cmd before result` with the same world on both sides: the read
-- observes the timeline, it does not write.  Stated over the sequence, the
-- store the rest of the flow starts from is the one the read saw.

wf-global-anon-inert :
  ∀ S cs n →
  proj₁ (wgt-seq S (wgt-global nothing n ∷ cs)) ≡ proj₁ (wgt-seq S cs)
wf-global-anon-inert S cs n = refl

wf-global-in-inert :
  ∀ S cs sid n u vis →
  t-valid? S sid ≡ just (u , vis) →
  proj₁ (wgt-seq S (wgt-global (just sid) n ∷ cs)) ≡ proj₁ (wgt-seq S cs)
wf-global-in-inert S cs sid n u vis h
  with t-valid? S sid | h
... | just (u' , vis') | refl = refl

wf-global-expired-inert :
  ∀ S cs sid n →
  t-valid? S sid ≡ nothing →
  proj₁ (wgt-seq S (wgt-global (just sid) n ∷ cs)) ≡ proj₁ (wgt-seq S cs)
wf-global-expired-inert S cs sid n h
  with t-valid? S sid | h
... | nothing | refl = refl

-- 15.3 The answer a read gives, over the sequence
--
-- Each lemma below says the head of the result list the flow produces is
-- exactly the section 8.6 timeline expression for that read form — the
-- single-step equation of `t-timelines-global-anon` /
-- `t-timelines-global-in` / the `tc-global` clause of `t-access-inert`,
-- carried through the rest of the sequence.  The properties check the same
-- list off the wire: `take n` of the `filter` of the stored newest-first
-- timeline, in that order.

wf-global-anon-answer :
  ∀ S cs n →
  proj₂ (wgt-seq S (wgt-global nothing n ∷ cs)) ≡
  tr-returned-timeline (t-take n (t-filter? (t-is-public? S) (ts-tls S)))
  ∷ proj₂ (wgt-seq S cs)
wf-global-anon-answer S cs n = refl

wf-global-in-answer :
  ∀ S cs sid n u vis →
  t-valid? S sid ≡ just (u , vis) →
  proj₂ (wgt-seq S (wgt-global (just sid) n ∷ cs)) ≡
  tr-returned-timeline (t-take n (t-filter? (t-can-read? S u) (ts-tls S)))
  ∷ proj₂ (wgt-seq S cs)
wf-global-in-answer S cs sid n u vis h
  with t-valid? S sid | h
... | just (u' , vis') | refl = refl

wf-global-expired-answer :
  ∀ S cs sid n →
  t-valid? S sid ≡ nothing →
  proj₂ (wgt-seq S (wgt-global (just sid) n ∷ cs)) ≡
  tr-expired ∷ proj₂ (wgt-seq S cs)
wf-global-expired-answer S cs sid n h
  with t-valid? S sid | h
... | nothing | refl = refl

--------------------------------------------------------------------------------
-- 16. The private-timeline flow over the wire: get-personal-timeline
--
-- `tests/private_timeline_flow.rs` drives the private-timeline endpoint over
-- the local Rocket client against a database *file*, and checks every answer
-- and the whole stored world against a model of the spec's `Step`
-- constructors.  The wire half of that pipeline is settled in section 10: the
-- two-line body `show tk ∷ show len ∷ []` of `to-request (private-timeline
-- (token tk) len)` (`Interface.agda:162-171`) decodes to `tc-personal`
-- (`wd-private-timeline`, over the section 9 numeric decoder `parseNum2`);
-- `fi-private-timeline` and `w-from-input (wa-private-timeline …)` name the
-- same equation one level down.  This section states what the *flow* adds on
-- top of the single-step equations of section 8.6 — `t-timelines`
-- (`get-personal-timeline`) and `t-timelines-expired` (the `tc-personal`
-- clause of `failed-access`, also carried by `t-access-inert`) — in the shape
-- the properties drive it:
--
--   * a personal read — with a valid session, or with an expired one — is
--     inert: it leaves the world untouched (`wf-personal-inert`,
--     `wf-personal-expired-inert`).  That is the properties' "the stored world
--     equals the modelled one after every step" check on a read step, observed
--     over a sequence: the read's post-state is its pre-state, so the rest of
--     the flow starts from the same world;
--   * the answer a read step gives, over the sequence: the head of the result
--     list is exactly the section 8.6 timeline expression —
--     `t-take n (t-filter? (t-follows-author? S u) (t-filter? (t-can-read? S u)
--     (ts-tls S)))`, the spec's `take n ∘ filterᵇ (follows-post-author user)
--     ∘ filter (can-read-post sid)` over the stored newest-first list — and
--     `tr-expired` for an invalid session (`wf-personal-answer`,
--     `wf-personal-expired-answer`).  The properties read the same list off the
--     wire and check it against the model's `take` of the two `filter`s.
--
-- The endpoint has no anonymous form: `private-timeline` carries a token, so
-- there is no token-less read to state.  The list is filtered twice — first
-- readability (`can-read-post`), then the author follow
-- (`follows-post-author`) — and truncated last; the order is the stored
-- `timelines` table's `seq` order (`seq = pid`, newest-first).  Section 16
-- carries those equations through the rest of the flow's sequence; it adds no
-- new single-step `∀` (the spec's `∀` for this endpoint is section 8.6's
-- `get-personal-timeline`).
--
-- Every lemma here is postulate-free.
--------------------------------------------------------------------------------

-- 16.1 The flow as a sequence

-- The eight steps of the private-timeline flow: the setup endpoints of the
-- auth, tweet, mutation and follow flows (sections 11–14) and the
-- private-timeline read under test.  The session ids and post ids are
-- variables, so the lemmas below drive the stuck decisions the dispatcher
-- makes on them.
data WFPersonal : Set where
  wfp-signup   : String → String → WFPersonal
  wfp-login    : String → String → WFPersonal
  wfp-logout   : Nat → WFPersonal
  wfp-publish  : Nat → String → Maybe Nat → WFPersonal
  wfp-delete   : Nat → Nat → WFPersonal
  wfp-follow   : Nat → String → WFPersonal
  wfp-unfollow : Nat → String → WFPersonal
  wfp-personal : Nat → Nat → WFPersonal

-- The command each step is: the `from-input` image of the endpoint's action
-- (`wd-private-timeline` decodes the read body to exactly `tc-personal`; the
-- setup endpoints are sections 11–14's commands).
wfp-command : WFPersonal → TCommand
wfp-command (wfp-signup u pw)        = tc-register u pw
wfp-command (wfp-login u pw)         = tc-auth u pw
wfp-command (wfp-logout sid)         = tc-revoke sid
wfp-command (wfp-publish sid txt mp) = tc-publish sid txt mp
wfp-command (wfp-delete sid pid)     = tc-delete sid pid
wfp-command (wfp-follow sid f)       = tc-follow sid f
wfp-command (wfp-unfollow sid f)     = tc-unfollow sid f
wfp-command (wfp-personal sid n)     = tc-personal sid n

-- The flow as a sequence: the store it leaves, and the answers it gave.
wfp-seq : TStore → List WFPersonal → TStore × List TResult
wfp-seq S []         = (S , [])
wfp-seq S (a ∷ cs) with t-step S (wfp-command a)
... | (S′ , r) with wfp-seq S′ cs
...   | (S″ , rs) = (S″ , r ∷ rs)

-- 16.2 A personal read leaves the world untouched
--
-- Both forms of the read — valid session, expired session — state
-- `Step before cmd before result` with the same world on both sides: the read
-- observes the timeline, it does not write.  Stated over the sequence, the
-- store the rest of the flow starts from is the one the read saw.

wf-personal-inert :
  ∀ S cs sid n u vis →
  t-valid? S sid ≡ just (u , vis) →
  proj₁ (wfp-seq S (wfp-personal sid n ∷ cs)) ≡ proj₁ (wfp-seq S cs)
wf-personal-inert S cs sid n u vis h
  with t-valid? S sid | h
... | just (u' , vis') | refl = refl

wf-personal-expired-inert :
  ∀ S cs sid n →
  t-valid? S sid ≡ nothing →
  proj₁ (wfp-seq S (wfp-personal sid n ∷ cs)) ≡ proj₁ (wfp-seq S cs)
wf-personal-expired-inert S cs sid n h
  with t-valid? S sid | h
... | nothing | refl = refl

-- 16.3 The answer a read gives, over the sequence
--
-- Each lemma below says the head of the result list the flow produces is
-- exactly the section 8.6 timeline expression for that read form — the
-- single-step equation of `t-timelines` / `t-timelines-expired`, carried
-- through the rest of the sequence.  The properties check the same list off
-- the wire: `take n` of the `follows-post-author` filter of the
-- `can-read-post` filter of the stored newest-first timeline, in that order.

wf-personal-answer :
  ∀ S cs sid n u vis →
  t-valid? S sid ≡ just (u , vis) →
  proj₂ (wfp-seq S (wfp-personal sid n ∷ cs)) ≡
  tr-returned-timeline
    (t-take n (t-filter? (t-follows-author? S u)
                         (t-filter? (t-can-read? S u) (ts-tls S))))
  ∷ proj₂ (wfp-seq S cs)
wf-personal-answer S cs sid n u vis h
  with t-valid? S sid | h
... | just (u' , vis') | refl = refl

wf-personal-expired-answer :
  ∀ S cs sid n →
  t-valid? S sid ≡ nothing →
  proj₂ (wfp-seq S (wfp-personal sid n ∷ cs)) ≡
  tr-expired ∷ proj₂ (wfp-seq S cs)
wf-personal-expired-answer S cs sid n h
  with t-valid? S sid | h
... | nothing | refl = refl

--------------------------------------------------------------------------------
-- 17. The session-token flow over the wire: invalid and revoked sessions
--
-- `tests/session_token_flow.rs` drives the eleven endpoints whose
-- `extract-sid` is `just sid` (`Twitter.agda:193-205`) over the local Rocket
-- client against a database *file*, with a session id that was never issued
-- or was revoked by a real `logout`, and checks that every answer is the
-- spec's `failed-access` (`Twitter.agda:464`) — `to-output expired =
-- outdated-login-token` (`Interface.agda:240,338`), the 401
-- `{"error": "session_expired"}` body — with the stored world untouched, so
-- a failed request consumes nothing, not even an id.  The wire half of that
-- pipeline is settled in section 10 (`wd-*`), the unused-id half in
-- section 8.6 (`t-access-inert`, applied to the stored fixture state), and
-- the malformed-token half in section 9 (`decode-rejects-non-digit`,
-- `decode≤-overflow`, the field-count lemmas); `to-request` only emits
-- canonical bodies, so the malformed cases guard requests no spec client
-- produces.  This section states what the *flow* adds on top: the revoked
-- half as a single sequence-level claim.
--
-- Sections 11.4 and 12–16 state the post-logout `expired` answer per command
-- family (`wf-read-after-logout` for the read, `wf-revoke-twice` for the
-- second logout, the `wf-*-expired-inert` lemmas for the single step).  The
-- flow probes *every* authenticated endpoint with the revoked id, so the
-- claim below composes `wf-logout-invalidates` with `t-access-inert` once,
-- for an arbitrary command carrying the revoked id: it subsumes both lemmas
-- above and is the proof the file's property runs.
--
-- Every lemma here is postulate-free.
--------------------------------------------------------------------------------

-- 17.1 Any authenticated command on the revoked id is `failed-access`

wst-after-logout-inert :
  ∀ S rest sid u vis cmd →
  ts-sess S ≡ (sid , u , false) ∷ rest →
  (sid ≟ₙ sid) ≡ yes refl →
  t-valid? S sid ≡ just (u , vis) →
  t-extract-sid cmd ≡ just sid →
  t-step (proj₁ (t-step S (tc-revoke sid))) cmd ≡
  (proj₁ (t-step S (tc-revoke sid)) , tr-expired)
wst-after-logout-inert S rest sid u vis cmd hsess hsid hvalid hextract =
  trans (cong (λ s → t-step (proj₁ s) cmd)
              (wf-logout-post S rest sid u vis hsess hsid hvalid))
        (trans (t-access-inert (wf-revoked-store S sid u rest)
                               cmd sid hextract
                               (wf-logout-invalidates S sid u rest hsid))
               (cong (λ s → (s , tr-expired))
                     (sym (cong proj₁
                       (wf-logout-post S rest sid u vis hsess hsid hvalid)))))
--------------------------------------------------------------------------------
-- 18. The unknown-users flow over the wire: duplicate signup and unknown
--     follow / unfollow targets
--
-- `tests/unknown_users_flow.rs` drives six endpoints over the local Rocket
-- client against a database *file*: `signup`, `login`, `logout`,
-- `follow-user`, `unfollow-user` and `post-tweet`.  The angle is the name the
-- account table does not hold: a duplicate `signup`, a `follow` and an
-- `unfollow` aimed at a never-registered name, and the precedence between
-- those failures and an expired session (`failed-access` decides first, so a
-- follow of an unknown name over a revoked id answers `expired`).  The wire
-- half of the pipeline is section 10 (`wd-signup`, `wd-login`, `wd-logout`,
-- `wd-follow`, `wd-unfollow`, `wd-post-tweet`), the single-step equations are
-- section 8.6 (`t-register-duplicate`, `t-follow-deviation`, `t-unfollow`,
-- `t-access-inert`, `t-publish-post`), and the sequence-level follow facts are
-- section 14.
--
-- The flow's six endpoints are six of the seven constructors of `WFFollow`
-- (section 14.1 — only `wff-get`, the read, is absent), so the flow's sequence
-- is `wff-seq` and section 14's lemmas apply verbatim:
-- `wf-follow-unregistered-inert`, `wf-follow-expired-inert`,
-- `wf-unfollow-expired-inert`, `wf-follow-success`, `wf-unfollow-success`.
-- This section states what the unknown-users angle adds on top:
--
--   * the duplicate signup's inertness over this flow's sequence
--     (`wff-signup-failed-inert`): `failed-create-account` leaves the whole
--     world — accounts, sessions, posts, edges, timelines and both counters —
--     untouched, so a duplicate `signup` mid-flow changes nothing the rest of
--     the flow reads.  This is the §11 `wf-signup-failed-inert` fact (stated
--     there over the auth flow's `wf-seq`) restated over `wff-seq`; the
--     properties run the same check on the stored rows after every step.
--   * the two id invariants carried across *every* step of the flow.  The
--     properties check, after every step that issues, that the issued session
--     or post id was unused before the step: `wf-fresh` (§11) and
--     `wf-fresh-pid` (§12) on the post-state, with `wf-login-issues-unused`
--     (§11) and `wf-publish-issues-unused` (§12) as the "was unused" half.
--     The preservation lemmas of sections 11 and 12 cover the auth and tweet
--     flows' steps, but not this flow's full set: `wf-fresh` was not proved
--     for `follow`, `unfollow` or `publish`, and `wf-fresh-pid` was not proved
--     for `logout` or `unfollow`.  The three session-id preservation lemmas
--     (`wf-fresh-follow-sess`, `wf-fresh-unfollow-sess`,
--     `wf-fresh-publish-sess`) and the two post-id ones (`wf-fresh-revoke-pid`,
--     `wf-fresh-unfollow-pid`) close those gaps — each step leaves the ids and
--     the counter of the invariant alone on every branch — and the two
--     composition lemmas (`wf-fresh-wff`, `wf-fresh-pid-wff`) fold them, with
--     the sections 11 and 12 lemmas, into "every step of this flow keeps each
--     invariant".  The seventh constructor `wff-get` is covered too: the read
--     never writes the session (`wf-fresh-read-anon-sess`,
--     `wf-fresh-read-auth-sess`), and the section 12 read lemmas cover it for
--     the post ids.
--
-- Every lemma here is postulate-free.
--------------------------------------------------------------------------------

-- 18.1 A duplicate signup leaves the world untouched, over the sequence

-- `failed-create-account`: the second `signup` of a held name is the schema's
-- unique violation, and it stores nothing — not even a counter bump.  Over
-- this flow's sequence, the store the rest of the flow starts from is the one
-- the failed step saw, so the properties' "the stored world equals the
-- modelled one after every step" check holds across a duplicate.
wff-signup-failed-inert :
  ∀ S cs u pw c →
  accs-lookup (ts-accs S) u ≡ just c →
  proj₁ (wff-seq S (wff-signup u pw ∷ cs)) ≡ proj₁ (wff-seq S cs)
wff-signup-failed-inert S cs u pw c h
  with accs-lookup (ts-accs S) u | h
... | just cc | refl = refl

-- 18.2 The id invariants survive the flow's steps
--
-- Each lemma below says that the step leaves the ids and the counter of the
-- invariant alone, on every branch — including the `failed-access` and the
-- unregistered-followee branches, which leave the whole world untouched — so
-- the invariant carries over unchanged.

-- `follow-user`: the success branch writes `ts-fols` only, and the other two
-- branches store nothing.
wf-fresh-follow-sess :
  ∀ S sid followee →
  wf-fresh S → wf-fresh (proj₁ (t-step S (tc-follow sid followee)))
wf-fresh-follow-sess S sid followee hf
  with t-valid? S sid
... | nothing = hf
... | just (u , vis)
  with accs-lookup (ts-accs S) followee
... | nothing = hf
... | just _ = hf

-- `unfollow-user`: both branches write `ts-fols` only (the expired branch
-- stores nothing).
wf-fresh-unfollow-sess :
  ∀ S sid followee →
  wf-fresh S → wf-fresh (proj₁ (t-step S (tc-unfollow sid followee)))
wf-fresh-unfollow-sess S sid followee hf
  with t-valid? S sid
... | nothing = hf
... | just (u , vis) = hf

-- `publish`: every branch writes `ts-posts`, `ts-tls` and `ts-npid` only —
-- the session rows and the session counter are the ones the step saw.
wf-fresh-publish-sess :
  ∀ S sid txt parent →
  wf-fresh S → wf-fresh (proj₁ (t-step S (tc-publish sid txt parent)))
wf-fresh-publish-sess S sid txt parent hf
  with t-valid? S sid
... | nothing = hf
... | just (u , dv)
  with parent
... | nothing = hf
... | just ppid
  with t-can-read? S u ppid
... | false = hf
... | true
  with t-post-at S ppid
... | nothing = hf
... | just ppost = hf

-- `logout`: both branches flip the session row's flag only — `ts-posts` and
-- `ts-npid` are the ones the step saw.
wf-fresh-revoke-pid :
  ∀ S sid →
  wf-fresh-pid S → wf-fresh-pid (proj₁ (t-step S (tc-revoke sid)))
wf-fresh-revoke-pid S sid hf
  with t-valid? S sid
... | nothing = hf
... | just _ = hf

-- `unfollow-user` again, for the other invariant: the same "writes `ts-fols`
-- only" fact.
wf-fresh-unfollow-pid :
  ∀ S sid followee →
  wf-fresh-pid S → wf-fresh-pid (proj₁ (t-step S (tc-unfollow sid followee)))
wf-fresh-unfollow-pid S sid followee hf
  with t-valid? S sid
... | nothing = hf
... | just (u , vis) = hf

-- The two reads, for the session invariant: the read is the seventh
-- `WFFollow` constructor (`wff-get`), the one step the test file does not
-- drive, but the composition below covers it.  The anonymous read leaves the
-- store at `S` on every branch (`t-read-anon`), and the logged-in read leaves
-- it at `S` on every branch (the `tc-read-post` clauses of `t-step`), so
-- `wf-fresh` carries over.
wf-fresh-read-anon-sess :
  ∀ S pid →
  wf-fresh S → wf-fresh (proj₁ (t-step S (tc-read-post nothing pid)))
wf-fresh-read-anon-sess S pid hf
  with t-post-at S pid
... | nothing = hf
... | just p
  with t-is-public-post? p
... | true = hf
... | false = hf

wf-fresh-read-auth-sess :
  ∀ S sid pid →
  wf-fresh S → wf-fresh (proj₁ (t-step S (tc-read-post (just sid) pid)))
wf-fresh-read-auth-sess S sid pid hf
  with t-valid? S sid
... | nothing = hf
... | just (u , vis)
  with t-post-at S pid
... | nothing = hf
... | just p
  with t-can-read-post? S u p
... | false = hf
... | true = hf

-- 18.3 Every step of the flow keeps each invariant
--
-- The composition the properties' freshness check runs: each of the seven
-- constructors of `WFFollow`, discharged by the section 11 or 12 lemma for its
-- command (signup, login, the two reads) or by the section 18.2 lemma above
-- (logout, follow, unfollow, publish).  The read is the one step the test
-- file does not drive, but it is a `WFFollow` constructor, so the composition
-- covers it too, via the two read lemmas of section 18.2.

wf-fresh-wff :
  ∀ S a → wf-fresh S → wf-fresh (proj₁ (t-step S (wff-command a)))
wf-fresh-wff S (wff-signup u pw) hf     = wf-fresh-register S u pw hf
wf-fresh-wff S (wff-login u pw) hf      = wf-fresh-auth S u pw hf
wf-fresh-wff S (wff-logout sid) hf      = wf-fresh-revoke S sid hf
wf-fresh-wff S (wff-follow sid f) hf    = wf-fresh-follow-sess S sid f hf
wf-fresh-wff S (wff-unfollow sid f) hf  = wf-fresh-unfollow-sess S sid f hf
wf-fresh-wff S (wff-publish sid txt) hf = wf-fresh-publish-sess S sid txt nothing hf
wf-fresh-wff S (wff-get msid pid) hf
  with msid
... | nothing = wf-fresh-read-anon-sess S pid hf
... | just sid = wf-fresh-read-auth-sess S sid pid hf

wf-fresh-pid-wff :
  ∀ S a → wf-fresh-pid S → wf-fresh-pid (proj₁ (t-step S (wff-command a)))
wf-fresh-pid-wff S (wff-signup u pw) hf        = wf-fresh-signup S u pw hf
wf-fresh-pid-wff S (wff-login u pw) hf         = wf-fresh-pid-auth S u pw hf
wf-fresh-pid-wff S (wff-logout sid) hf         = wf-fresh-revoke-pid S sid hf
wf-fresh-pid-wff S (wff-follow sid f) hf       = wf-fresh-follow S sid f hf
wf-fresh-pid-wff S (wff-unfollow sid f) hf     = wf-fresh-unfollow-pid S sid f hf
wf-fresh-pid-wff S (wff-publish sid txt) hf    = wf-fresh-publish S sid txt nothing hf
wf-fresh-pid-wff S (wff-get nothing pid) hf    = wf-fresh-read-anon S pid hf
wf-fresh-pid-wff S (wff-get (just sid) pid) hf = wf-fresh-read-auth S sid pid hf

--------------------------------------------------------------------------------
-- 19. Non-followers reading private posts over the wire
--
-- `tests/private_read_flow.rs` drives the private-read surface over the
-- local Rocket client against a database *file*: `signup`, `login`,
-- `logout`, `follow-user`, `unfollow-user`, `post-tweet`, `post-reply`,
-- `delete-tweet`, `get-tweet` (anonymous and logged-in forms),
-- `global-timeline` (anonymous and logged-in forms) and `private-timeline`.
-- The angle is the read the spec's `cant-read-post-private` constructor
-- describes: a reader who does not follow the post's author — anonymous or
-- logged in — reading a `followers-only` post over the wire, and the
-- mutations that move a post across the visibility line: `follow-user`
-- (the read flips to `read-post-logged-in`), `unfollow-user` (it flips
-- back, `cant-read-post-private` again), the `delete-post` tombstone
-- (`cant-read-post-private-deleted`) and the reply that inherits the
-- parent's visibility (`new-reply-private`), which a non-follower of the
-- replier is denied too.
--
-- The wire half of the pipeline is section 10 (`wd-signup`, `wd-login`,
-- `wd-logout`, `wd-follow`, `wd-unfollow`, `wd-post-tweet`,
-- `wd-post-reply`, `wd-delete-tweet`, the two `wd-get-tweet` forms, the
-- two `wd-global-timeline` forms and `wd-private-timeline`).  The
-- single-step equations are section 8.6: `t-follow`, `t-unfollow`,
-- `t-read-post`, `t-read-post-failed`, `t-delete`, `t-publish-reply`,
-- `t-access-inert` — and for the revoked session on a private read,
-- section 17.1's `wst-after-logout-inert` (the `failed-access`-before-
-- visibility precedence: the session is decided first, so a read over a
-- revoked id answers `expired`, not the denial).  This section states
-- what the *flow* adds on top, in the shape the properties drive it:
--
--   * 19.1 the flow's sequence: the ten endpoints are the constructors of
--     `WFPrivateRead`, and `wfr-seq` is the sequence the properties run —
--     the store it leaves, and the answers it gave.
--   * 19.2 the reads are inert: an anonymous or logged-in `get-tweet`
--     leaves the world untouched on every branch (`wfr-read-anon-inert`,
--     `wfr-read-auth-inert`) — the "the stored world equals the modelled
--     one after every step" check on a read step, whatever it answers.
--     This is the §12.2 fact over this flow's sequence.
--   * 19.3 the head answers of the flow's steps: the answers a follow, an
--     unfollow, a delete, a publish and a logged-in read give over the
--     sequence, with the post-state the corresponding §8.6 lemma states
--     (`wfr-follow-answers`, `wfr-unfollow-answers`,
--     `wfr-delete-answers`, `wfr-publish-answers`,
--     `wfr-read-denied-answers`, `wfr-read-returned-answers`).
--   * 19.4 the re-lock: after `follow` then `unfollow` of the author, the
--     post is unreadable again (`wfr-can-read?-after-unfollow-false`) and
--     the read answers `denied` (`wfr-read-after-unfollow-denied`).
--   * 19.5 the unlock and the two post mutations: after a `follow` the
--     read returns the post (`wfr-read-after-follow-returns`); a deleted
--     private post stays denied to everyone, the author included
--     (`wfr-read-after-delete-denied`); and a reply to a private post is
--     private too, denied to a non-follower of the replier
--     (`wfr-read-after-private-reply-denied`).
--
-- Every lemma here is postulate-free.
--------------------------------------------------------------------------------

-- 19.1 The flow's steps
--
-- The endpoints the test drives, as the commands `from-input` assigns: the
-- auth and edge endpoints of sections 11 and 14, the post mutations of
-- section 12, and the three read endpoints.  `wfr-seq` is the sequence the
-- properties run, in the shape of `wft-seq` (§12.1) and `wff-seq` (§14.1).

data WFPrivateRead : Set where
  wfr-signup   : String → String → WFPrivateRead
  wfr-login    : String → String → WFPrivateRead
  wfr-logout   : Nat → WFPrivateRead
  wfr-follow   : Nat → String → WFPrivateRead
  wfr-unfollow : Nat → String → WFPrivateRead
  wfr-publish  : Nat → String → Maybe Nat → WFPrivateRead
  wfr-delete   : Nat → Nat → WFPrivateRead
  wfr-get      : Maybe Nat → Nat → WFPrivateRead
  wfr-global   : Maybe Nat → Nat → WFPrivateRead
  wfr-personal : Nat → Nat → WFPrivateRead

wfr-command : WFPrivateRead → TCommand
wfr-command (wfr-signup u pw)       = tc-register u pw
wfr-command (wfr-login u pw)        = tc-auth u pw
wfr-command (wfr-logout sid)        = tc-revoke sid
wfr-command (wfr-follow sid f)      = tc-follow sid f
wfr-command (wfr-unfollow sid f)    = tc-unfollow sid f
wfr-command (wfr-publish sid txt p) = tc-publish sid txt p
wfr-command (wfr-delete sid pid)    = tc-delete sid pid
wfr-command (wfr-get msid pid)      = tc-read-post msid pid
wfr-command (wfr-global msid n)     = tc-global msid n
wfr-command (wfr-personal sid n)    = tc-personal sid n

wfr-seq : TStore → List WFPrivateRead → TStore × List TResult
wfr-seq S []         = (S , [])
wfr-seq S (a ∷ cs) with t-step S (wfr-command a)
... | (S′ , r) with wfr-seq S′ cs
...   | (S″ , rs) = (S″ , r ∷ rs)

-- 19.2 A read leaves the world untouched
--
-- Every branch of the read-post dispatcher leaves the store alone
-- (`t-read-anon` and the `tc-read-post` clauses of `t-step`), so over the
-- sequence the store the rest of the flow starts from is the one the read
-- saw — whatever the read answers: the public post returned, the private
-- one denied, the session expired.

wfr-read-anon-inert :
  ∀ S cs pid →
  proj₁ (wfr-seq S (wfr-get nothing pid ∷ cs)) ≡ proj₁ (wfr-seq S cs)
wfr-read-anon-inert S cs pid
  with t-post-at S pid
... | nothing = refl
... | just p
  with t-is-public-post? p
... | true  = refl
... | false = refl

wfr-read-auth-inert :
  ∀ S cs sid pid →
  proj₁ (wfr-seq S (wfr-get (just sid) pid ∷ cs)) ≡ proj₁ (wfr-seq S cs)
wfr-read-auth-inert S cs sid pid
  with t-valid? S sid
... | nothing = refl
... | just (u , vis)
  with t-post-at S pid
... | nothing = refl
... | just p
  with t-can-read-post? S u p
... | false = refl
... | true = refl

-- 19.3 The head answers of the flow's steps
--
-- The equations the composed lemmas of 19.4 and 19.5 rewrite with: the
-- answers the flow's mutating steps and its logged-in read give over the
-- sequence, with the post-state the corresponding §8.6 lemma
-- (`t-follow`, `t-unfollow`, `t-delete`, `t-publish-reply`,
-- `t-read-post`) states.  Each drives the dispatcher's checks on the head
-- command — the same terms, in the same order, as `t-step`'s clause drives
-- them — and closes by reduction.  The read lemmas leave the store at `S`
-- on every branch, which is what makes 19.2's inertness hold for them too.

wfr-follow-answers :
  ∀ S cs sid followee u vis c →
  t-valid? S sid ≡ just (u , vis) →
  accs-lookup (ts-accs S) followee ≡ just c →
  proj₂ (wfr-seq S (wfr-follow sid followee ∷ cs)) ≡
  tr-success ∷
  proj₂ (wfr-seq (tstore (ts-accs S) (ts-posts S) (ts-sess S)
                         (t-add-fol (ts-fols S) u followee)
                         (ts-tls S) (ts-npid S) (ts-nsid S))
                 cs)
wfr-follow-answers S cs sid followee u vis c h hacc
  with t-valid? S sid | h
... | just (u' , vis') | refl
  with accs-lookup (ts-accs S) followee | hacc
... | just c' | refl = refl

wfr-unfollow-answers :
  ∀ S cs sid followee u vis →
  t-valid? S sid ≡ just (u , vis) →
  proj₂ (wfr-seq S (wfr-unfollow sid followee ∷ cs)) ≡
  tr-success ∷
  proj₂ (wfr-seq (tstore (ts-accs S) (ts-posts S) (ts-sess S)
                         (t-remove-fol (ts-fols S) u followee)
                         (ts-tls S) (ts-npid S) (ts-nsid S))
                 cs)
wfr-unfollow-answers S cs sid followee u vis h
  with t-valid? S sid | h
... | just (u' , vis') | refl = refl

wfr-delete-answers :
  ∀ S cs sid pid u vis p (q : tp-author p ≡ u) →
  t-valid? S sid ≡ just (u , vis) →
  t-post-at S pid ≡ just p →
  (tp-author p ≟ₛ u) ≡ yes q →
  proj₂ (wfr-seq S (wfr-delete sid pid ∷ cs)) ≡
  tr-success ∷
  proj₂ (wfr-seq (tstore (ts-accs S)
                         (t-update-post (λ r → record r { tp-status = deleted }) pid (ts-posts S))
                         (ts-sess S) (ts-fols S) (ts-tls S) (ts-npid S) (ts-nsid S))
                 cs)
wfr-delete-answers S cs sid pid u vis p q h hpa hq
  with t-valid? S sid | h
... | just (u' , vis') | refl
  with t-post-at S pid | hpa
... | just p' | refl
  with tp-author p ≟ₛ u | hq
... | yes _ | refl = refl

wfr-publish-answers :
  ∀ S cs sid txt ppid u dv ppost →
  t-valid? S sid ≡ just (u , dv) →
  t-can-read? S u ppid ≡ true →
  t-post-at S ppid ≡ just ppost →
  proj₂ (wfr-seq S (wfr-publish sid txt (just ppid) ∷ cs)) ≡
  tr-created-post (ts-npid S) ∷
  proj₂ (wfr-seq (tstore (ts-accs S)
                         (tpost (ts-npid S) u txt (t-reply-vis dv (tp-vis ppost))
                                live [] [] (just ppid)
                          ∷ t-update-post (λ pp → record pp { tp-replies = (ts-npid S) ∷ tp-replies pp })
                                          ppid (ts-posts S))
                         (ts-sess S) (ts-fols S) ((ts-npid S) ∷ ts-tls S)
                         (suc (ts-npid S)) (ts-nsid S))
                 cs)
wfr-publish-answers S cs sid txt ppid u dv ppost h hcr hpa
  with t-valid? S sid | h
... | just (u' , dv') | refl
  with t-can-read? S u ppid | hcr
... | true | refl
  with t-post-at S ppid | hpa
... | just ppost' | refl = refl

wfr-read-denied-answers :
  ∀ S cs sid pid u vis p →
  t-valid? S sid ≡ just (u , vis) →
  t-post-at S pid ≡ just p →
  t-can-read-post? S u p ≡ false →
  proj₂ (wfr-seq S (wfr-get (just sid) pid ∷ cs)) ≡
  tr-denied ∷ proj₂ (wfr-seq S cs)
wfr-read-denied-answers S cs sid pid u vis p h hpa hcr
  with t-valid? S sid | h
... | just (u' , vis') | refl
  with t-post-at S pid | hpa
... | just p' | refl
  with t-can-read-post? S u p | hcr
... | false | refl = refl

wfr-read-returned-answers :
  ∀ S cs sid pid u vis p →
  t-valid? S sid ≡ just (u , vis) →
  t-post-at S pid ≡ just p →
  t-can-read-post? S u p ≡ true →
  proj₂ (wfr-seq S (wfr-get (just sid) pid ∷ cs)) ≡
  t-return p ∷ proj₂ (wfr-seq S cs)
wfr-read-returned-answers S cs sid pid u vis p h hpa hcr
  with t-valid? S sid | h
... | just (u' , vis') | refl
  with t-post-at S pid | hpa
... | just p' | refl
  with t-can-read-post? S u p | hcr
... | true | refl = refl

-- `t-valid?` is a function of the session table `ts-sess` and the account
-- table `ts-accs` alone — its body is two `with`s, a `sess-lookup` of
-- `ts-sess` and an `accs-lookup` of `ts-accs`.  Every step of the flows below
-- rewrites some *other* field (the follow edges, the post table, the
-- timeline, the counters) and keeps `ts-accs` and `ts-sess`, so the session
-- decision is untouched by them.  The composed lemmas of 19.4–19.5 read after
-- such a step: the dispatcher checks the session on the rewritten store, and
-- the conversion checker compares two stores field by field and gets stuck on
-- the rewritten field instead of unfolding `t-valid?`.  These lemmas give the
-- equality the two stores therefore satisfy, by driving the session decision —
-- the rewritten fields are never read, so both sides case-split on the same
-- lookup — and the composed lemmas transport the pre-step validity along it
-- with `trans`.
wfr-valid-other-fields-inert :
  ∀ S posts fols tls npid nsid sid →
  t-valid? (tstore (ts-accs S) posts (ts-sess S) fols tls npid nsid) sid ≡
  t-valid? S sid
wfr-valid-other-fields-inert S posts fols tls npid nsid sid
  with sess-lookup (ts-sess S) sid
... | nothing = refl
... | just (a , true) = refl
... | just (a , false)
  with accs-lookup (ts-accs S) a
... | nothing = refl
... | just (pw , vis) = refl

-- `t-post-at` reads only the post table (`t-post-at S pid = posts-lookup
-- (ts-posts S) pid`).  `follow-user` and `unfollow-user` rewrite `ts-fols`
-- alone, so a read that follows them looks the post up in an unchanged post
-- table; this is the equality that transports the pre-step lookup along.
wfr-post-at-fols-inert :
  ∀ S fols pid →
  t-post-at (tstore (ts-accs S) (ts-posts S) (ts-sess S) fols
             (ts-tls S) (ts-npid S) (ts-nsid S)) pid ≡
  t-post-at S pid
wfr-post-at-fols-inert S fols pid
  with posts-lookup (ts-posts S) pid
... | nothing = refl
... | just p = refl

-- 19.4 The re-lock: follow-then-unfollow restores the denial
--
-- `follow-user` adds the edge (`add-follower`), `unfollow-user` takes it
-- out again (`remove-follower`), and the post is `followers-only` with the
-- author on the other side: the read is `cant-read-post-private` again.
-- The decision lemma drives `t-add-fol`'s and `t-remove-fol`'s set-like
-- decision on a *fresh* edge — the one the flow's follow just added and
-- the unfollow must take back out — with the string decisions the schema's
-- primary key makes: `(u ≟ₛ u)` and `(author ≟ₛ author)` are `yes`, the
-- §11.4 shape for a variable username.

-- With the edge back out, the post is unreadable again: the store is the
-- one the follow-then-unfollow leaves, and `t-can-read-post?` decides
-- `false` on it — `followers-only` with the reader not following the
-- author.
wfr-can-read?-after-unfollow-false :
  ∀ S u author p →
  tp-author p ≡ author →
  tp-vis p ≡ followers-only →
  fol-∈? (u , author) (ts-fols S) ≡ false →
  (u ≟ₛ u) ≡ yes refl →
  (author ≟ₛ author) ≡ yes refl →
  t-can-read-post? (tstore (ts-accs S) (ts-posts S) (ts-sess S)
                           (t-remove-fol (t-add-fol (ts-fols S) u author) u author)
                           (ts-tls S) (ts-npid S) (ts-nsid S)) u p ≡ false
-- The proof drives the set-like decisions in the order the store hides
-- them — `t-add-fol`'s membership (the edge is fresh), then `t-remove-fol`'s
-- head match on the edge just added — and closes the `followers-only`
-- branch by transporting `hfol` along `tp-author p ≡ author` with `subst`:
-- the author sits under the `with`-lambda of the stuck `t-can-read-post?`,
-- where a `rewrite` cannot reach it (the §12.4 `subst` shape).
wfr-can-read?-after-unfollow-false S u author p hpa hvis hfol huu haa
  with tp-status p
... | deleted = refl
... | live
  with tp-vis p | hvis
... | followers-only | refl
  with fol-∈? (u , author) (ts-fols S) | hfol
... | false | refl
  with u ≟ₛ u | huu
... | yes _ | refl
  with author ≟ₛ author | haa
... | yes _ | refl =
    subst (λ z → t-follows (tstore (ts-accs S) (ts-posts S) (ts-sess S)
                                   (ts-fols S) (ts-tls S) (ts-npid S) (ts-nsid S))
                   u z ≡ false)
          (sym hpa) hfol

-- The composed re-lock over the sequence: a `follow` of the author, an
-- `unfollow`, then a logged-in read of the post — the answers are
-- `success`, `success`, `denied` (`cant-read-post-private`), and the rest
-- of the flow runs on the store the follow-then-unfollow leaves.  The
-- followee's registration is the schema's foreign key (`t-follow`'s
-- premise — the documented deviation the §8.6 lemma states); the read's
-- denial is decided on the post in hand (`t-read-post-failed` via
-- `wfr-read-denied-answers`).
wfr-read-after-unfollow-denied :
  ∀ S cs sid u vis author ppid p →
  t-valid? S sid ≡ just (u , vis) →
  (∃[ c ] accs-lookup (ts-accs S) author ≡ just c) →
  t-post-at S ppid ≡ just p →
  tp-author p ≡ author →
  tp-vis p ≡ followers-only →
  fol-∈? (u , author) (ts-fols S) ≡ false →
  (u ≟ₛ u) ≡ yes refl →
  (author ≟ₛ author) ≡ yes refl →
  proj₂ (wfr-seq S (wfr-follow sid author ∷
                    wfr-unfollow sid author ∷
                    wfr-get (just sid) ppid ∷ cs)) ≡
  tr-success ∷ tr-success ∷ tr-denied ∷
  proj₂ (wfr-seq (tstore (ts-accs S) (ts-posts S) (ts-sess S)
                         (t-remove-fol (t-add-fol (ts-fols S) u author) u author)
                         (ts-tls S) (ts-npid S) (ts-nsid S))
                 cs)
wfr-read-after-unfollow-denied S cs sid u vis author ppid p h hacc hpa hauth hvis hfol huu haa
  rewrite wfr-follow-answers S (wfr-unfollow sid author ∷ wfr-get (just sid) ppid ∷ cs)
                              sid author u vis (proj₁ hacc) h (proj₂ hacc)
  rewrite wfr-unfollow-answers
            (tstore (ts-accs S) (ts-posts S) (ts-sess S)
                    (t-add-fol (ts-fols S) u author)
                    (ts-tls S) (ts-npid S) (ts-nsid S))
            (wfr-get (just sid) ppid ∷ cs) sid author u vis
            (trans (wfr-valid-other-fields-inert S (ts-posts S)
                    (t-add-fol (ts-fols S) u author) (ts-tls S) (ts-npid S)
                    (ts-nsid S) sid)
                   h)
  rewrite wfr-read-denied-answers
            (tstore (ts-accs S) (ts-posts S) (ts-sess S)
                    (t-remove-fol (t-add-fol (ts-fols S) u author) u author)
                    (ts-tls S) (ts-npid S) (ts-nsid S))
            cs sid ppid u vis p
            (trans (wfr-valid-other-fields-inert S (ts-posts S)
                    (t-remove-fol (t-add-fol (ts-fols S) u author) u author)
                    (ts-tls S) (ts-npid S) (ts-nsid S) sid)
                   h)
            (trans (wfr-post-at-fols-inert S
                    (t-remove-fol (t-add-fol (ts-fols S) u author) u author)
                    ppid)
                   hpa)
            (wfr-can-read?-after-unfollow-false S u author p hauth hvis hfol huu haa)
  = refl

-- 19.5 The unlock and the two post mutations
--
-- The mirror of 19.4: `follow-user` adds the edge, and the post —
-- `followers-only`, live, the author on the other side — is readable
-- (`read-post-logged-in`): the read returns the post with its author,
-- text, like count and reply list (`t-return`).

-- A fresh follow puts the edge in the set: `t-add-fol`'s membership decision
-- is `false` (the edge was absent), so it conses the edge on, and `fol-∈?`'s
-- head match on the very edge just added decides `true`.  Driven on the two
-- `≟ₛ` decisions the store hides.
wfr-fresh-edge-present :
  ∀ S u author →
  fol-∈? (u , author) (ts-fols S) ≡ false →
  (u ≟ₛ u) ≡ yes refl →
  (author ≟ₛ author) ≡ yes refl →
  fol-∈? (u , author) (t-add-fol (ts-fols S) u author) ≡ true
wfr-fresh-edge-present S u author hfol huu haa
  with fol-∈? (u , author) (ts-fols S) | hfol
... | false | refl
  with u ≟ₛ u | huu
... | yes _ | refl
  with author ≟ₛ author | haa
... | yes _ | refl = refl

wfr-can-read?-after-follow-true :
  ∀ S u author p →
  tp-status p ≡ live →
  tp-author p ≡ author →
  tp-vis p ≡ followers-only →
  fol-∈? (u , author) (ts-fols S) ≡ false →
  (u ≟ₛ u) ≡ yes refl →
  (author ≟ₛ author) ≡ yes refl →
  t-can-read-post? (tstore (ts-accs S) (ts-posts S) (ts-sess S)
                           (t-add-fol (ts-fols S) u author)
                           (ts-tls S) (ts-npid S) (ts-nsid S)) u p ≡ true
-- The `followers-only`/live branch decides `t-follows` on the store the
-- follow leaves; the author sits under `fol-∈?`'s argument, where a `rewrite`
-- cannot reach it, so the fresh-edge fact is transported along `tp-author p ≡
-- author` with `subst` (the §12.4 shape), as in 19.4.
wfr-can-read?-after-follow-true S u author p hstatus hpa hvis hfol huu haa
  with tp-status p | hstatus
... | live | refl
  with tp-vis p | hvis
... | followers-only | refl =
    subst (λ z → fol-∈? (u , z) (t-add-fol (ts-fols S) u author) ≡ true)
          (sym hpa)
          (wfr-fresh-edge-present S u author hfol huu haa)

wfr-read-after-follow-returns :
  ∀ S cs sid u vis author ppid p →
  t-valid? S sid ≡ just (u , vis) →
  (∃[ c ] accs-lookup (ts-accs S) author ≡ just c) →
  t-post-at S ppid ≡ just p →
  tp-status p ≡ live →
  tp-author p ≡ author →
  tp-vis p ≡ followers-only →
  fol-∈? (u , author) (ts-fols S) ≡ false →
  (u ≟ₛ u) ≡ yes refl →
  (author ≟ₛ author) ≡ yes refl →
  proj₂ (wfr-seq S (wfr-follow sid author ∷ wfr-get (just sid) ppid ∷ cs)) ≡
  tr-success ∷ t-return p ∷
  proj₂ (wfr-seq (tstore (ts-accs S) (ts-posts S) (ts-sess S)
                         (t-add-fol (ts-fols S) u author)
                         (ts-tls S) (ts-npid S) (ts-nsid S))
                 cs)
wfr-read-after-follow-returns S cs sid u vis author ppid p h hacc hpa hstatus hauth hvis hfol huu haa
  rewrite wfr-follow-answers S (wfr-get (just sid) ppid ∷ cs) sid author u vis (proj₁ hacc) h (proj₂ hacc)
  rewrite wfr-read-returned-answers
            (tstore (ts-accs S) (ts-posts S) (ts-sess S)
                    (t-add-fol (ts-fols S) u author)
                    (ts-tls S) (ts-npid S) (ts-nsid S))
            cs sid ppid u vis p
            (trans (wfr-valid-other-fields-inert S (ts-posts S)
                    (t-add-fol (ts-fols S) u author) (ts-tls S) (ts-npid S)
                    (ts-nsid S) sid)
                   h)
            (trans (wfr-post-at-fols-inert S
                    (t-add-fol (ts-fols S) u author) ppid)
                   hpa)
            (wfr-can-read?-after-follow-true S u author p hstatus hauth hvis hfol huu haa)
  = refl

-- The tombstone: a deleted post is unreadable whatever its visibility or
-- the reader's edges (`t-can-read-post?` decides `deleted` first), so the
-- author's own `delete-post` followed by a read is `denied` —
-- `cant-read-post-private-deleted`.  The post-lookup after the status flip
-- is stuck for a variable id list — the schema keeps the row and flips its
-- status — so the lookup's answer is a hypothesis, the §12.5 shape (the
-- test's model reads the tombstone row the same way).
wfr-can-read?-deleted :
  ∀ S u p →
  tp-status p ≡ deleted →
  t-can-read-post? S u p ≡ false
wfr-can-read?-deleted S u p hdel
  with tp-status p | hdel
... | deleted | refl = refl

wfr-read-after-delete-denied :
  ∀ S cs sid u vis pid p pdel (q : tp-author p ≡ u) →
  t-valid? S sid ≡ just (u , vis) →
  t-post-at S pid ≡ just p →
  (tp-author p ≟ₛ u) ≡ yes q →
  t-post-at (tstore (ts-accs S)
                    (t-update-post (λ r → record r { tp-status = deleted }) pid (ts-posts S))
                    (ts-sess S) (ts-fols S) (ts-tls S) (ts-npid S) (ts-nsid S)) pid ≡ just pdel →
  tp-status pdel ≡ deleted →
  proj₂ (wfr-seq S (wfr-delete sid pid ∷ wfr-get (just sid) pid ∷ cs)) ≡
  tr-success ∷ tr-denied ∷
  proj₂ (wfr-seq (tstore (ts-accs S)
                         (t-update-post (λ r → record r { tp-status = deleted }) pid (ts-posts S))
                         (ts-sess S) (ts-fols S) (ts-tls S) (ts-npid S) (ts-nsid S))
                 cs)
wfr-read-after-delete-denied S cs sid u vis pid p pdel q h hpa hq hbridge hdel
  rewrite wfr-delete-answers S (wfr-get (just sid) pid ∷ cs) sid pid u vis p q h hpa hq
  rewrite wfr-read-denied-answers
            (tstore (ts-accs S)
                    (t-update-post (λ r → record r { tp-status = deleted }) pid (ts-posts S))
                    (ts-sess S) (ts-fols S) (ts-tls S) (ts-npid S) (ts-nsid S))
            cs sid pid u vis pdel
            (trans (wfr-valid-other-fields-inert S
                    (t-update-post (λ r → record r { tp-status = deleted }) pid (ts-posts S))
                    (ts-fols S) (ts-tls S) (ts-npid S) (ts-nsid S) sid)
                   h)
            hbridge
            (wfr-can-read?-deleted _ u pdel hdel)
  = refl

-- The private reply: a reply to a `followers-only` parent is
-- `followers-only` too (`new-reply-private` — `t-reply-vis` forces it),
-- and a reader who does not follow the *replier* is denied the reply
-- (`cant-read-post-private` on the new row).  The reply row is the one
-- `t-publish-reply` stores under the counter's id; the post-lookup that
-- finds it is stuck for a variable store, so the decision
-- `(ts-npid S ≟ₙ ts-npid S)` is a hypothesis — the §12.5 shape.
wfr-post-at-after-reply :
  ∀ S u txt dv ppid →
  (ts-npid S ≟ₙ ts-npid S) ≡ yes refl →
  t-post-at (tstore (ts-accs S)
                    (tpost (ts-npid S) u txt dv live [] [] (just ppid)
                    ∷ t-update-post (λ pp → record pp { tp-replies = (ts-npid S) ∷ tp-replies pp })
                                    ppid (ts-posts S))
                    (ts-sess S) (ts-fols S) ((ts-npid S) ∷ ts-tls S)
                    (suc (ts-npid S)) (ts-nsid S)) (ts-npid S) ≡
  just (tpost (ts-npid S) u txt dv live [] [] (just ppid))
wfr-post-at-after-reply S u txt dv ppid hlookup
  with ts-npid S ≟ₙ ts-npid S | hlookup
... | yes _ | refl = refl

-- A reply's visibility when the parent is `followers-only`: `t-reply-vis`
-- forces it, whatever the replier's default is.
wfr-reply-followers-only-vis :
  ∀ dv ppost →
  tp-vis ppost ≡ followers-only →
  t-reply-vis dv (tp-vis ppost) ≡ followers-only
wfr-reply-followers-only-vis dv ppost hvis
  with tp-vis ppost | hvis
... | followers-only | refl = refl

-- A live `followers-only` post whose author the reader does not follow is
-- unreadable — the denial `cant-read-post-private` states, on any store
-- and any post in hand.
wfr-can-read?-after-private-reply-false :
  ∀ S v w p →
  tp-status p ≡ live →
  tp-author p ≡ w →
  tp-vis p ≡ followers-only →
  t-follows S v w ≡ false →
  t-can-read-post? S v p ≡ false
wfr-can-read?-after-private-reply-false S v w p hstatus hauth hvis hfol
  with tp-status p | hstatus
... | live | refl
  with tp-vis p | hvis
... | followers-only | refl =
    subst (λ z → t-follows S v z ≡ false) (sym hauth) hfol

-- The composed private-reply denial over the sequence: the replier `w`
-- (who can read the parent) publishes under it, and the non-follower `v`
-- of `w` reads the reply — `created-post` for the reply's id, then
-- `denied` on the read, and the rest of the flow runs on the store the
-- publish leaves.
wfr-read-after-private-reply-denied :
  ∀ S cs wsid vsid w v dv dvv txt ppid ppost →
  t-valid? S wsid ≡ just (w , dv) →
  t-can-read? S w ppid ≡ true →
  t-post-at S ppid ≡ just ppost →
  tp-vis ppost ≡ followers-only →
  (ts-npid S ≟ₙ ts-npid S) ≡ yes refl →
  t-valid? S vsid ≡ just (v , dvv) →
  t-follows S v w ≡ false →
  proj₂ (wfr-seq S (wfr-publish wsid txt (just ppid) ∷
                    wfr-get (just vsid) (ts-npid S) ∷ cs)) ≡
  tr-created-post (ts-npid S) ∷ tr-denied ∷
  proj₂ (wfr-seq (tstore (ts-accs S)
                         (tpost (ts-npid S) w txt (t-reply-vis dv (tp-vis ppost))
                                live [] [] (just ppid)
                          ∷ t-update-post (λ pp → record pp { tp-replies = (ts-npid S) ∷ tp-replies pp })
                                          ppid (ts-posts S))
                         (ts-sess S) (ts-fols S) ((ts-npid S) ∷ ts-tls S)
                         (suc (ts-npid S)) (ts-nsid S))
                 cs)
wfr-read-after-private-reply-denied S cs wsid vsid w v dv dvv txt ppid ppost hw hcr hpa hvis hlookup hv hnf
  rewrite wfr-publish-answers S (wfr-get (just vsid) (ts-npid S) ∷ cs) wsid txt ppid w dv ppost hw hcr hpa
  rewrite wfr-read-denied-answers
            (tstore (ts-accs S)
                    (tpost (ts-npid S) w txt (t-reply-vis dv (tp-vis ppost))
                           live [] [] (just ppid)
                    ∷ t-update-post (λ pp → record pp { tp-replies = (ts-npid S) ∷ tp-replies pp })
                                    ppid (ts-posts S))
                    (ts-sess S) (ts-fols S) ((ts-npid S) ∷ ts-tls S)
                    (suc (ts-npid S)) (ts-nsid S))
            cs vsid (ts-npid S) v dvv
            (tpost (ts-npid S) w txt (t-reply-vis dv (tp-vis ppost)) live [] [] (just ppid))
            (trans (wfr-valid-other-fields-inert S
                    (tpost (ts-npid S) w txt (t-reply-vis dv (tp-vis ppost))
                           live [] [] (just ppid)
                         ∷ t-update-post (λ pp → record pp { tp-replies = (ts-npid S) ∷ tp-replies pp })
                                         ppid (ts-posts S))
                    (ts-fols S) ((ts-npid S) ∷ ts-tls S)
                    (suc (ts-npid S)) (ts-nsid S) vsid)
                   hv)
            (wfr-post-at-after-reply S w txt (t-reply-vis dv (tp-vis ppost)) ppid hlookup)
            (wfr-can-read?-after-private-reply-false
               _ v w (tpost (ts-npid S) w txt (t-reply-vis dv (tp-vis ppost)) live [] [] (just ppid))
               refl refl (wfr-reply-followers-only-vis dv ppost hvis) hnf)
  = refl

--------------------------------------------------------------------------------
-- 20. Liking private posts over the wire
--
-- `tests/private_like_flow.rs` drives the like surface over the local
-- Rocket client against a database *file*: `signup`, `login`, `logout`,
-- `follow-user`, `unfollow-user`, `post-tweet`, `post-reply`,
-- `delete-tweet`, `like-tweet`, `unlike-tweet`, `get-tweet` (anonymous and
-- logged-in forms), `global-timeline` (anonymous and logged-in forms) and
-- `private-timeline`.  The angle is the `Step` constructors the spec's
-- `like-post` / `failed-like-post` (`Twitter.agda:587`) and `unlike-post` /
-- `failed-unlike-post` (`:621`) describe: a `ValidSession` + `CanReadPost`
-- gate on the like of a `followers-only` post, and the like count
-- `return-post` (`:362`) exposes as `length likes` — observed as the follow
-- edges move: `follow-user` unlocks the like (`add-follower`),
-- `unfollow-user` re-locks it and the unlike is denied (`failed-unlike-post`
-- leaves the like row behind), `delete-post` tombstones the post for
-- everyone, prior likers included, and a reply to a private parent inherits
-- the parent's visibility (`new-reply-private`), denying the like to the
-- replier's non-followers.
--
-- The wire half of the pipeline is section 10 (`wd-like`, `wd-unlike`
-- decode the two-line bodies to `like` and `unlike`, over the section 9
-- numeric decoder `rt-num2`).  The single-step equations are section 8.6:
-- `t-like` (`like-post`), `t-unlike` (`unlike-post`), `t-like-failed` /
-- `t-unlike-failed` (`failed-like-post`, `failed-unlike-post`),
-- `t-read-post` (`return-post`'s `length likes`), `t-follow`,
-- `t-unfollow`, `t-delete`, `t-publish-reply`, `t-access-inert`
-- (`failed-access`).  The like-list deduplication — a double like stores
-- one row, an unlike of an absent liker stores nothing — is section 5's
-- (`likes_primary_key_is_unique`), not a fact about `t-add-like` /
-- `t-remove-like` for abstract usernames, whose string comparisons are
-- stuck (section 8.6's convention).  This section states what the *flow*
-- adds on top, in the shape the properties drive it:
--
--   * 20.1 the flow's sequence: the twelve endpoints are the constructors
--     of `WFLike`, and `wfl-seq` is the sequence the properties run — the
--     store it leaves, and the answers it gave.
--   * 20.2 the head answers of the flow's steps, over the sequence:
--     `wfl-follow-answers`, `wfl-unfollow-answers`, `wfl-delete-answers`,
--     `wfl-publish-answers`, `wfl-like-answers`, `wfl-unlike-answers`,
--     `wfl-like-expired-answers`, `wfl-unlike-expired-answers`,
--     `wfl-read-denied-answers`, `wfl-read-returned-answers`,
--     `wfl-global-answers`, `wfl-global-anon-answers`,
--     `wfl-global-expired-answers`, `wfl-personal-answers`,
--     `wfl-personal-expired-answers`.
--   * 20.3 the world-untouched clauses over the sequence: a denied or
--     expired like or unlike leaves the world untouched
--     (`wfl-like-denied-inert`, `wfl-like-expired-inert`,
--     `wfl-unlike-denied-inert`, `wfl-unlike-expired-inert`) — the
--     `failed-like-post` / `failed-unlike-post` / `failed-access`
--     constructors observed over a sequence, the §13.2 fact for this flow.
--   * 20.4 the post-state of a successful like / unlike, over the
--     sequence: the like list gains or loses the session's user and no
--     other part of the world moves (`wfl-like-update`,
--     `wfl-unlike-update`) — `like-post` / `unlike-post`'s "unchanged"
--     clauses composed with the rest of the flow.
--   * 20.5 the decisions driving the denials, the pid-based `t-can-read?`
--     the dispatcher checks: after a fresh follow (`wfl-can-read?-after-
--     follow-true`), after a follow-then-unfollow re-lock
--     (`wfl-can-read?-after-unfollow-false`, with the edge-set facts
--     `wfl-fol-after-relock-false` and `wfl-relock-restores-fols`), on a
--     tombstone (`wfl-can-read?-deleted-false`), and on a private reply
--     (`wfl-can-read?-private-reply-false` / `-true`); plus the post-based
--     forms the read branch drives on the looked-up post
--     (`wfl-can-read?-followed-true`, `wfl-can-read?-relocked-false`).
--   * 20.6 the composed sequences the fixed tests run: a like after a
--     follow succeeds and the read carries the count
--     (`wfl-like-after-follow-success`); a like then an unlike returns the
--     post to its unliked form (`wfl-like-then-unlike`); a like, then an
--     unfollow, then an unlike is denied and the row persists
--     (`wfl-unlike-after-unfollow-denied`); a re-lock then a re-follow
--     unlocks the read again (`wfl-read-after-relock-refollow-returns`);
--     a like of a tombstone is denied (`wfl-like-after-delete-denied`);
--     and a like of a private reply is denied to the replier's
--     non-followers and allowed to their followers
--     (`wfl-like-after-private-reply-denied`,
--     `wfl-like-after-private-reply-success`).
--
-- Every lemma here is postulate-free.
--------------------------------------------------------------------------------

-- 20.1 The flow's steps
--
-- The endpoints the test drives, as the commands `from-input` assigns: the
-- auth and edge endpoints of sections 11 and 14, the post mutations of
-- section 12, the two like endpoints of section 13 (`tc-like`, `tc-unlike`
-- are what `wd-like` / `wd-unlike` decode the two-line bodies to), and the
-- three reads the like counts show up in.  `wfl-seq` is the sequence the
-- properties run, in the shape of `wfr-seq` (§19.1) and `wfm-seq` (§13.1).

data WFLike : Set where
  wfl-signup   : String → String → WFLike
  wfl-login    : String → String → WFLike
  wfl-logout   : Nat → WFLike
  wfl-follow   : Nat → String → WFLike
  wfl-unfollow : Nat → String → WFLike
  wfl-publish  : Nat → String → Maybe Nat → WFLike
  wfl-delete   : Nat → Nat → WFLike
  wfl-like     : Nat → Nat → WFLike
  wfl-unlike   : Nat → Nat → WFLike
  wfl-get      : Maybe Nat → Nat → WFLike
  wfl-global   : Maybe Nat → Nat → WFLike
  wfl-personal : Nat → Nat → WFLike

wfl-command : WFLike → TCommand
wfl-command (wfl-signup u pw)       = tc-register u pw
wfl-command (wfl-login u pw)        = tc-auth u pw
wfl-command (wfl-logout sid)        = tc-revoke sid
wfl-command (wfl-follow sid f)      = tc-follow sid f
wfl-command (wfl-unfollow sid f)    = tc-unfollow sid f
wfl-command (wfl-publish sid txt p) = tc-publish sid txt p
wfl-command (wfl-delete sid pid)    = tc-delete sid pid
wfl-command (wfl-like sid pid)      = tc-like sid pid
wfl-command (wfl-unlike sid pid)    = tc-unlike sid pid
wfl-command (wfl-get msid pid)      = tc-read-post msid pid
wfl-command (wfl-global msid n)     = tc-global msid n
wfl-command (wfl-personal sid n)    = tc-personal sid n

wfl-seq : TStore → List WFLike → TStore × List TResult
wfl-seq S []         = (S , [])
wfl-seq S (a ∷ cs) with t-step S (wfl-command a)
... | (S′ , r) with wfl-seq S′ cs
...   | (S″ , rs) = (S″ , r ∷ rs)

-- 20.2 The head answers of the flow's steps
--
-- The equations the composed lemmas of 20.6 rewrite with: the answers the
-- flow's mutating steps and its reads give over the sequence, with the
-- post-state the corresponding §8.6 lemma (`t-follow`, `t-unfollow`,
-- `t-delete`, `t-publish-reply`, `t-like`, `t-unlike`, `t-read-post`,
-- `t-timelines*`) states.  Each drives the dispatcher's checks on the head
-- command — the same terms, in the same order, as `t-step`'s clause drives
-- them — and closes by reduction.  The read and timeline lemmas leave the
-- store at `S` on every branch, which is what the §19.2 inertness facts
-- extend to them.

wfl-follow-answers :
  ∀ S cs sid followee u vis c →
  t-valid? S sid ≡ just (u , vis) →
  accs-lookup (ts-accs S) followee ≡ just c →
  proj₂ (wfl-seq S (wfl-follow sid followee ∷ cs)) ≡
  tr-success ∷
  proj₂ (wfl-seq (tstore (ts-accs S) (ts-posts S) (ts-sess S)
                         (t-add-fol (ts-fols S) u followee)
                         (ts-tls S) (ts-npid S) (ts-nsid S))
                 cs)
wfl-follow-answers S cs sid followee u vis c h hacc
  with t-valid? S sid | h
... | just (u' , vis') | refl
  with accs-lookup (ts-accs S) followee | hacc
... | just c' | refl = refl

wfl-unfollow-answers :
  ∀ S cs sid followee u vis →
  t-valid? S sid ≡ just (u , vis) →
  proj₂ (wfl-seq S (wfl-unfollow sid followee ∷ cs)) ≡
  tr-success ∷
  proj₂ (wfl-seq (tstore (ts-accs S) (ts-posts S) (ts-sess S)
                         (t-remove-fol (ts-fols S) u followee)
                         (ts-tls S) (ts-npid S) (ts-nsid S))
                 cs)
wfl-unfollow-answers S cs sid followee u vis h
  with t-valid? S sid | h
... | just (u' , vis') | refl = refl

wfl-delete-answers :
  ∀ S cs sid pid u vis p (q : tp-author p ≡ u) →
  t-valid? S sid ≡ just (u , vis) →
  t-post-at S pid ≡ just p →
  (tp-author p ≟ₛ u) ≡ yes q →
  proj₂ (wfl-seq S (wfl-delete sid pid ∷ cs)) ≡
  tr-success ∷
  proj₂ (wfl-seq (tstore (ts-accs S)
                         (t-update-post (λ r → record r { tp-status = deleted }) pid (ts-posts S))
                         (ts-sess S) (ts-fols S) (ts-tls S) (ts-npid S) (ts-nsid S))
                 cs)
wfl-delete-answers S cs sid pid u vis p q h hpa hq
  with t-valid? S sid | h
... | just (u' , vis') | refl
  with t-post-at S pid | hpa
... | just p' | refl
  with tp-author p ≟ₛ u | hq
... | yes _ | refl = refl

wfl-publish-answers :
  ∀ S cs sid txt ppid u dv ppost →
  t-valid? S sid ≡ just (u , dv) →
  t-can-read? S u ppid ≡ true →
  t-post-at S ppid ≡ just ppost →
  proj₂ (wfl-seq S (wfl-publish sid txt (just ppid) ∷ cs)) ≡
  tr-created-post (ts-npid S) ∷
  proj₂ (wfl-seq (tstore (ts-accs S)
                         (tpost (ts-npid S) u txt (t-reply-vis dv (tp-vis ppost))
                                live [] [] (just ppid)
                          ∷ t-update-post (λ pp → record pp { tp-replies = (ts-npid S) ∷ tp-replies pp })
                                          ppid (ts-posts S))
                         (ts-sess S) (ts-fols S) ((ts-npid S) ∷ ts-tls S)
                         (suc (ts-npid S)) (ts-nsid S))
                 cs)
wfl-publish-answers S cs sid txt ppid u dv ppost h hcr hpa
  with t-valid? S sid | h
... | just (u' , dv') | refl
  with t-can-read? S u ppid | hcr
... | true | refl
  with t-post-at S ppid | hpa
... | just ppost' | refl = refl

-- `like-post` / `failed-like-post` over the sequence: a readable post's
-- like list gains the session's user (the update is set-like —
-- `INSERT OR IGNORE`), and nothing else moves.
wfl-like-answers :
  ∀ S cs sid pid u vis →
  t-valid? S sid ≡ just (u , vis) →
  t-can-read? S u pid ≡ true →
  proj₂ (wfl-seq S (wfl-like sid pid ∷ cs)) ≡
  tr-success ∷
  proj₂ (wfl-seq (tstore (ts-accs S)
                         (t-update-post (λ r → record r { tp-likes = t-add-like u (tp-likes r) })
                                        pid (ts-posts S))
                         (ts-sess S) (ts-fols S) (ts-tls S) (ts-npid S) (ts-nsid S))
                 cs)
wfl-like-answers S cs sid pid u vis h hcr
  with t-valid? S sid | h
... | just (u' , vis') | refl
  with t-can-read? S u pid | hcr
... | true | refl = refl

-- `unlike-post` over the sequence: the like list loses the session's user.
wfl-unlike-answers :
  ∀ S cs sid pid u vis →
  t-valid? S sid ≡ just (u , vis) →
  t-can-read? S u pid ≡ true →
  proj₂ (wfl-seq S (wfl-unlike sid pid ∷ cs)) ≡
  tr-success ∷
  proj₂ (wfl-seq (tstore (ts-accs S)
                         (t-update-post (λ r → record r { tp-likes = t-remove-like u (tp-likes r) })
                                        pid (ts-posts S))
                         (ts-sess S) (ts-fols S) (ts-tls S) (ts-npid S) (ts-nsid S))
                 cs)
wfl-unlike-answers S cs sid pid u vis h hcr
  with t-valid? S sid | h
... | just (u' , vis') | refl
  with t-can-read? S u pid | hcr
... | true | refl = refl

-- `failed-like-post` / `failed-unlike-post` over the sequence, the denied
-- head answers: the store the rest of the flow starts from is the one the
-- failed step saw — `t-like-failed` / `t-unlike-failed` carried through
-- `wfl-seq` (the §20.3 inertness, in answer form).
wfl-like-denied-answers :
  ∀ S cs sid pid u vis →
  t-valid? S sid ≡ just (u , vis) →
  t-can-read? S u pid ≡ false →
  proj₂ (wfl-seq S (wfl-like sid pid ∷ cs)) ≡
  tr-denied ∷ proj₂ (wfl-seq S cs)
wfl-like-denied-answers S cs sid pid u vis h hcr
  with t-valid? S sid | h
... | just (u' , vis') | refl
  with t-can-read? S u pid | hcr
... | false | refl = refl

wfl-unlike-denied-answers :
  ∀ S cs sid pid u vis →
  t-valid? S sid ≡ just (u , vis) →
  t-can-read? S u pid ≡ false →
  proj₂ (wfl-seq S (wfl-unlike sid pid ∷ cs)) ≡
  tr-denied ∷ proj₂ (wfl-seq S cs)
wfl-unlike-denied-answers S cs sid pid u vis h hcr
  with t-valid? S sid | h
... | just (u' , vis') | refl
  with t-can-read? S u pid | hcr
... | false | refl = refl

-- `failed-access` over the sequence: a like or an unlike over an invalid
-- session answers `expired` (the `tc-like` / `tc-unlike` clauses of
-- `t-access-inert`).
wfl-like-expired-answers :
  ∀ S cs sid pid →
  t-valid? S sid ≡ nothing →
  proj₂ (wfl-seq S (wfl-like sid pid ∷ cs)) ≡
  tr-expired ∷ proj₂ (wfl-seq S cs)
wfl-like-expired-answers S cs sid pid h
  with t-valid? S sid | h
... | nothing | refl = refl

wfl-unlike-expired-answers :
  ∀ S cs sid pid →
  t-valid? S sid ≡ nothing →
  proj₂ (wfl-seq S (wfl-unlike sid pid ∷ cs)) ≡
  tr-expired ∷ proj₂ (wfl-seq S cs)
wfl-unlike-expired-answers S cs sid pid h
  with t-valid? S sid | h
... | nothing | refl = refl

-- The read endpoints, answer by answer (§19.3's read lemmas, over this
-- flow's sequence): the logged-in read answers `denied` exactly when
-- `t-can-read-post?` decides `false`, and `t-return p` — the like count
-- `length likes` of `return-post` — when it decides `true`.
wfl-read-denied-answers :
  ∀ S cs sid pid u vis p →
  t-valid? S sid ≡ just (u , vis) →
  t-post-at S pid ≡ just p →
  t-can-read-post? S u p ≡ false →
  proj₂ (wfl-seq S (wfl-get (just sid) pid ∷ cs)) ≡
  tr-denied ∷ proj₂ (wfl-seq S cs)
wfl-read-denied-answers S cs sid pid u vis p h hpa hcr
  with t-valid? S sid | h
... | just (u' , vis') | refl
  with t-post-at S pid | hpa
... | just p' | refl
  with t-can-read-post? S u p | hcr
... | false | refl = refl

wfl-read-returned-answers :
  ∀ S cs sid pid u vis p →
  t-valid? S sid ≡ just (u , vis) →
  t-post-at S pid ≡ just p →
  t-can-read-post? S u p ≡ true →
  proj₂ (wfl-seq S (wfl-get (just sid) pid ∷ cs)) ≡
  t-return p ∷ proj₂ (wfl-seq S cs)
wfl-read-returned-answers S cs sid pid u vis p h hpa hcr
  with t-valid? S sid | h
... | just (u' , vis') | refl
  with t-post-at S pid | hpa
... | just p' | refl
  with t-can-read-post? S u p | hcr
... | true | refl = refl

-- The two timelines, answer by answer (§15.3 and §16.3's lemmas, over this
-- flow's sequence): `take n` of the `can-read-post` filter (anonymous: the
-- `is-post-public` filter) of the stored newest-first timeline.
wfl-global-answers :
  ∀ S cs sid n u vis →
  t-valid? S sid ≡ just (u , vis) →
  proj₂ (wfl-seq S (wfl-global (just sid) n ∷ cs)) ≡
  tr-returned-timeline (t-take n (t-filter? (t-can-read? S u) (ts-tls S))) ∷
  proj₂ (wfl-seq S cs)
wfl-global-answers S cs sid n u vis h
  with t-valid? S sid | h
... | just (u' , vis') | refl = refl

wfl-global-anon-answers :
  ∀ S cs n →
  proj₂ (wfl-seq S (wfl-global nothing n ∷ cs)) ≡
  tr-returned-timeline (t-take n (t-filter? (t-is-public? S) (ts-tls S))) ∷
  proj₂ (wfl-seq S cs)
wfl-global-anon-answers S cs n = refl

wfl-global-expired-answers :
  ∀ S cs sid n →
  t-valid? S sid ≡ nothing →
  proj₂ (wfl-seq S (wfl-global (just sid) n ∷ cs)) ≡
  tr-expired ∷ proj₂ (wfl-seq S cs)
wfl-global-expired-answers S cs sid n h
  with t-valid? S sid | h
... | nothing | refl = refl

wfl-personal-answers :
  ∀ S cs sid n u vis →
  t-valid? S sid ≡ just (u , vis) →
  proj₂ (wfl-seq S (wfl-personal sid n ∷ cs)) ≡
  tr-returned-timeline
    (t-take n (t-filter? (t-follows-author? S u)
                         (t-filter? (t-can-read? S u) (ts-tls S)))) ∷
  proj₂ (wfl-seq S cs)
wfl-personal-answers S cs sid n u vis h
  with t-valid? S sid | h
... | just (u' , vis') | refl = refl

wfl-personal-expired-answers :
  ∀ S cs sid n →
  t-valid? S sid ≡ nothing →
  proj₂ (wfl-seq S (wfl-personal sid n ∷ cs)) ≡
  tr-expired ∷ proj₂ (wfl-seq S cs)
wfl-personal-expired-answers S cs sid n h
  with t-valid? S sid | h
... | nothing | refl = refl

-- 20.3 A denied or expired like / unlike leaves the world untouched
--
-- `failed-like-post`, `failed-unlike-post` and `failed-access` state
-- `Step before cmd before result` — the same world on both sides.  Stated
-- over the sequence, the store the rest of the flow starts from is the one
-- the failed step saw: a denied like of a private post stores no row, a
-- denied unlike retracts nothing, and an expired one consumes nothing.
-- This is the §13.2 fact, re-stated for this flow's sequence.

wfl-like-expired-inert :
  ∀ S cs sid pid →
  t-valid? S sid ≡ nothing →
  proj₁ (wfl-seq S (wfl-like sid pid ∷ cs)) ≡ proj₁ (wfl-seq S cs)
wfl-like-expired-inert S cs sid pid h
  with t-valid? S sid | h
... | nothing | refl = refl

wfl-like-denied-inert :
  ∀ S cs sid pid u vis →
  t-valid? S sid ≡ just (u , vis) →
  t-can-read? S u pid ≡ false →
  proj₁ (wfl-seq S (wfl-like sid pid ∷ cs)) ≡ proj₁ (wfl-seq S cs)
wfl-like-denied-inert S cs sid pid u vis h hcr
  with t-valid? S sid | h
... | just (u' , vis') | refl
  with t-can-read? S u pid | hcr
... | false | refl = refl

wfl-unlike-expired-inert :
  ∀ S cs sid pid →
  t-valid? S sid ≡ nothing →
  proj₁ (wfl-seq S (wfl-unlike sid pid ∷ cs)) ≡ proj₁ (wfl-seq S cs)
wfl-unlike-expired-inert S cs sid pid h
  with t-valid? S sid | h
... | nothing | refl = refl

wfl-unlike-denied-inert :
  ∀ S cs sid pid u vis →
  t-valid? S sid ≡ just (u , vis) →
  t-can-read? S u pid ≡ false →
  proj₁ (wfl-seq S (wfl-unlike sid pid ∷ cs)) ≡ proj₁ (wfl-seq S cs)
wfl-unlike-denied-inert S cs sid pid u vis h hcr
  with t-valid? S sid | h
... | just (u' , vis') | refl
  with t-can-read? S u pid | hcr
... | false | refl = refl

-- 20.4 The post-state of a successful like / unlike, over the sequence
--
-- Each lemma below says the store the flow leaves after the mutation is
-- the one the corresponding `Step` constructor prescribes — the post-state
-- equation of section 8.6 (`t-like`, `t-unlike`) — carried through the
-- rest of the sequence: the like list gains or loses the session's user,
-- and no other part of the world moves.

wfl-like-update :
  ∀ S cs sid pid u vis →
  t-valid? S sid ≡ just (u , vis) →
  t-can-read? S u pid ≡ true →
  proj₁ (wfl-seq S (wfl-like sid pid ∷ cs)) ≡
  proj₁ (wfl-seq (tstore (ts-accs S)
                         (t-update-post (λ r → record r { tp-likes = t-add-like u (tp-likes r) })
                                        pid (ts-posts S))
                         (ts-sess S) (ts-fols S) (ts-tls S) (ts-npid S) (ts-nsid S))
                 cs)
wfl-like-update S cs sid pid u vis h hcr
  with t-valid? S sid | h
... | just (u' , vis') | refl
  with t-can-read? S u pid | hcr
... | true | refl = refl

wfl-unlike-update :
  ∀ S cs sid pid u vis →
  t-valid? S sid ≡ just (u , vis) →
  t-can-read? S u pid ≡ true →
  proj₁ (wfl-seq S (wfl-unlike sid pid ∷ cs)) ≡
  proj₁ (wfl-seq (tstore (ts-accs S)
                         (t-update-post (λ r → record r { tp-likes = t-remove-like u (tp-likes r) })
                                        pid (ts-posts S))
                         (ts-sess S) (ts-fols S) (ts-tls S) (ts-npid S) (ts-nsid S))
                 cs)
wfl-unlike-update S cs sid pid u vis h hcr
  with t-valid? S sid | h
... | just (u' , vis') | refl
  with t-can-read? S u pid | hcr
... | true | refl = refl

-- 20.5 The decisions driving the denials
--
-- The dispatcher's like / unlike branches check `t-can-read? S u pid` —
-- the pid-based `can-read-post` — on the store the preceding steps leave.
-- The lemmas below drive that decision component by component: the post
-- lookup (`posts-lookup` — the store's post table, which the edge moves
-- leave alone), the status, the visibility, and the follow edge the
-- dispatcher finds in `ts-fols`.  The edge-set facts are the set-like
-- decisions of §19.4 / §19.5, driven on a *fresh* edge with the string
-- decisions the schema's primary key makes: `(u ≟ₛ u)` and
-- `(author ≟ₛ author)` are `yes`.

-- The re-lock leaves the edge set as it was: the follow added a fresh edge
-- (`add-follower`) and the unfollow took it back out (`remove-follower`).
-- The list form comes first and closes by reduction — driving the first
-- `with` consumes `hfol`, and what is left of the goal reduces to `fs ≡
-- fs` (the §19.5 `wfr-fresh-edge-present` closes the analogous `true ≡
-- true`); the membership form below rewrites it and keeps `hfol`, which
-- the stuck `fol-∈? (u , author) fs` goal needs.
wfl-relock-restores-fols :
  ∀ fs u author →
  fol-∈? (u , author) fs ≡ false →
  (u ≟ₛ u) ≡ yes refl →
  (author ≟ₛ author) ≡ yes refl →
  t-remove-fol (t-add-fol fs u author) u author ≡ fs
wfl-relock-restores-fols fs u author hfol huu haa
  with fol-∈? (u , author) fs | hfol
... | false | refl
  with u ≟ₛ u | author ≟ₛ author | huu | haa
... | yes _ | yes _ | refl | refl = refl

-- The membership form the dispatcher's `can-read-post` decision needs:
-- the re-lock leaves the edge absent from the set.
wfl-fol-after-relock-false :
  ∀ fs u author →
  fol-∈? (u , author) fs ≡ false →
  (u ≟ₛ u) ≡ yes refl →
  (author ≟ₛ author) ≡ yes refl →
  fol-∈? (u , author) (t-remove-fol (t-add-fol fs u author) u author) ≡ false
wfl-fol-after-relock-false fs u author hfol huu haa
  rewrite wfl-relock-restores-fols fs u author hfol huu haa
  = hfol

-- A fresh follow puts the edge in the set, and the post — `followers-only`,
-- live, the author on the other side — is readable: the pid-based
-- `t-can-read?` decides `true` on the store the follow leaves.  The
-- decision is driven in the order the store hides it — the post lookup (the
-- post table is a parameter, the edge moves leave it alone), the status,
-- the visibility — and the `followers-only` branch closes by transporting
-- the fresh-edge fact (`wfr-fresh-edge-present`) along `tp-author p ≡
-- author` with `subst`: the author sits under the `t-follows` argument,
-- where a `rewrite` cannot reach it (the §12.4 / §19.5 shape).
wfl-can-read?-after-follow-true :
  ∀ S posts u author pid p →
  tp-status p ≡ live →
  posts-lookup posts pid ≡ just p →
  tp-author p ≡ author →
  tp-vis p ≡ followers-only →
  fol-∈? (u , author) (ts-fols S) ≡ false →
  (u ≟ₛ u) ≡ yes refl →
  (author ≟ₛ author) ≡ yes refl →
  t-can-read? (tstore (ts-accs S) posts (ts-sess S)
                      (t-add-fol (ts-fols S) u author)
                      (ts-tls S) (ts-npid S) (ts-nsid S)) u pid ≡ true
wfl-can-read?-after-follow-true S posts u author pid p hstatus hpa hauth hvis hfol huu haa
  with posts-lookup posts pid | hpa
... | just p' | refl
  with tp-status p | hstatus
... | live | refl
  with tp-vis p | hvis
... | followers-only | refl =
    subst (λ z → t-follows (tstore (ts-accs S) posts (ts-sess S)
                                   (t-add-fol (ts-fols S) u author)
                                   (ts-tls S) (ts-npid S) (ts-nsid S))
              u z ≡ true)
          (sym hauth)
          (wfr-fresh-edge-present S u author hfol huu haa)

-- With the edge back out, the post is unreadable again — the pid-based
-- `t-can-read?` decides `false` on the store the follow-then-unfollow
-- leaves (`followers-only` with the reader not following the author), the
-- `failed-like-post` / `failed-unlike-post` premise for the re-lock.
wfl-can-read?-after-unfollow-false :
  ∀ S posts u author pid p →
  tp-status p ≡ live →
  posts-lookup posts pid ≡ just p →
  tp-author p ≡ author →
  tp-vis p ≡ followers-only →
  fol-∈? (u , author) (ts-fols S) ≡ false →
  (u ≟ₛ u) ≡ yes refl →
  (author ≟ₛ author) ≡ yes refl →
  t-can-read? (tstore (ts-accs S) posts (ts-sess S)
                      (t-remove-fol (t-add-fol (ts-fols S) u author) u author)
                      (ts-tls S) (ts-npid S) (ts-nsid S)) u pid ≡ false
wfl-can-read?-after-unfollow-false S posts u author pid p hstatus hpa hauth hvis hfol huu haa
  with posts-lookup posts pid | hpa
... | just p' | refl
  with tp-status p | hstatus
... | live | refl
  with tp-vis p | hvis
... | followers-only | refl =
    subst (λ z → t-follows (tstore (ts-accs S) posts (ts-sess S)
                                   (t-remove-fol (t-add-fol (ts-fols S) u author) u author)
                                   (ts-tls S) (ts-npid S) (ts-nsid S))
              u z ≡ false)
          (sym hauth)
          (wfl-fol-after-relock-false (ts-fols S) u author hfol huu haa)

-- The tombstone: `deleted` decides first in `t-can-read?`, so a like or
-- unlike of a deleted post is denied whatever the reader's edges —
-- `failed-like-post` / `failed-unlike-post` on the tombstone (the §19.4
-- `wfr-can-read?-deleted`, in the pid-based form the dispatcher checks).
wfl-can-read?-deleted-false :
  ∀ S posts u pid p →
  posts-lookup posts pid ≡ just p →
  tp-status p ≡ deleted →
  t-can-read? (tstore (ts-accs S) posts (ts-sess S) (ts-fols S)
                      (ts-tls S) (ts-npid S) (ts-nsid S)) u pid ≡ false
wfl-can-read?-deleted-false S posts u pid p hpa hdel
  with posts-lookup posts pid | hpa
... | just p' | refl
  with tp-status p | hdel
... | deleted | refl = refl

-- The private reply: a live `followers-only` post whose author the reader
-- does not follow is unreadable, and one whose author the reader follows is
-- readable — the pid-based decisions on the reply row the publish stored.
wfl-can-read?-private-reply-false :
  ∀ S posts u w pid p →
  posts-lookup posts pid ≡ just p →
  tp-status p ≡ live →
  tp-author p ≡ w →
  tp-vis p ≡ followers-only →
  fol-∈? (u , w) (ts-fols S) ≡ false →
  t-can-read? (tstore (ts-accs S) posts (ts-sess S) (ts-fols S)
                      (ts-tls S) (ts-npid S) (ts-nsid S)) u pid ≡ false
wfl-can-read?-private-reply-false S posts u w pid p hpa hstatus hauth hvis hnf
  with posts-lookup posts pid | hpa
... | just p' | refl
  with tp-status p | hstatus
... | live | refl
  with tp-vis p | hvis
... | followers-only | refl =
    subst (λ z → t-follows (tstore (ts-accs S) posts (ts-sess S) (ts-fols S)
                                   (ts-tls S) (ts-npid S) (ts-nsid S))
              u z ≡ false)
          (sym hauth) hnf

wfl-can-read?-private-reply-true :
  ∀ S posts u w pid p →
  posts-lookup posts pid ≡ just p →
  tp-status p ≡ live →
  tp-author p ≡ w →
  tp-vis p ≡ followers-only →
  fol-∈? (u , w) (ts-fols S) ≡ true →
  t-can-read? (tstore (ts-accs S) posts (ts-sess S) (ts-fols S)
                      (ts-tls S) (ts-npid S) (ts-nsid S)) u pid ≡ true
wfl-can-read?-private-reply-true S posts u w pid p hpa hstatus hauth hvis hnf
  with posts-lookup posts pid | hpa
... | just p' | refl
  with tp-status p | hstatus
... | live | refl
  with tp-vis p | hvis
... | followers-only | refl =
    subst (λ z → t-follows (tstore (ts-accs S) posts (ts-sess S) (ts-fols S)
                                   (ts-tls S) (ts-npid S) (ts-nsid S))
              u z ≡ true)
          (sym hauth) hnf

-- The post-based forms the read branch drives on the post it looked up:
-- after a follow (or a re-follow), a `followers-only` post whose author the
-- reader follows is returned (`read-post-logged-in`); after a re-lock, the
-- same post is `denied` (`cant-read-post-private`).  The post in hand is
-- the one the lookup found — its status, visibility and author are
-- hypotheses, the shape §19.5's composed lemmas use for the bridge.
wfl-can-read?-followed-true :
  ∀ S posts u author pl →
  tp-status pl ≡ live →
  tp-vis pl ≡ followers-only →
  tp-author pl ≡ author →
  fol-∈? (u , author) (ts-fols S) ≡ false →
  (u ≟ₛ u) ≡ yes refl →
  (author ≟ₛ author) ≡ yes refl →
  t-can-read-post? (tstore (ts-accs S) posts (ts-sess S)
                           (t-add-fol (ts-fols S) u author)
                           (ts-tls S) (ts-npid S) (ts-nsid S))
                   u pl ≡ true
wfl-can-read?-followed-true S posts u author pl hstatus hvis hauth hfol huu haa
  with tp-status pl | hstatus
... | live | refl
  with tp-vis pl | hvis
... | followers-only | refl =
    subst (λ z → t-follows (tstore (ts-accs S) posts (ts-sess S)
                                   (t-add-fol (ts-fols S) u author)
                                   (ts-tls S) (ts-npid S) (ts-nsid S))
              u z ≡ true)
          (sym hauth)
          (wfr-fresh-edge-present S u author hfol huu haa)

wfl-can-read?-relocked-false :
  ∀ S posts u author pl →
  tp-status pl ≡ live →
  tp-vis pl ≡ followers-only →
  tp-author pl ≡ author →
  fol-∈? (u , author) (ts-fols S) ≡ false →
  (u ≟ₛ u) ≡ yes refl →
  (author ≟ₛ author) ≡ yes refl →
  t-can-read-post? (tstore (ts-accs S) posts (ts-sess S)
                           (t-remove-fol (t-add-fol (ts-fols S) u author) u author)
                           (ts-tls S) (ts-npid S) (ts-nsid S))
                   u pl ≡ false
wfl-can-read?-relocked-false S posts u author pl hstatus hvis hauth hfol huu haa
  with tp-status pl | hstatus
... | live | refl
  with tp-vis pl | hvis
... | followers-only | refl =
    subst (λ z → t-follows (tstore (ts-accs S) posts (ts-sess S)
                                   (t-remove-fol (t-add-fol (ts-fols S) u author) u author)
                                   (ts-tls S) (ts-npid S) (ts-nsid S))
              u z ≡ false)
          (sym hauth)
          (wfl-fol-after-relock-false (ts-fols S) u author hfol huu haa)

-- 20.6 The composed sequences the fixed tests run
--
-- Each lemma below composes the head answers of 20.2 with the decisions of
-- 20.5 over the sequence, and is exactly what one of the fixed tests in
-- `tests/private_like_flow.rs` runs.  The post-lookup bridges — the
-- `t-post-at` of the store a like update leaves — are stuck for a variable
-- post table (the §12.5 / §19.5 convention), so the looked-up post and its
-- fields are hypotheses; the model in the test reads them off the stored
-- row the same way.

-- A follow unlocks the like, and the read carries the count: a `follow` of
-- the author, a `like` of the post, then a logged-in read — the answers
-- `success`, `success`, `t-return pl` (the like count is `length` of the
-- updated list), and the rest of the flow runs on the store the like
-- leaves.  Proof: `wfl-follow-answers`, `wfl-like-answers` (with
-- `wfl-can-read?-after-follow-true`), `wfl-read-returned-answers` (with
-- `wfl-can-read?-followed-true`).
wfl-like-after-follow-success :
  ∀ S cs sid u vis author ppid p pl →
  t-valid? S sid ≡ just (u , vis) →
  (∃[ c ] accs-lookup (ts-accs S) author ≡ just c) →
  t-post-at S ppid ≡ just p →
  tp-status p ≡ live →
  tp-author p ≡ author →
  tp-vis p ≡ followers-only →
  fol-∈? (u , author) (ts-fols S) ≡ false →
  (u ≟ₛ u) ≡ yes refl →
  (author ≟ₛ author) ≡ yes refl →
  t-post-at (tstore (ts-accs S)
                    (t-update-post (λ r → record r { tp-likes = t-add-like u (tp-likes r) })
                                   ppid (ts-posts S))
                    (ts-sess S) (t-add-fol (ts-fols S) u author)
                    (ts-tls S) (ts-npid S) (ts-nsid S)) ppid ≡ just pl →
  tp-status pl ≡ live →
  tp-vis pl ≡ followers-only →
  tp-author pl ≡ author →
  proj₂ (wfl-seq S (wfl-follow sid author ∷
                    wfl-like sid ppid ∷
                    wfl-get (just sid) ppid ∷ cs)) ≡
  tr-success ∷ tr-success ∷ t-return pl ∷
  proj₂ (wfl-seq (tstore (ts-accs S)
                         (t-update-post (λ r → record r { tp-likes = t-add-like u (tp-likes r) })
                                        ppid (ts-posts S))
                         (ts-sess S) (t-add-fol (ts-fols S) u author)
                         (ts-tls S) (ts-npid S) (ts-nsid S))
                 cs)
wfl-like-after-follow-success S cs sid u vis author ppid p pl h hacc hpa hstatus hauth hvis hfol huu haa hb hps plvis plauth
  rewrite wfl-follow-answers S (wfl-like sid ppid ∷ wfl-get (just sid) ppid ∷ cs)
                              sid author u vis (proj₁ hacc) h (proj₂ hacc)
  rewrite wfl-like-answers
            (tstore (ts-accs S) (ts-posts S) (ts-sess S)
                    (t-add-fol (ts-fols S) u author) (ts-tls S) (ts-npid S) (ts-nsid S))
            (wfl-get (just sid) ppid ∷ cs) sid ppid u vis
            (trans (wfr-valid-other-fields-inert S (ts-posts S)
                    (t-add-fol (ts-fols S) u author) (ts-tls S) (ts-npid S)
                    (ts-nsid S) sid)
                   h)
            (wfl-can-read?-after-follow-true S (ts-posts S) u author ppid p
               hstatus hpa hauth hvis hfol huu haa)
  rewrite wfl-read-returned-answers
            (tstore (ts-accs S)
                    (t-update-post (λ r → record r { tp-likes = t-add-like u (tp-likes r) })
                                   ppid (ts-posts S))
                    (ts-sess S) (t-add-fol (ts-fols S) u author)
                    (ts-tls S) (ts-npid S) (ts-nsid S))
            cs sid ppid u vis pl
            (trans (wfr-valid-other-fields-inert S
                    (t-update-post (λ r → record r { tp-likes = t-add-like u (tp-likes r) })
                                   ppid (ts-posts S))
                    (t-add-fol (ts-fols S) u author) (ts-tls S) (ts-npid S)
                    (ts-nsid S) sid)
                   h)
            hb
            (wfl-can-read?-followed-true S
               (t-update-post (λ r → record r { tp-likes = t-add-like u (tp-likes r) })
                              ppid (ts-posts S))
               u author pl hps plvis plauth hfol huu haa)
  = refl

-- A like then an unlike: the post returns to its unliked form —
-- `unlike-post` takes exactly the session's user out — and the read
-- answers with the count back where it was.  The unlike's `can-read?` is
-- the post-based decision on the store the like leaves (the edge is still
-- there), and the final read's post is the one the second update leaves.
wfl-like-then-unlike :
  ∀ S cs sid u vis author ppid p p₀ p₁ →
  t-valid? S sid ≡ just (u , vis) →
  (∃[ c ] accs-lookup (ts-accs S) author ≡ just c) →
  t-post-at S ppid ≡ just p →
  tp-status p ≡ live →
  tp-author p ≡ author →
  tp-vis p ≡ followers-only →
  fol-∈? (u , author) (ts-fols S) ≡ false →
  (u ≟ₛ u) ≡ yes refl →
  (author ≟ₛ author) ≡ yes refl →
  t-post-at (tstore (ts-accs S)
                    (t-update-post (λ r → record r { tp-likes = t-add-like u (tp-likes r) })
                                   ppid (ts-posts S))
                    (ts-sess S) (t-add-fol (ts-fols S) u author)
                    (ts-tls S) (ts-npid S) (ts-nsid S)) ppid ≡ just p₀ →
  tp-status p₀ ≡ live →
  tp-author p₀ ≡ author →
  tp-vis p₀ ≡ followers-only →
  t-post-at (tstore (ts-accs S)
                    (t-update-post (λ r → record r { tp-likes = t-remove-like u (tp-likes r) })
                                   ppid
                                   (t-update-post (λ r → record r { tp-likes = t-add-like u (tp-likes r) })
                                                  ppid (ts-posts S)))
                    (ts-sess S) (t-add-fol (ts-fols S) u author)
                    (ts-tls S) (ts-npid S) (ts-nsid S)) ppid ≡ just p₁ →
  tp-status p₁ ≡ live →
  tp-vis p₁ ≡ followers-only →
  tp-author p₁ ≡ author →
  proj₂ (wfl-seq S (wfl-follow sid author ∷ wfl-like sid ppid ∷
                    wfl-unlike sid ppid ∷ wfl-get (just sid) ppid ∷ cs)) ≡
  tr-success ∷ tr-success ∷ tr-success ∷ t-return p₁ ∷
  proj₂ (wfl-seq (tstore (ts-accs S)
                         (t-update-post (λ r → record r { tp-likes = t-remove-like u (tp-likes r) })
                                        ppid
                                        (t-update-post (λ r → record r { tp-likes = t-add-like u (tp-likes r) })
                                                       ppid (ts-posts S)))
                         (ts-sess S) (t-add-fol (ts-fols S) u author)
                         (ts-tls S) (ts-npid S) (ts-nsid S))
                 cs)
wfl-like-then-unlike S cs sid u vis author ppid p p₀ p₁ h hacc hpa hstatus hauth hvis hfol huu haa hb hps₀ hauth₀ hvis₀ hb₂ hps₁ hvis₁ plauth₁
  rewrite wfl-follow-answers S (wfl-like sid ppid ∷ wfl-unlike sid ppid ∷ wfl-get (just sid) ppid ∷ cs)
                              sid author u vis (proj₁ hacc) h (proj₂ hacc)
  rewrite wfl-like-answers
            (tstore (ts-accs S) (ts-posts S) (ts-sess S)
                    (t-add-fol (ts-fols S) u author) (ts-tls S) (ts-npid S) (ts-nsid S))
            (wfl-unlike sid ppid ∷ wfl-get (just sid) ppid ∷ cs) sid ppid u vis
            (trans (wfr-valid-other-fields-inert S (ts-posts S)
                    (t-add-fol (ts-fols S) u author) (ts-tls S) (ts-npid S)
                    (ts-nsid S) sid)
                   h)
            (wfl-can-read?-after-follow-true S (ts-posts S) u author ppid p
               hstatus hpa hauth hvis hfol huu haa)
  rewrite wfl-unlike-answers
            (tstore (ts-accs S)
                    (t-update-post (λ r → record r { tp-likes = t-add-like u (tp-likes r) })
                                   ppid (ts-posts S))
                    (ts-sess S) (t-add-fol (ts-fols S) u author)
                    (ts-tls S) (ts-npid S) (ts-nsid S))
            (wfl-get (just sid) ppid ∷ cs) sid ppid u vis
            (trans (wfr-valid-other-fields-inert S
                    (t-update-post (λ r → record r { tp-likes = t-add-like u (tp-likes r) })
                                   ppid (ts-posts S))
                    (t-add-fol (ts-fols S) u author) (ts-tls S) (ts-npid S)
                    (ts-nsid S) sid)
                   h)
            (wfl-can-read?-after-follow-true
               S (t-update-post (λ r → record r { tp-likes = t-add-like u (tp-likes r) })
                                 ppid (ts-posts S))
               u author ppid p₀ hps₀ hb hauth₀ hvis₀ hfol huu haa)
  rewrite wfl-read-returned-answers
            (tstore (ts-accs S)
                    (t-update-post (λ r → record r { tp-likes = t-remove-like u (tp-likes r) })
                                   ppid
                                   (t-update-post (λ r → record r { tp-likes = t-add-like u (tp-likes r) })
                                                  ppid (ts-posts S)))
                    (ts-sess S) (t-add-fol (ts-fols S) u author)
                    (ts-tls S) (ts-npid S) (ts-nsid S))
            cs sid ppid u vis p₁
            (trans (wfr-valid-other-fields-inert S
                    (t-update-post (λ r → record r { tp-likes = t-remove-like u (tp-likes r) })
                                   ppid
                                   (t-update-post (λ r → record r { tp-likes = t-add-like u (tp-likes r) })
                                                  ppid (ts-posts S)))
                    (t-add-fol (ts-fols S) u author) (ts-tls S) (ts-npid S)
                    (ts-nsid S) sid)
                   h)
            hb₂
            (wfl-can-read?-followed-true S
               (t-update-post (λ r → record r { tp-likes = t-remove-like u (tp-likes r) })
                              ppid
                              (t-update-post (λ r → record r { tp-likes = t-add-like u (tp-likes r) })
                                             ppid (ts-posts S)))
               u author p₁ hps₁ hvis₁ plauth₁ hfol huu haa)
  = refl

-- The re-lock denial: a like while a follower, then an unfollow, then an
-- unlike — the unlike is `denied` (`failed-unlike-post`: the post is
-- unreadable again, `wfl-can-read?-after-unfollow-false`), the like row
-- stays (the denied step leaves the store untouched), and the read that
-- follows is `denied` too — the count does not leak through the re-lock.
wfl-unlike-after-unfollow-denied :
  ∀ S cs sid u vis author ppid p p₀ →
  t-valid? S sid ≡ just (u , vis) →
  (∃[ c ] accs-lookup (ts-accs S) author ≡ just c) →
  t-post-at S ppid ≡ just p →
  tp-status p ≡ live →
  tp-author p ≡ author →
  tp-vis p ≡ followers-only →
  fol-∈? (u , author) (ts-fols S) ≡ false →
  (u ≟ₛ u) ≡ yes refl →
  (author ≟ₛ author) ≡ yes refl →
  t-post-at (tstore (ts-accs S)
                    (t-update-post (λ r → record r { tp-likes = t-add-like u (tp-likes r) })
                                   ppid (ts-posts S))
                    (ts-sess S) (t-add-fol (ts-fols S) u author)
                    (ts-tls S) (ts-npid S) (ts-nsid S)) ppid ≡ just p₀ →
  tp-status p₀ ≡ live →
  tp-author p₀ ≡ author →
  tp-vis p₀ ≡ followers-only →
  proj₂ (wfl-seq S (wfl-follow sid author ∷ wfl-like sid ppid ∷
                    wfl-unfollow sid author ∷ wfl-unlike sid ppid ∷
                    wfl-get (just sid) ppid ∷ cs)) ≡
  tr-success ∷ tr-success ∷ tr-success ∷ tr-denied ∷ tr-denied ∷
  proj₂ (wfl-seq (tstore (ts-accs S)
                         (t-update-post (λ r → record r { tp-likes = t-add-like u (tp-likes r) })
                                        ppid (ts-posts S))
                         (ts-sess S)
                         (t-remove-fol (t-add-fol (ts-fols S) u author) u author)
                         (ts-tls S) (ts-npid S) (ts-nsid S))
                 cs)
wfl-unlike-after-unfollow-denied S cs sid u vis author ppid p p₀ h hacc hpa hstatus hauth hvis hfol huu haa hb hps₀ hauth₀ hvis₀
  rewrite wfl-follow-answers S (wfl-like sid ppid ∷ wfl-unfollow sid author ∷ wfl-unlike sid ppid ∷ wfl-get (just sid) ppid ∷ cs)
                              sid author u vis (proj₁ hacc) h (proj₂ hacc)
  rewrite wfl-like-answers
            (tstore (ts-accs S) (ts-posts S) (ts-sess S)
                    (t-add-fol (ts-fols S) u author) (ts-tls S) (ts-npid S) (ts-nsid S))
            (wfl-unfollow sid author ∷ wfl-unlike sid ppid ∷ wfl-get (just sid) ppid ∷ cs)
            sid ppid u vis
            (trans (wfr-valid-other-fields-inert S (ts-posts S)
                    (t-add-fol (ts-fols S) u author) (ts-tls S) (ts-npid S)
                    (ts-nsid S) sid)
                   h)
            (wfl-can-read?-after-follow-true S (ts-posts S) u author ppid p
               hstatus hpa hauth hvis hfol huu haa)
  rewrite wfl-unfollow-answers
            (tstore (ts-accs S)
                    (t-update-post (λ r → record r { tp-likes = t-add-like u (tp-likes r) })
                                   ppid (ts-posts S))
                    (ts-sess S) (t-add-fol (ts-fols S) u author)
                    (ts-tls S) (ts-npid S) (ts-nsid S))
            (wfl-unlike sid ppid ∷ wfl-get (just sid) ppid ∷ cs)
            sid author u vis
            (trans (wfr-valid-other-fields-inert S
                    (t-update-post (λ r → record r { tp-likes = t-add-like u (tp-likes r) })
                                   ppid (ts-posts S))
                    (t-add-fol (ts-fols S) u author) (ts-tls S) (ts-npid S)
                    (ts-nsid S) sid)
                   h)
  rewrite wfl-unlike-denied-answers
            (tstore (ts-accs S)
                    (t-update-post (λ r → record r { tp-likes = t-add-like u (tp-likes r) })
                                   ppid (ts-posts S))
                    (ts-sess S)
                    (t-remove-fol (t-add-fol (ts-fols S) u author) u author)
                    (ts-tls S) (ts-npid S) (ts-nsid S))
            (wfl-get (just sid) ppid ∷ cs) sid ppid u vis
            (trans (wfr-valid-other-fields-inert S
                    (t-update-post (λ r → record r { tp-likes = t-add-like u (tp-likes r) })
                                   ppid (ts-posts S))
                    (t-remove-fol (t-add-fol (ts-fols S) u author) u author)
                    (ts-tls S) (ts-npid S) (ts-nsid S) sid)
                   h)
            (wfl-can-read?-after-unfollow-false
               S (t-update-post (λ r → record r { tp-likes = t-add-like u (tp-likes r) })
                                ppid (ts-posts S))
               u author ppid p₀ hps₀ hb hauth₀ hvis₀ hfol huu haa)
  rewrite wfl-read-denied-answers
            (tstore (ts-accs S)
                    (t-update-post (λ r → record r { tp-likes = t-add-like u (tp-likes r) })
                                   ppid (ts-posts S))
                    (ts-sess S)
                    (t-remove-fol (t-add-fol (ts-fols S) u author) u author)
                    (ts-tls S) (ts-npid S) (ts-nsid S))
            cs sid ppid u vis p₀
            (trans (wfr-valid-other-fields-inert S
                    (t-update-post (λ r → record r { tp-likes = t-add-like u (tp-likes r) })
                                   ppid (ts-posts S))
                    (t-remove-fol (t-add-fol (ts-fols S) u author) u author)
                    (ts-tls S) (ts-npid S) (ts-nsid S) sid)
                   h)
            (trans (wfr-post-at-fols-inert
                      (tstore (ts-accs S)
                              (t-update-post (λ r → record r { tp-likes = t-add-like u (tp-likes r) })
                                             ppid (ts-posts S))
                              (ts-sess S) (t-add-fol (ts-fols S) u author)
                              (ts-tls S) (ts-npid S) (ts-nsid S))
                      (t-remove-fol (t-add-fol (ts-fols S) u author) u author)
                      ppid)
                   hb)
            (wfl-can-read?-relocked-false
               S (t-update-post (λ r → record r { tp-likes = t-add-like u (tp-likes r) })
                                ppid (ts-posts S))
               u author p₀ hps₀ hvis₀ hauth₀ hfol huu haa)
  = refl

-- The re-lock is not permanent: a re-`follow` after the unfollow unlocks
-- the read again — the edge set is a set, `add-follower` is idempotent, and
-- the relock-restores-fols fact turns the re-locked list back into the
-- original one.  The answers are `success`, `success`, `success`,
-- `t-return p` (the post never moved — only the edges did).
wfl-read-after-relock-refollow-returns :
  ∀ S cs sid u vis author ppid p →
  t-valid? S sid ≡ just (u , vis) →
  (∃[ c ] accs-lookup (ts-accs S) author ≡ just c) →
  t-post-at S ppid ≡ just p →
  tp-status p ≡ live →
  tp-author p ≡ author →
  tp-vis p ≡ followers-only →
  fol-∈? (u , author) (ts-fols S) ≡ false →
  (u ≟ₛ u) ≡ yes refl →
  (author ≟ₛ author) ≡ yes refl →
  proj₂ (wfl-seq S (wfl-follow sid author ∷ wfl-unfollow sid author ∷
                    wfl-follow sid author ∷ wfl-get (just sid) ppid ∷ cs)) ≡
  tr-success ∷ tr-success ∷ tr-success ∷ t-return p ∷
  proj₂ (wfl-seq (tstore (ts-accs S) (ts-posts S) (ts-sess S)
                         (t-add-fol (t-remove-fol (t-add-fol (ts-fols S) u author) u author) u author)
                         (ts-tls S) (ts-npid S) (ts-nsid S))
                 cs)
wfl-read-after-relock-refollow-returns S cs sid u vis author ppid p h hacc hpa hstatus hauth hvis hfol huu haa
  rewrite wfl-follow-answers S (wfl-unfollow sid author ∷ wfl-follow sid author ∷ wfl-get (just sid) ppid ∷ cs)
                              sid author u vis (proj₁ hacc) h (proj₂ hacc)
  rewrite wfl-unfollow-answers
            (tstore (ts-accs S) (ts-posts S) (ts-sess S)
                    (t-add-fol (ts-fols S) u author) (ts-tls S) (ts-npid S) (ts-nsid S))
            (wfl-follow sid author ∷ wfl-get (just sid) ppid ∷ cs)
            sid author u vis
            (trans (wfr-valid-other-fields-inert S (ts-posts S)
                    (t-add-fol (ts-fols S) u author) (ts-tls S) (ts-npid S)
                    (ts-nsid S) sid)
                   h)
  rewrite wfl-follow-answers
            (tstore (ts-accs S) (ts-posts S) (ts-sess S)
                    (t-remove-fol (t-add-fol (ts-fols S) u author) u author)
                    (ts-tls S) (ts-npid S) (ts-nsid S))
            (wfl-get (just sid) ppid ∷ cs) sid author u vis (proj₁ hacc)
            (trans (wfr-valid-other-fields-inert S (ts-posts S)
                    (t-remove-fol (t-add-fol (ts-fols S) u author) u author)
                    (ts-tls S) (ts-npid S) (ts-nsid S) sid)
                   h)
            (proj₂ hacc)
  rewrite wfl-read-returned-answers
            (tstore (ts-accs S) (ts-posts S) (ts-sess S)
                    (t-add-fol (t-remove-fol (t-add-fol (ts-fols S) u author) u author) u author)
                    (ts-tls S) (ts-npid S) (ts-nsid S))
            cs sid ppid u vis p
            (trans (wfr-valid-other-fields-inert S (ts-posts S)
                    (t-add-fol (t-remove-fol (t-add-fol (ts-fols S) u author) u author) u author)
                    (ts-tls S) (ts-npid S) (ts-nsid S) sid)
                   h)
            (trans (wfr-post-at-fols-inert
                      S (t-add-fol (t-remove-fol (t-add-fol (ts-fols S) u author) u author) u author)
                      ppid)
                   hpa)
            (subst (λ z → t-can-read-post? (tstore (ts-accs S) (ts-posts S) (ts-sess S)
                                                  (t-add-fol z u author)
                                                  (ts-tls S) (ts-npid S) (ts-nsid S))
                       u p ≡ true)
                   (sym (wfl-relock-restores-fols (ts-fols S) u author hfol huu haa))
                   (wfl-can-read?-followed-true S (ts-posts S) u author p
                      hstatus hvis hauth hfol huu haa))
  = refl

-- The tombstone denial: the author's `delete-post` followed by a like —
-- the like is `denied` (`failed-like-post` on the tombstone:
-- `wfl-can-read?-deleted-false` decides `deleted` first), and the store the
-- rest of the flow runs on is the one the delete leaves — the like row, the
-- timeline entry and the tombstone row all stay.
wfl-like-after-delete-denied :
  ∀ S cs sid u vis pid p pdel (q : tp-author p ≡ u) →
  t-valid? S sid ≡ just (u , vis) →
  t-post-at S pid ≡ just p →
  (tp-author p ≟ₛ u) ≡ yes q →
  t-post-at (tstore (ts-accs S)
                    (t-update-post (λ r → record r { tp-status = deleted }) pid (ts-posts S))
                    (ts-sess S) (ts-fols S) (ts-tls S) (ts-npid S) (ts-nsid S)) pid ≡ just pdel →
  tp-status pdel ≡ deleted →
  proj₂ (wfl-seq S (wfl-delete sid pid ∷ wfl-like sid pid ∷ cs)) ≡
  tr-success ∷ tr-denied ∷
  proj₂ (wfl-seq (tstore (ts-accs S)
                         (t-update-post (λ r → record r { tp-status = deleted }) pid (ts-posts S))
                         (ts-sess S) (ts-fols S) (ts-tls S) (ts-npid S) (ts-nsid S))
                 cs)
wfl-like-after-delete-denied S cs sid u vis pid p pdel q h hpa hq hb hdel
  rewrite wfl-delete-answers S (wfl-like sid pid ∷ cs) sid pid u vis p q h hpa hq
  rewrite wfl-like-denied-answers
            (tstore (ts-accs S)
                    (t-update-post (λ r → record r { tp-status = deleted }) pid (ts-posts S))
                    (ts-sess S) (ts-fols S) (ts-tls S) (ts-npid S) (ts-nsid S))
            cs sid pid u vis
            (trans (wfr-valid-other-fields-inert S
                    (t-update-post (λ r → record r { tp-status = deleted }) pid (ts-posts S))
                    (ts-fols S) (ts-tls S) (ts-npid S) (ts-nsid S) sid)
                   h)
            (wfl-can-read?-deleted-false
               S (t-update-post (λ r → record r { tp-status = deleted }) pid (ts-posts S))
               u pid pdel hb hdel)
  = refl

-- The private-reply denials: the replier `w` (who can read the parent)
-- publishes under it — the reply is `followers-only` (`t-reply-vis`), the
-- row `wfr-post-at-after-reply` finds under the counter's id — and the
-- non-follower `v` of `w` likes the reply: `denied`
-- (`failed-like-post` on the private reply), while the follower of `w`
-- likes it: `success` (`like-post`).
wfl-like-after-private-reply-denied :
  ∀ S cs wsid vsid w v dv dvv txt ppid ppost →
  t-valid? S wsid ≡ just (w , dv) →
  t-can-read? S w ppid ≡ true →
  t-post-at S ppid ≡ just ppost →
  tp-vis ppost ≡ followers-only →
  (ts-npid S ≟ₙ ts-npid S) ≡ yes refl →
  t-valid? S vsid ≡ just (v , dvv) →
  fol-∈? (v , w) (ts-fols S) ≡ false →
  proj₂ (wfl-seq S (wfl-publish wsid txt (just ppid) ∷
                    wfl-like vsid (ts-npid S) ∷ cs)) ≡
  tr-created-post (ts-npid S) ∷ tr-denied ∷
  proj₂ (wfl-seq (tstore (ts-accs S)
                         (tpost (ts-npid S) w txt (t-reply-vis dv (tp-vis ppost))
                                live [] [] (just ppid)
                          ∷ t-update-post (λ pp → record pp { tp-replies = (ts-npid S) ∷ tp-replies pp })
                                          ppid (ts-posts S))
                         (ts-sess S) (ts-fols S) ((ts-npid S) ∷ ts-tls S)
                         (suc (ts-npid S)) (ts-nsid S))
                 cs)
wfl-like-after-private-reply-denied S cs wsid vsid w v dv dvv txt ppid ppost hw hcr hpa hvis hlookup hv hnf
  rewrite wfl-publish-answers S (wfl-like vsid (ts-npid S) ∷ cs) wsid txt ppid w dv ppost hw hcr hpa
  rewrite wfl-like-denied-answers
            (tstore (ts-accs S)
                    (tpost (ts-npid S) w txt (t-reply-vis dv (tp-vis ppost))
                           live [] [] (just ppid)
                    ∷ t-update-post (λ pp → record pp { tp-replies = (ts-npid S) ∷ tp-replies pp })
                                    ppid (ts-posts S))
                    (ts-sess S) (ts-fols S) ((ts-npid S) ∷ ts-tls S)
                    (suc (ts-npid S)) (ts-nsid S))
            cs vsid (ts-npid S) v dvv
            (trans (wfr-valid-other-fields-inert S
                    (tpost (ts-npid S) w txt (t-reply-vis dv (tp-vis ppost))
                           live [] [] (just ppid)
                    ∷ t-update-post (λ pp → record pp { tp-replies = (ts-npid S) ∷ tp-replies pp })
                                    ppid (ts-posts S))
                    (ts-fols S) ((ts-npid S) ∷ ts-tls S)
                    (suc (ts-npid S)) (ts-nsid S) vsid)
                   hv)
            (wfl-can-read?-private-reply-false
               (tstore (ts-accs S)
                       (tpost (ts-npid S) w txt (t-reply-vis dv (tp-vis ppost))
                              live [] [] (just ppid)
                       ∷ t-update-post (λ pp → record pp { tp-replies = (ts-npid S) ∷ tp-replies pp })
                                       ppid (ts-posts S))
                       (ts-sess S) (ts-fols S) ((ts-npid S) ∷ ts-tls S)
                       (suc (ts-npid S)) (ts-nsid S))
               (tpost (ts-npid S) w txt (t-reply-vis dv (tp-vis ppost))
                      live [] [] (just ppid)
               ∷ t-update-post (λ pp → record pp { tp-replies = (ts-npid S) ∷ tp-replies pp })
                               ppid (ts-posts S))
               v w (ts-npid S)
               (tpost (ts-npid S) w txt (t-reply-vis dv (tp-vis ppost)) live [] [] (just ppid))
               (wfr-post-at-after-reply S w txt (t-reply-vis dv (tp-vis ppost)) ppid hlookup)
               refl refl (wfr-reply-followers-only-vis dv ppost hvis) hnf)
  = refl

-- The follower's like succeeds, so the tail runs on the store the like
-- leaves: the reply row's like list gains `v` (the update wraps the post
-- table the publish left — the §20.4 post-state, carried through).
wfl-like-after-private-reply-success :
  ∀ S cs wsid vsid w v dv dvv txt ppid ppost →
  t-valid? S wsid ≡ just (w , dv) →
  t-can-read? S w ppid ≡ true →
  t-post-at S ppid ≡ just ppost →
  tp-vis ppost ≡ followers-only →
  (ts-npid S ≟ₙ ts-npid S) ≡ yes refl →
  t-valid? S vsid ≡ just (v , dvv) →
  fol-∈? (v , w) (ts-fols S) ≡ true →
  proj₂ (wfl-seq S (wfl-publish wsid txt (just ppid) ∷
                    wfl-like vsid (ts-npid S) ∷ cs)) ≡
  tr-created-post (ts-npid S) ∷ tr-success ∷
  proj₂ (wfl-seq (tstore (ts-accs S)
                         (t-update-post (λ r → record r { tp-likes = t-add-like v (tp-likes r) })
                                        (ts-npid S)
                                        (tpost (ts-npid S) w txt (t-reply-vis dv (tp-vis ppost))
                                               live [] [] (just ppid)
                                        ∷ t-update-post (λ pp → record pp { tp-replies = (ts-npid S) ∷ tp-replies pp })
                                                        ppid (ts-posts S)))
                         (ts-sess S) (ts-fols S) ((ts-npid S) ∷ ts-tls S)
                         (suc (ts-npid S)) (ts-nsid S))
                 cs)
wfl-like-after-private-reply-success S cs wsid vsid w v dv dvv txt ppid ppost hw hcr hpa hvis hlookup hv hnf
  rewrite wfl-publish-answers S (wfl-like vsid (ts-npid S) ∷ cs) wsid txt ppid w dv ppost hw hcr hpa
  rewrite wfl-like-answers
            (tstore (ts-accs S)
                    (tpost (ts-npid S) w txt (t-reply-vis dv (tp-vis ppost))
                           live [] [] (just ppid)
                    ∷ t-update-post (λ pp → record pp { tp-replies = (ts-npid S) ∷ tp-replies pp })
                                    ppid (ts-posts S))
                    (ts-sess S) (ts-fols S) ((ts-npid S) ∷ ts-tls S)
                    (suc (ts-npid S)) (ts-nsid S))
            cs vsid (ts-npid S) v dvv
            (trans (wfr-valid-other-fields-inert S
                    (tpost (ts-npid S) w txt (t-reply-vis dv (tp-vis ppost))
                           live [] [] (just ppid)
                    ∷ t-update-post (λ pp → record pp { tp-replies = (ts-npid S) ∷ tp-replies pp })
                                    ppid (ts-posts S))
                    (ts-fols S) ((ts-npid S) ∷ ts-tls S)
                    (suc (ts-npid S)) (ts-nsid S) vsid)
                   hv)
            (wfl-can-read?-private-reply-true
               (tstore (ts-accs S)
                       (tpost (ts-npid S) w txt (t-reply-vis dv (tp-vis ppost))
                              live [] [] (just ppid)
                       ∷ t-update-post (λ pp → record pp { tp-replies = (ts-npid S) ∷ tp-replies pp })
                                       ppid (ts-posts S))
                       (ts-sess S) (ts-fols S) ((ts-npid S) ∷ ts-tls S)
                       (suc (ts-npid S)) (ts-nsid S))
               (tpost (ts-npid S) w txt (t-reply-vis dv (tp-vis ppost))
                      live [] [] (just ppid)
               ∷ t-update-post (λ pp → record pp { tp-replies = (ts-npid S) ∷ tp-replies pp })
                               ppid (ts-posts S))
               v w (ts-npid S)
               (tpost (ts-npid S) w txt (t-reply-vis dv (tp-vis ppost)) live [] [] (just ppid))
               (wfr-post-at-after-reply S w txt (t-reply-vis dv (tp-vis ppost)) ppid hlookup)
               refl refl (wfr-reply-followers-only-vis dv ppost hvis) hnf)
  = refl

--------------------------------------------------------------------------------
-- 21. Shared test fixtures: the one post-state fact the fixture layer adds
--
-- `tests/common/mod.rs` is the fixture surface the flow tests build on: a
-- migrated, self-removing `TempDb`; the idempotent `seed_private_account`
-- (a `Register` step followed by the `accounts.default_visibility` flip —
-- the pre-state no `Step` produces, the convention `src/step.rs`'s
-- `make_followers_only` uses, so a private account is reachable without
-- touching the spec); and the `Fixture` builder whose `user` /
-- `private_user` / `login` / `follow` / `unfollow` / `post` / `reply` /
-- `like` / `unlike` / `delete` wrappers each run one production `Command`
-- through the real `Step`.
--
-- `tests/fixtures.rs` pins the builder's post-state against a model written
-- from the `Step` constructors.  That model reproduces equations this file
-- already proves, so the fixture layer adds no new spec facts and this
-- section restates none of them: a fixture run *is* a `t-step` run, the
-- properties cite §8.6 (`t-register-fresh`, `t-login-success`, `t-follow`,
-- `t-unfollow`, `t-publish-post`, `t-publish-reply`, `t-reply-vis`,
-- `t-like`, `t-unlike`, `t-delete`), the accessors they read back through
-- are §7.4, the stored schema is §2, and re-seeding a reopened database is
-- §1 (`boot-preserves-data`, `boot-db-idem`).  A fixture-level lemma would
-- be one of those with the fixture's arguments filled in, which carries no
-- content of its own.
--
-- One equation is *not* an instance of any of them: the properties drive
-- replies from a `followers-only` parent and from a `followers-only`
-- replier, and `t-reply-vis` leaves the result as `t-reply-vis dv
-- followers-only`, which only §19's `wfr-reply-followers-only-vis`
-- collapses to `followers-only` in both cases.  21.1 is that collapse at
-- the concrete post-state the fixture reads back.
--
-- Every lemma here is postulate-free.
--------------------------------------------------------------------------------

-- 21.1 A reply to a `followers-only` parent is `followers-only` whatever the
-- replier's default — `new-reply-private`: `t-publish-reply` (§8.6), with
-- `wfr-reply-followers-only-vis` (§19) collapsing `t-reply-vis` to
-- `followers-only`.  `tests/fixtures.rs`'s
-- `prop_fixture_reply_inherits_the_parent_visibility` drives both the
-- parent's and the replier's default and asserts the stored visibility,
-- and `fixture_builds_users_follows_and_posts_of_each_level` reads it back
-- out of the `posts` table.
fx-reply-private-parent :
  ∀ S sid txt ppid u dv ppost →
  t-valid? S sid ≡ just (u , dv) →
  t-can-read? S u ppid ≡ true →
  t-post-at S ppid ≡ just ppost →
  tp-vis ppost ≡ followers-only →
  t-step S (tc-publish sid txt (just ppid)) ≡
  (tstore (ts-accs S)
          (tpost (ts-npid S) u txt followers-only live [] [] (just ppid)
            ∷ t-update-post (λ pp → record pp { tp-replies = (ts-npid S) ∷ tp-replies pp })
                            ppid (ts-posts S))
          (ts-sess S) (ts-fols S) ((ts-npid S) ∷ ts-tls S)
          (suc (ts-npid S)) (ts-nsid S) ,
   tr-created-post (ts-npid S))
fx-reply-private-parent S sid txt ppid u dv ppost h hcr hpa hvis
  rewrite sym (wfr-reply-followers-only-vis dv ppost hvis)
  = t-publish-reply S sid txt ppid u dv ppost h hcr hpa
--------------------------------------------------------------------------------
-- 22. Post status invariants: the flip, the frames, and the second delete
--
-- `tests/step.rs`'s `prop_post_status_invariants` walks a random command
-- sequence and after every step checks that the stored status of each post
-- matches the model's, that the set of deleted ids grows by at most one and
-- only on a `Delete` that succeeds as the author, and that no other command
-- moves a status; `prop_post_status_persistence_restarts` re-runs the same
-- sequence across a database restart.  `src/step.rs` pins the two corner
-- cases: `delete_twice_stays_a_tombstone` (the second delete succeeds and
-- the row is the same tombstone) and `deleted_post_denies_like_and_reply`
-- (a deleted post is unreadable, so `like`, `unlike` and a reply to it are
-- `Denied`).
--
-- §8.6's post-state equations (`t-publish-post`, `t-publish-reply`,
-- `t-delete`, `t-like`, `t-unlike`) say which store a command leaves, but
-- not what its *rows* look like afterwards — §20's read-after-delete flow
-- took the tombstone lookup as a hypothesis (`hbridge`).  22.1 is the list
-- machinery those row facts need (`posts-lookup` and `t-update-post` under
-- an opaque decision), 22.2 the delete facts (the flip, the frame, and the
-- second delete), 22.3 the like/unlike frames, and 22.4 the publish facts
-- (the created row is live and findable; the other rows keep theirs).
--
-- What this section does *not* restate: a failed or expired publish or
-- delete leaves the whole store untouched (`wf-publish-expired-inert`,
-- `wf-publish-denied-inert`, `wf-delete-expired-inert`,
-- `wf-delete-missing-inert`, `t-delete-failed`, and §13's like/unlike
-- inertness), which is stronger than status invariance; the created rows are
-- `live` in §8.6's post-states; a deleted post is unreadable
-- (`wfl-can-read?-deleted-false`, §19) and so denied to like, unlike and
-- reply; `follow`/`unfollow` and the access commands keep `ts-posts`
-- (`wfr-post-at-fols-inert`, §19.3, and §8.6's post-states); and a restart
-- preserves the stored rows (§1's `boot-preserves-data`, `boot-db-idem`).
--
-- Every lemma here is postulate-free.
--------------------------------------------------------------------------------

-- 22.1 The list machinery: `posts-lookup` and `t-update-post` under an
-- opaque decision
--
-- `tp-id p ≟ₙ pid` never reduces for a variable store, so driving a `with`
-- on it refines the goal by *annotating* the matched subterm instead of
-- reducing it — and an annotated `t-update-post` blocks the lookup inside
-- it.  The lemmas below drive their decisions once and close each branch
-- with a term-mode equation whose type matches the reduced goal; the frame
-- lemma drives the decision that occurs in its hypothesis first, so the
-- goal's `t-update-post` is the only annotated subterm left.

-- The head row is what the lookup finds, when its id is the key.
wf-posts-lookup-here :
  ∀ (p : TPost) (ps : List TPost) (pid : Nat) →
  tp-id p ≡ pid →
  posts-lookup (p ∷ ps) pid ≡ just p
wf-posts-lookup-here p ps pid eq
  with tp-id p ≟ₙ pid
... | yes _ = refl
... | no ¬a = ⊥-elim (¬a eq)

-- A head whose id is not the key is invisible to the lookup.
wf-posts-lookup-skip :
  ∀ (p : TPost) (ps : List TPost) (pid : Nat) →
  tp-id p ≢ pid →
  posts-lookup (p ∷ ps) pid ≡ posts-lookup ps pid
wf-posts-lookup-skip p ps pid ne
  with tp-id p ≟ₙ pid
... | yes e = ⊥-elim (ne e)
... | no _ = refl

-- The scan lemma: a row found under `pid` is found again under `pid` after
-- the update, with `g` applied — the id-preserving `g` is what keeps the
-- key matchable.  (`t-delete`, `t-like`, `t-unlike` and the reply update
-- all instantiate this; `wfr-read-after-delete-denied`'s `hbridge` is the
-- delete instance.)
wf-update-post-lookup-after :
  ∀ (g : TPost → TPost) (pid : Nat) (rows : List TPost) →
  (∀ r → tp-id (g r) ≡ tp-id r) →
  ∀ {p} → posts-lookup rows pid ≡ just p →
  posts-lookup (t-update-post g pid rows) pid ≡ just (g p)
wf-update-post-lookup-after g pid [] gid ()
wf-update-post-lookup-after g pid (p ∷ ps) gid h
  with tp-id p ≟ₙ pid | h
... | yes eq | refl =
    wf-posts-lookup-here (g p) ps pid (trans (gid p) eq)
... | no ¬a | h =
    trans (wf-posts-lookup-skip p (t-update-post g pid ps) pid ¬a)
          (wf-update-post-lookup-after g pid ps gid h)

-- The frame lemma: an id other than the updated one finds the very same row
-- before and after — the row's status, text and lists with it.
wf-update-post-lookup-frame :
  ∀ (g : TPost → TPost) (pid other : Nat) (rows : List TPost) →
  (∀ r → tp-id (g r) ≡ tp-id r) →
  other ≢ pid →
  ∀ {q} → posts-lookup rows other ≡ just q →
  posts-lookup (t-update-post g pid rows) other ≡ just q
wf-update-post-lookup-frame g pid other [] gid ne h =
  ⊥-elim (nothing≢just h)
wf-update-post-lookup-frame g pid other (p ∷ ps) gid ne h
  with tp-id p ≟ₙ other | tp-id p ≟ₙ pid | h
... | yes e2 | yes eq | _ = ⊥-elim (ne (trans (sym e2) eq))
... | yes e2 | no ¬a | h =
    trans (wf-posts-lookup-here p (t-update-post g pid ps) other e2) h
... | no n2 | yes eq | h =
    trans (wf-posts-lookup-skip (g p) ps other
                                (λ e → n2 (trans (sym (gid p)) e)))
          h
... | no n2 | no ¬a | h =
    trans (wf-posts-lookup-skip p (t-update-post g pid ps) other n2)
          (wf-update-post-lookup-frame g pid other ps gid ne h)

-- 22.2 Delete: the flip, the frame, and the second delete
--
-- `t-delete` (§8.6) says the author's delete leaves the store with the
-- row's status flipped and nothing else moved.  These are the row-level
-- facts: the deleted post is still findable — the tombstone — and every
-- other id still finds the same row, so the deleted set grows by exactly
-- the deleted id.

-- After a successful delete the post is a findable tombstone: the same row
-- with `deleted` in its status field.
wf-delete-status-flip :
  ∀ S sid pid u vis p (q : tp-author p ≡ u) →
  t-valid? S sid ≡ just (u , vis) →
  t-post-at S pid ≡ just p →
  (tp-author p ≟ₛ u) ≡ yes q →
  t-post-at (proj₁ (t-step S (tc-delete sid pid))) pid ≡
  just (record p { tp-status = deleted })
wf-delete-status-flip S sid pid u vis p q h hpa hq
  rewrite t-delete S sid pid u vis p q h hpa hq
  = wf-update-post-lookup-after (λ r → record r { tp-status = deleted })
                                pid (ts-posts S) (λ r → refl) hpa

-- Every other id finds the same row after the delete — its status with it.
wf-delete-status-frame :
  ∀ S sid pid u vis p (q : tp-author p ≡ u) →
  t-valid? S sid ≡ just (u , vis) →
  t-post-at S pid ≡ just p →
  (tp-author p ≟ₛ u) ≡ yes q →
  ∀ other p' →
  other ≢ pid →
  t-post-at S other ≡ just p' →
  t-post-at (proj₁ (t-step S (tc-delete sid pid))) other ≡ just p'
wf-delete-status-frame S sid pid u vis p q h hpa hq other p' ne hpa'
  rewrite t-delete S sid pid u vis p q h hpa hq
  = wf-update-post-lookup-frame (λ r → record r { tp-status = deleted })
                                pid other (ts-posts S) (λ r → refl) ne hpa'

-- Flipping an already-deleted row gives the same row: the second delete of
-- a tombstone is a no-op on the row.
wf-delete-row-idem :
  ∀ (p : TPost) →
  record (record p { tp-status = deleted }) { tp-status = deleted } ≡
        record p { tp-status = deleted }
wf-delete-row-idem (tpost pid auth txt vis st likes replies parent) = refl

-- The second delete succeeds: the store it finds is the one the first
-- delete left, the tombstone is still there, and the author check still
-- passes (`tp-author` of the flipped row is the author's, by refl).
wf-delete-twice :
  ∀ S sid pid u vis p (q : tp-author p ≡ u) →
  t-valid? S sid ≡ just (u , vis) →
  t-post-at S pid ≡ just p →
  (tp-author p ≟ₛ u) ≡ yes q →
  t-step (proj₁ (t-step S (tc-delete sid pid))) (tc-delete sid pid) ≡
  (tstore (ts-accs S)
          (t-update-post (λ r → record r { tp-status = deleted })
                         pid (t-update-post (λ r → record r { tp-status = deleted })
                                            pid (ts-posts S)))
          (ts-sess S) (ts-fols S) (ts-tls S) (ts-npid S) (ts-nsid S) ,
   tr-success)
wf-delete-twice S sid pid u vis p q h hpa hq
  rewrite t-delete S sid pid u vis p q h hpa hq
  = t-delete (tstore (ts-accs S)
                     (t-update-post (λ r → record r { tp-status = deleted })
                                    pid (ts-posts S))
                     (ts-sess S) (ts-fols S) (ts-tls S) (ts-npid S) (ts-nsid S))
             sid pid u vis (record p { tp-status = deleted }) q
             (trans (wfr-valid-other-fields-inert S
                       (t-update-post (λ r → record r { tp-status = deleted })
                                      pid (ts-posts S))
                       (ts-fols S) (ts-tls S) (ts-npid S) (ts-nsid S) sid)
                    h)
             (wf-update-post-lookup-after (λ r → record r { tp-status = deleted })
                                          pid (ts-posts S) (λ r → refl) hpa)
             hq

-- And the row after the second delete is the same tombstone: the deleted
-- set neither grows nor shrinks.
wf-delete-twice-status :
  ∀ S sid pid u vis p (q : tp-author p ≡ u) →
  t-valid? S sid ≡ just (u , vis) →
  t-post-at S pid ≡ just p →
  (tp-author p ≟ₛ u) ≡ yes q →
  t-post-at (proj₁ (t-step (proj₁ (t-step S (tc-delete sid pid)))
                                     (tc-delete sid pid))) pid ≡
  just (record p { tp-status = deleted })
wf-delete-twice-status S sid pid u vis p q h hpa hq
  rewrite wf-delete-twice S sid pid u vis p q h hpa hq
  = trans (wf-update-post-lookup-after (λ r → record r { tp-status = deleted })
                                       pid
                                       (t-update-post (λ r → record r { tp-status = deleted })
                                                      pid (ts-posts S))
                                       (λ r → refl)
                                       (wf-update-post-lookup-after (λ r → record r { tp-status = deleted })
                                                                    pid (ts-posts S)
                                                                    (λ r → refl) hpa))
          (cong just (wf-delete-row-idem p))

-- 22.3 Like and unlike: the frames
--
-- `t-like` / `t-unlike` (§8.6) move nothing but the like list: the updated
-- row keeps its status (`record p { tp-likes = ... }` preserves `tp-status`
-- by refl), and every other id frames through the update, whose `g`
-- preserves `tp-id` by refl.

wf-like-status-frame :
  ∀ S sid pid u vis other p' →
  t-valid? S sid ≡ just (u , vis) →
  t-can-read? S u pid ≡ true →
  other ≢ pid →
  t-post-at S other ≡ just p' →
  t-post-at (proj₁ (t-step S (tc-like sid pid))) other ≡ just p'
wf-like-status-frame S sid pid u vis other p' h hcr ne hpa'
  rewrite t-like S sid pid u vis h hcr
  = wf-update-post-lookup-frame (λ p → record p { tp-likes = t-add-like u (tp-likes p) })
                                pid other (ts-posts S) (λ p → refl) ne hpa'

wf-unlike-status-frame :
  ∀ S sid pid u vis other p' →
  t-valid? S sid ≡ just (u , vis) →
  t-can-read? S u pid ≡ true →
  other ≢ pid →
  t-post-at S other ≡ just p' →
  t-post-at (proj₁ (t-step S (tc-unlike sid pid))) other ≡ just p'
wf-unlike-status-frame S sid pid u vis other p' h hcr ne hpa'
  rewrite t-unlike S sid pid u vis h hcr
  = wf-update-post-lookup-frame (λ p → record p { tp-likes = t-remove-like u (tp-likes p) })
                                pid other (ts-posts S) (λ p → refl) ne hpa'

-- 22.4 Publish: the created row is live and findable; the others keep theirs
--
-- `t-publish-post` / `t-publish-reply` (§8.6) store the new row with
-- `live`; the lookups below find it through `wf-posts-lookup-here`, whose
-- head decision is driven internally — so (unlike §19's
-- `wfr-post-at-after-reply`) no `(ts-npid S ≟ₙ ts-npid S)` hypothesis is
-- needed.  A top-level post prepends, so every id but the new one skips the
-- head; a reply updates the parent row in place (`tp-status` preserved by
-- refl) and frames every other id through the reply update.

wf-publish-post-live :
  ∀ S sid txt u dv →
  t-valid? S sid ≡ just (u , dv) →
  t-post-at (proj₁ (t-step S (tc-publish sid txt nothing))) (ts-npid S) ≡
  just (tpost (ts-npid S) u txt dv live [] [] nothing)
wf-publish-post-live S sid txt u dv h
  rewrite t-publish-post S sid txt u dv h
  = wf-posts-lookup-here (tpost (ts-npid S) u txt dv live [] [] nothing)
                         (ts-posts S) (ts-npid S) refl

wf-publish-reply-live :
  ∀ S sid txt ppid u dv ppost →
  t-valid? S sid ≡ just (u , dv) →
  t-can-read? S u ppid ≡ true →
  t-post-at S ppid ≡ just ppost →
  t-post-at (proj₁ (t-step S (tc-publish sid txt (just ppid)))) (ts-npid S) ≡
  just (tpost (ts-npid S) u txt (t-reply-vis dv (tp-vis ppost))
               live [] [] (just ppid))
wf-publish-reply-live S sid txt ppid u dv ppost h hcr hpa
  rewrite t-publish-reply S sid txt ppid u dv ppost h hcr hpa
  = wf-posts-lookup-here (tpost (ts-npid S) u txt (t-reply-vis dv (tp-vis ppost))
                                live [] [] (just ppid))
                         (t-update-post (λ pp → record pp { tp-replies = (ts-npid S) ∷ tp-replies pp })
                                        ppid (ts-posts S))
                         (ts-npid S) refl

wf-publish-post-status-frame :
  ∀ S sid txt u dv other →
  t-valid? S sid ≡ just (u , dv) →
  other ≢ ts-npid S →
  t-post-at (proj₁ (t-step S (tc-publish sid txt nothing))) other ≡
  t-post-at S other
wf-publish-post-status-frame S sid txt u dv other h ne
  rewrite t-publish-post S sid txt u dv h
  = wf-posts-lookup-skip (tpost (ts-npid S) u txt dv live [] [] nothing)
                         (ts-posts S) other (λ e → ne (sym e))

wf-publish-reply-status-frame :
  ∀ S sid txt ppid u dv ppost other p' →
  t-valid? S sid ≡ just (u , dv) →
  t-can-read? S u ppid ≡ true →
  t-post-at S ppid ≡ just ppost →
  other ≢ ts-npid S →
  other ≢ ppid →
  t-post-at S other ≡ just p' →
  t-post-at (proj₁ (t-step S (tc-publish sid txt (just ppid)))) other ≡ just p'
wf-publish-reply-status-frame S sid txt ppid u dv ppost other p' h hcr hpa ne nne hpa'
  rewrite t-publish-reply S sid txt ppid u dv ppost h hcr hpa
  = trans (wf-posts-lookup-skip (tpost (ts-npid S) u txt (t-reply-vis dv (tp-vis ppost))
                                       live [] [] (just ppid))
                                (t-update-post (λ pp → record pp { tp-replies = (ts-npid S) ∷ tp-replies pp })
                                               ppid (ts-posts S))
                                other (λ e → ne (sym e)))
          (wf-update-post-lookup-frame (λ pp → record pp { tp-replies = (ts-npid S) ∷ tp-replies pp })
                                       ppid other (ts-posts S) (λ pp → refl) nne hpa')

--------------------------------------------------------------------------------
-- 23 The reply list: growth and preservation
--
-- The spec obligations that mention `Post.replies` — the list `post-at`
-- reads back and `returned-post` carries — mapped to the tests and the
-- proofs that check the same equations:
--
--   * `only-valid-replies`, soundness (every listed reply is a stored child
--     of the queried post and is not the post itself) ↔
--     `tests/world.rs::prop_post_at_lists_its_replies` ↔
--     `s-replies-desc-valid` (§7.3).
--   * `only-valid-replies`, completeness (every stored child is listed) ↔
--     `tests/world.rs::prop_post_at_lists_its_replies` ↔
--     `s-replies-desc-complete` (§7.3).
--   * `no-duplicate-replies` ↔ `tests/world.rs::prop_post_at_lists_its_replies`
--     and `tests/step.rs::prop_reply_list_growth` (after every publish) ↔
--     `s-replies-desc-uniq` (§7.3), `wf-sord-uniq` and `wf-reply-growth`
--     (this section).
--   * `only-valid-replies` (soundness and completeness) and
--     `no-duplicate-replies` over a *growing* list ↔
--     `tests/step.rs::prop_reply_list_growth` — after every one of a seed's
--     publishes, over two parents at once ↔ `wf-reply-growth` (this section).
--   * `successful-reply` (the parent's replies gain `pid ∷ preplies`, newest
--     first) ↔ `tests/step.rs::prop_publish` and
--     `prop_reply_list_growth`, `src/step.rs::publish_reply_extends_its_parent`
--     and `src/step.rs::publish_replies_accumulate_newest_first`,
--     `tests/tweet_flow.rs::reply_visibility_follows_the_parent`,
--     `tests/mutation_flow.rs::delete_keeps_the_reply_list` ↔
--     `t-publish-reply` (§8.6), `wf-reply-updates-parent` (§12.4),
--     `wf-reply-parent-row-after` and `wf-reply-growth` (this section).
--   * `failed-reply` (an unreadable parent leaves the world untouched) ↔
--     `tests/step.rs::prop_publish` and `prop_expired_inert`,
--     `tests/mutation_flow.rs::delete_keeps_the_reply_list` (a reply to a
--     tombstone) ↔
--     `t-publish-reply-denied` (§8.6), `wf-publish-denied-inert` (§12).
--   * `read-post-logged-in` / `read-post-anonymously` (`returned-post`
--     carries `Post.replies`) ↔ `tests/step.rs::prop_read_post*`,
--     `prop_reply_list_growth` and
--     `tests/mutation_flow.rs::delete_keeps_the_reply_list` (a tombstone
--     carries no list) ↔ `t-read-post` and `t-return` (§8.6).
--   * `delete-post` / `like-post` / `unlike-post` (`Post.replies` unchanged)
--     ↔ `tests/step.rs::prop_delete`, `prop_like_unlike` and
--     `prop_reply_list_growth` (after the delete),
--     `src/step.rs::delete_keeps_the_replies_list` and
--     `tests/mutation_flow.rs::delete_keeps_the_reply_list` ↔
--     `wf-delete-replies-kept`, `wf-like-replies-kept` and
--     `wf-unlike-replies-kept` (this section), over `t-delete`, `t-like`,
--     `t-unlike` (§8.6).
--
-- The growth lemmas: a reply prepends a fresh id to the parent's reply list
-- (`wf-reply-updates-parent`, §12.4), the counter hands the fresh ids out in
-- ascending order (`wf-fresh-pid`, §12.3), so a sequence of `k` replies
-- leaves the parent's reply list strictly descending — hence duplicate-free
-- (`no-duplicate-replies`) — and complete over the ids the flow issued
-- (`only-valid-replies`, the completeness half).  `wf-reply-growth` states
-- exactly that over the sequence the property drives, and
-- `tests/step.rs::prop_reply_list_growth` checks the same equations on the
-- stored rows after every publish.
--
-- Every lemma here is postulate-free.
--------------------------------------------------------------------------------

-- Strict descent implies duplicate-freeness: the head is below every element
-- of the tail, so it is not an element of it, and the tail descends again.
-- This is the `no-duplicate-replies` shape of an arbitrary descending list
-- (the reply-list-specific one is `s-replies-desc-uniq`, §7.3).
wf-sord-uniq : ∀ {xs : List Nat} → SOrd xs → uniq xs
wf-sord-uniq {[]}     sord-nil            = tt
wf-sord-uniq {x ∷ xs} (sord-cons hl hord) =
  uniq-cons x xs (λ m∈ → <-irrefl refl (hl m∈)) (wf-sord-uniq hord)

-- A below-counter fact: an id below the counter is not the counter.
wf-<⇒≢ : ∀ {x y : Nat} → x < y → y ≢ x
wf-<⇒≢ {x} {y} h eq = <-irrefl refl (subst (λ z → x < z) eq h)

-- The head of an append is in the append: `x ∈ xs ++ (x ∷ ys)` — the shape
-- of the growth lemma's membership clause at the fresh head id.
wf-∈-append-l : ∀ (xs ys : List Nat) {x : Nat} → x ∈ xs ++ (x ∷ ys)
wf-∈-append-l []       ys = here
wf-∈-append-l (z ∷ zs) ys = there (wf-∈-append-l zs ys)

-- The ids a reply sequence issues, ascending from the counter: `publish`
-- hands out `ts-npid S`, then `suc (ts-npid S)`, and so on, so the `k`
-- replies of a sequence are issued at `k ∷ (k+1) ∷ …`.
wf-iota-from : Nat → Nat → List Nat
wf-iota-from k zero    = []
wf-iota-from k (suc j) = k ∷ wf-iota-from (suc k) j

-- `t-can-read?` decides `true` for an `everyone` live post, whatever the
-- reader: the visibility branch answers before any follow edge is read.
-- The decisions are driven in the order the definition hides them — the
-- lookup, then the status, then the visibility.
wf-can-read?-everyone-live :
  ∀ S u ppid ppost →
  t-post-at S ppid ≡ just ppost →
  tp-status ppost ≡ live →
  tp-vis ppost ≡ everyone →
  t-can-read? S u ppid ≡ true
wf-can-read?-everyone-live S u ppid ppost hpa hstatus hvis
  with t-post-at S ppid | hpa
... | just p | refl
  with tp-status p | hstatus
... | live | refl
  with tp-vis p | hvis
... | everyone | refl = refl

-- The parent row after a successful reply: the reply update rewrites the
-- parent row in place, so the lookup finds the same row with the new id
-- prepended to its reply list — the row-level `successful-reply` clause
-- (`ppost' ≡ post … (pid ∷ preplies) pparent`), and the bridge the growth
-- lemma's induction steps through.
wf-reply-parent-row-after :
  ∀ S sid txt ppid u dv ppost →
  ppid < ts-npid S →
  t-valid? S sid ≡ just (u , dv) →
  t-can-read? S u ppid ≡ true →
  t-post-at S ppid ≡ just ppost →
  t-post-at (proj₁ (t-step S (tc-publish sid txt (just ppid)))) ppid ≡
  just (record ppost { tp-replies = (ts-npid S) ∷ tp-replies ppost })
wf-reply-parent-row-after S sid txt ppid u dv ppost hpid h hcr hpa
  rewrite t-publish-reply S sid txt ppid u dv ppost h hcr hpa
  = trans (wf-posts-lookup-skip
             (tpost (ts-npid S) u txt (t-reply-vis dv (tp-vis ppost))
                    live [] [] (just ppid))
             (t-update-post (λ pp → record pp { tp-replies = (ts-npid S) ∷ tp-replies pp })
                            ppid (ts-posts S))
             ppid (wf-<⇒≢ hpid))
          (wf-update-post-lookup-after
             (λ pp → record pp { tp-replies = (ts-npid S) ∷ tp-replies pp })
             ppid (ts-posts S) (λ pp → refl) hpa)

-- The reply commands of the sequence: one `publish` per text, all answering
-- the same parent.
wf-reply-cmds : Nat → Nat → List String → List WFMut
wf-reply-cmds _   _   []          = []
wf-reply-cmds sid ppid (txt ∷ txs) =
  wfm-publish sid txt (just ppid) ∷ wf-reply-cmds sid ppid txs

-- The first reply of the sequence, over `wfm-seq`: the store the rest of the
-- flow starts from is the one `t-publish-reply` (§8.6) prescribes.
wfm-seq-reply-cons :
  ∀ S sid txt ppid txs →
  proj₁ (wfm-seq S (wf-reply-cmds sid ppid (txt ∷ txs))) ≡
  proj₁ (wfm-seq (proj₁ (t-step S (tc-publish sid txt (just ppid))))
                 (wf-reply-cmds sid ppid txs))
wfm-seq-reply-cons S sid txt ppid txs
  with t-step S (tc-publish sid txt (just ppid))
... | (S′ , _) = refl

-- Membership in the empty list is absurd (the base case of the growth
-- lemma's membership clause).
wf-∈-[]-⊥ : ∀ {x : Nat} → x ∈ [] → ⊥
wf-∈-[]-⊥ ()

-- The growth of the reply list over a sequence of replies: when the parent
-- is a readable `everyone` post whose reply list is strictly descending with
-- every id below the counter, and the counter is above the parent's id, then
-- after the sequence of `k` replies the parent's row is findable, and its
-- reply list is
--
--   * the issued ids newest first — `reverse (wf-iota-from (ts-npid S) k)`,
--     the order `successful-reply` prepends them in — appended to the list
--     the parent had;
--   * strictly descending, hence duplicate-free (`no-duplicate-replies`);
--   * complete over the ids the sequence issued (`only-valid-replies`, the
--     completeness half: every id `wf-iota-from` lists is in the reply
--     list).
--
-- The induction steps through one reply at a time: the first step's store is
-- `t-publish-reply`'s post-state (`wfm-seq-reply-cons`), its parent row is
-- the in-place update (`wf-reply-parent-row-after`'s ingredients), the
-- session stays valid (`wfr-valid-other-fields-inert`, §19.3), the parent
-- stays readable (the row keeps its status and visibility, and the `everyone`
-- branch answers before any edge is read), and the counter is above the old
-- one (`wf-<⇒≢`, `n<1+n`).  `tests/step.rs::prop_reply_list_growth` checks
-- these same equations on the stored rows after every publish.
wf-reply-growth :
  ∀ (S : TStore) (sid ppid : Nat) (u : String) (dv : Visibility)
    (ppost : TPost) (txs : List String) →
  ppid < ts-npid S →
  t-valid? S sid ≡ just (u , dv) →
  t-post-at S ppid ≡ just ppost →
  tp-status ppost ≡ live →
  tp-vis ppost ≡ everyone →
  SOrd (tp-replies ppost) →
  (∀ {y} → y ∈ tp-replies ppost → y < ts-npid S) →
  ∃[ q ] (t-post-at (proj₁ (wfm-seq S (wf-reply-cmds sid ppid txs))) ppid ≡ just q
          × tp-replies q ≡
            reverse (wf-iota-from (ts-npid S) (length txs)) ++ tp-replies ppost
          × SOrd (tp-replies q)
          × uniq (tp-replies q)
          × (∀ {i} → i ∈ wf-iota-from (ts-npid S) (length txs)
               → i ∈ tp-replies q))
wf-reply-growth S sid ppid u dv ppost [] hpid hvalid hpa hstatus hvis hsord hbelow =
  ppost ,
  ( hpa
  , refl
  , hsord
  , wf-sord-uniq hsord
  , λ m∈ → ⊥-elim (wf-∈-[]-⊥ m∈)
  )
wf-reply-growth S sid ppid u dv ppost (txt ∷ txs) hpid hvalid hpa hstatus hvis hsord hbelow
  rewrite wfm-seq-reply-cons S sid txt ppid txs
  rewrite t-publish-reply S sid txt ppid u dv ppost
            hvalid
            (wf-can-read?-everyone-live S u ppid ppost hpa hstatus hvis)
            hpa
  with wf-reply-growth
        (tstore (ts-accs S)
                (tpost (ts-npid S) u txt (t-reply-vis dv (tp-vis ppost))
                       live [] [] (just ppid)
                 ∷ t-update-post (λ pp → record pp { tp-replies = (ts-npid S) ∷ tp-replies pp })
                                 ppid (ts-posts S))
                (ts-sess S) (ts-fols S) ((ts-npid S) ∷ ts-tls S)
                (suc (ts-npid S)) (ts-nsid S))
        sid ppid u dv
        (record ppost { tp-replies = (ts-npid S) ∷ tp-replies ppost })
        txs
        (<-trans hpid (n<1+n (ts-npid S)))
        (trans (wfr-valid-other-fields-inert S
                 (tpost (ts-npid S) u txt (t-reply-vis dv (tp-vis ppost))
                        live [] [] (just ppid)
                  ∷ t-update-post (λ pp → record pp { tp-replies = (ts-npid S) ∷ tp-replies pp })
                                  ppid (ts-posts S))
                 (ts-fols S) ((ts-npid S) ∷ ts-tls S) (suc (ts-npid S))
                 (ts-nsid S) sid)
                hvalid)
        (trans (wf-posts-lookup-skip
                 (tpost (ts-npid S) u txt (t-reply-vis dv (tp-vis ppost))
                        live [] [] (just ppid))
                 (t-update-post (λ pp → record pp { tp-replies = (ts-npid S) ∷ tp-replies pp })
                                ppid (ts-posts S))
                 ppid (wf-<⇒≢ hpid))
               (wf-update-post-lookup-after
                 (λ pp → record pp { tp-replies = (ts-npid S) ∷ tp-replies pp })
                 ppid (ts-posts S) (λ pp → refl) hpa))
         hstatus
         hvis
        (sord-cons {ts-npid S} hbelow hsord)
        (λ m∈ → wf-∈-elim
          (λ p → subst (λ z → z < suc (ts-npid S)) (sym p) (n<1+n (ts-npid S)))
          (λ m → <-trans (hbelow m) (n<1+n (ts-npid S)))
          m∈)
... | (q , eq1 , eq2 , eq3 , eq4 , eq5) =
  q ,
  ( eq1
  , trans eq2
    (trans (sym (++-assoc {xs = reverse (wf-iota-from (suc (ts-npid S)) (length txs))}
                          {ys = (ts-npid S) ∷ []}
                          {zs = tp-replies ppost}))
           (trans (sym (cong (λ l → l ++ tp-replies ppost)
                             (rev-cons (ts-npid S)
                                       (wf-iota-from (suc (ts-npid S)) (length txs)))))
                  refl))
  , eq3
  , eq4
  , λ {i} m∈ → wf-∈-elim
      (λ p → subst (λ l → i ∈ l) (sym eq2)
                   (subst (λ z → z ∈ reverse (wf-iota-from (suc (ts-npid S)) (length txs)) ++ ((ts-npid S) ∷ tp-replies ppost))
                          (sym p)
                          (wf-∈-append-l (reverse (wf-iota-from (suc (ts-npid S)) (length txs)))
                                         (tp-replies ppost))))
      (λ m → eq5 m)
      m∈
  )

-- `delete-post` keeps the reply list: the flipped row is the same row with
-- `deleted` in its status field, so its reply list is the one it was —
-- the `Post.replies post ≡ Post.replies post'` clause of `delete-post`
-- (spec `Twitter.agda:440`), at the row the post-step lookup finds.
wf-delete-replies-kept :
  ∀ S sid pid u vis p (q : tp-author p ≡ u) →
  t-valid? S sid ≡ just (u , vis) →
  t-post-at S pid ≡ just p →
  (tp-author p ≟ₛ u) ≡ yes q →
  ∀ r → t-post-at (proj₁ (t-step S (tc-delete sid pid))) pid ≡ just r →
  tp-replies r ≡ tp-replies p
wf-delete-replies-kept S sid pid u vis p q h hpa hq r hr =
  trans (sym (cong tp-replies
                 (just-injective (trans (sym (wf-delete-status-flip S sid pid u vis p q h hpa hq))
                                        hr))))
        refl

-- `like-post` keeps the reply list: the updated row is the same row with the
-- session's user in its like list, so its reply list is the one it was —
-- the `Post.replies post ≡ Post.replies post'` clause of `like-post`
-- (spec `Twitter.agda:599`).
wf-like-replies-kept :
  ∀ S sid pid u vis p →
  t-valid? S sid ≡ just (u , vis) →
  t-can-read? S u pid ≡ true →
  t-post-at S pid ≡ just p →
  ∀ r → t-post-at (proj₁ (t-step S (tc-like sid pid))) pid ≡ just r →
  tp-replies r ≡ tp-replies p
wf-like-replies-kept S sid pid u vis p h hcr hpa r hr =
  trans (sym (cong tp-replies
                 (just-injective
                   (trans (sym (wf-update-post-lookup-after
                                 (λ pp → record pp { tp-likes = t-add-like u (tp-likes pp) })
                                 pid (ts-posts S) (λ pp → refl) hpa))
                          (trans (sym (cong (λ s → t-post-at (proj₁ s) pid)
                                           (t-like S sid pid u vis h hcr)))
                                 hr)))))
        refl

-- `unlike-post` keeps the reply list, as `like-post` does — the same clause
-- of `unlike-post` (spec `Twitter.agda:633`).
wf-unlike-replies-kept :
  ∀ S sid pid u vis p →
  t-valid? S sid ≡ just (u , vis) →
  t-can-read? S u pid ≡ true →
  t-post-at S pid ≡ just p →
  ∀ r → t-post-at (proj₁ (t-step S (tc-unlike sid pid))) pid ≡ just r →
  tp-replies r ≡ tp-replies p
wf-unlike-replies-kept S sid pid u vis p h hcr hpa r hr =
  trans (sym (cong tp-replies
                 (just-injective
                   (trans (sym (wf-update-post-lookup-after
                                 (λ pp → record pp { tp-likes = t-remove-like u (tp-likes pp) })
                                 pid (ts-posts S) (λ pp → refl) hpa))
                          (trans (sym (cong (λ s → t-post-at (proj₁ s) pid)
                                           (t-unlike S sid pid u vis h hcr)))
                                 hr)))))
        refl