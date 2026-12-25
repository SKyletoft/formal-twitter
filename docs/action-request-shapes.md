# Valid `Action` request shapes and fields, grouped by endpoint

This document enumerates every valid `Action` request shape derived from
`spec/Interface.agda` and `spec/Twitter.agda`. It is limited to the spec: no
implementation-only validation rules are treated as spec validity conditions.

## Layers of validity

The enumeration separates three distinct layers:

1. **Typed shape** — every `Action` constructor and its field types and order
   (`spec/Interface.agda:23-47`). `LoginToken` wraps a `Nat` (`Interface.agda:23-26`)
   and `TweetId` wraps a `Nat` (`Interface.agda:28-31`). `Maybe LoginToken` is
   used only by `get-tweet` and `global-timeline`.
2. **Wire shape** — the method, path, headers, blank line, and ordered body
   lines produced by `to-request` (`spec/Interface.agda:52-200`), plus the
   `Command` produced by `from-input` (`spec/Interface.agda:340-355`).
3. **Model preconditions and outcomes** — the conditions and results of the
   applicable `Command` and `Step` clauses in `spec/Twitter.agda:109-139`,
   `145-185`, `191-205`, and `383-700`.

`Action` is explicitly *"entirely unvalidated on purpose"*
(`spec/Interface.agda:33`). Every well-typed `Action` is therefore a valid
request shape. Semantic failures such as `expired`, `denied`, `login-failed`,
and `signup-failed` are outcomes for otherwise well-shaped requests, not shape
errors.

## Shared wire envelope

Every endpoint uses HTTP method `POST` and an exact path taken from
`to-request` (`spec/Interface.agda:53-200`). Each `to-request` clause emits:

1. The request line `POST <path> HTTP/1.1`.
2. `Host: <host>`.
3. `Accept: application/json`.
4. `Content-Type: text/plain; charset=utf-8`.
5. `Content-Length: <show of the octet length of the CRLF-encoded body>`,
   written in the spec as
   `"Content-Length: " ++ (show ∘ octet-strlen ∘ unlines-crlf $ <body lines>)`.
6. A blank line (`""`).
7. The endpoint's body lines, in the exact order listed below.

Lines are joined with `unlines-crlf` (`spec/Interface.agda:13-21`). Numeric
fields are rendered with the postulated `show` (`spec/Interface.agda:15`).
Free-text `String` fields occupy one body line in a well-framed request; an
embedded line terminator would change the framing and is noted below as a
wire-shape caveat. No headers beyond those emitted by `to-request` are required
by the spec.

## Authentication summary

Authentication is determined by `extract-sid` (`spec/Twitter.agda:191-205`):

- **Required**: the request carries a token and `extract-sid` returns `just sid`
  (`ValidSession`, `Twitter.agda:145-154`, is needed for the success
  transition).
- **Optional**: the endpoint has both an authenticated variant and an anonymous
  variant; `extract-sid` returns the supplied `Maybe SessionId`.
- **None**: no token field and no incoming-session authentication requirement.
  `extract-sid` returns `nothing`. (`login` still has a state precondition on
  the session it issues, and `signup` has an account-absence precondition; those
  are model preconditions, not incoming-session authentication.)

## Summary table

There are 13 `Action` constructors, grouped into 13 endpoints and 15 distinct
wire variants. `get-tweet` and `global-timeline` each have an authenticated
(two-line) variant and an anonymous (one-line) variant.

| # | Method and path | `Action` constructor and fields | Body lines | Auth | `Command` (`from-input`) | Spec references |
|---|---|---|---|---|---|---|
| 1 | `POST /api/post-tweet` | `post-tweet (LoginToken) (String)` | `show tk`, `txt` | Required | `publish tk txt nothing` (`Interface.agda:341`) | `Interface.agda:35,53-62,341`; `Twitter.agda:385-397,462-466` |
| 2 | `POST /api/post-reply` | `post-reply (LoginToken) (String) (TweetId)` | `show tk`, `txt`, `show twt` | Required | `publish tk txt (just twt)` (`Interface.agda:342`) | `Interface.agda:36,63-73,342`; `Twitter.agda:399-426,462-466` |
| 3 | `POST /api/delete-tweet` | `delete-tweet (LoginToken) (TweetId)` | `show tk`, `show twt` | Required | `delete tk twt` (`Interface.agda:350`) | `Interface.agda:37,74-83,350`; `Twitter.agda:428-460,462-466` |
| 4 | `POST /api/like-tweet` | `like (LoginToken) (TweetId)` | `show tk`, `show twt` | Required | `like tk twt` (`Interface.agda:351`) | `Interface.agda:38,84-93,351`; `Twitter.agda:585-617,462-466` |
| 5 | `POST /api/unlike-tweet` | `unlike (LoginToken) (TweetId)` | `show tk`, `show twt` | Required | `unlike tk twt` (`Interface.agda:352`) | `Interface.agda:39,94-103,352`; `Twitter.agda:619-651,462-466` |
| 6 | `POST /api/follow-user` | `follow (LoginToken) (String)` | `show tk`, `username` | Required | `follow tk username` (`Interface.agda:353`) | `Interface.agda:40,104-113,353`; `Twitter.agda:653-662,462-466` |
| 7 | `POST /api/unfollow-user` | `unfollow (LoginToken) (String)` | `show tk`, `username` | Required | `unfollow tk username` (`Interface.agda:354`) | `Interface.agda:41,114-123,354`; `Twitter.agda:664-673,462-466` |
| 8 | `POST /api/get-tweet` | `get-tweet (Maybe LoginToken) (TweetId)` | `show tk`, `show twt` **or** `show twt` | Optional | `read-post (just tk) twt` (`Interface.agda:343`) or `read-post nothing twt` (`Interface.agda:344`) | `Interface.agda:42,124-142,343-344`; `Twitter.agda:516-553,462-466` |
| 9 | `POST /api/global-timeline` | `global-timeline (Maybe LoginToken) (Nat)` | `show tk`, `show len` **or** `show len` | Optional | `read-global-timeline (just tk) len` (`Interface.agda:345`) or `read-global-timeline nothing len` (`Interface.agda:346`) | `Interface.agda:43,143-161,345-346`; `Twitter.agda:566-583,462-466` |
| 10 | `POST /api/private-timeline` | `private-timeline (LoginToken) (Nat)` | `show tk`, `show len` | Required | `read-personal-timeline tk len` (`Interface.agda:347`) | `Interface.agda:44,162-171,347`; `Twitter.agda:555-564,462-466` |
| 11 | `POST /api/login` | `login (String) (String)` | `username`, `passwd` | None | `authenticate username passwd` (`Interface.agda:348`) | `Interface.agda:45,181-190,348`; `Twitter.agda:462-466,488-514` |
| 12 | `POST /api/signup` | `signup (String) (String)` | `username`, `passwd` | None | `register username passwd` (`Interface.agda:349`) | `Interface.agda:47,191-200,349`; `Twitter.agda:462-466,468-486` |
| 13 | `POST /api/logout` | `logout (LoginToken)` | `show tk` | Required | `revoke-token tk` (`Interface.agda:355`) | `Interface.agda:46,172-180,355`; `Twitter.agda:675-687,462-466` |

## Endpoint details

### 1. `POST /api/post-tweet`

- **Action constructor and fields:** `post-tweet (LoginToken) (String)`
  (`Interface.agda:35`); fields in order are `tk : LoginToken`,
  `txt : String`.
- **Method and path:** `POST /api/post-tweet` (`Interface.agda:54`).
- **Body shape (2 lines, in order):** `show tk`, then `txt`.
- **Content-Length body expression:**
  `(show ∘ octet-strlen ∘ unlines-crlf $ show tk ∷ txt ∷ [])`
  (`Interface.agda:58`).
- **Authentication:** required;
  `extract-sid (publish sid _ _) = just sid` (`Twitter.agda:192`).
- **Model command:** `publish tk txt nothing` (`Interface.agda:341`).
- **Successful transition:** `successful-post` (`Twitter.agda:385-397`)
  requires `ValidSession before sid acc username` (`Twitter.agda:145-154`),
  `PostIsNew before after pid (new-post username txt user)`
  (`Twitter.agda:156-164`, `207-209`), prepends `pid` to `newest-first`, leaves
  all other state unchanged, and returns `created-post pid`.
- **Possible rejections/outcomes:** `expired` via `failed-access`
  (`Twitter.agda:462-466`) when the session is not valid. There is no `denied`
  transition for `publish ... nothing`.
- **Spec references:** `Interface.agda:35,53-62,341`;
  `Twitter.agda:145-154,192,385-397,462-466`.

### 2. `POST /api/post-reply`

- **Action constructor and fields:** `post-reply (LoginToken) (String) (TweetId)`
  (`Interface.agda:36`); fields in order are `tk : LoginToken`,
  `txt : String`, `twt : TweetId`.
- **Method and path:** `POST /api/post-reply` (`Interface.agda:64`).
- **Body shape (3 lines, in order):** `show tk`, then `txt`, then `show twt`.
- **Content-Length body expression:**
  `(show ∘ octet-strlen ∘ unlines-crlf $ show tk ∷ txt ∷ show twt ∷ [])`
  (`Interface.agda:68`).
- **Authentication:** required;
  `extract-sid (publish sid _ _) = just sid` (`Twitter.agda:192`).
- **Model command:** `publish tk txt (just twt)` (`Interface.agda:342`).
- **Successful transition:** `successful-reply` (`Twitter.agda:399-420`)
  requires `ValidSession before sid acc username`, creates the reply via
  `PostIsNew ... (new-reply username txt user ppid ppost)`
  (`Twitter.agda:156-164`, `211-215`), requires
  `CanReadPost before sid ppid` (`Twitter.agda:166-185`) and a live parent
  post, prepends `pid` to `newest-first`, adds `pid` to the parent's `replies`,
  leaves all other state unchanged, and returns `created-post pid`.
- **Possible rejections/outcomes:** `expired` via `failed-access`
  (`Twitter.agda:462-466`); `denied` via `failed-reply` when
  `¬ CanReadPost before sid ppid` (`Twitter.agda:422-426`).
- **Spec references:** `Interface.agda:36,63-73,342`;
  `Twitter.agda:145-154,166-185,192,211-215,399-426,462-466`.

### 3. `POST /api/delete-tweet`

- **Action constructor and fields:** `delete-tweet (LoginToken) (TweetId)`
  (`Interface.agda:37`); fields in order are `tk : LoginToken`,
  `twt : TweetId`.
- **Method and path:** `POST /api/delete-tweet` (`Interface.agda:75`).
- **Body shape (2 lines, in order):** `show tk`, then `show twt`.
- **Content-Length body expression:**
  `(show ∘ octet-strlen ∘ unlines-crlf $ show tk ∷ show twt ∷ [])`
  (`Interface.agda:79`).
- **Authentication:** required;
  `extract-sid (delete sid _) = just sid` (`Twitter.agda:193`).
- **Model command:** `delete tk twt` (`Interface.agda:350`).
- **Successful transition:** `delete-post` (`Twitter.agda:428-447`) requires
  `ValidSession before sid acc user`, an existing post at `pid`, matching
  `Post.author post ≡ user`, and produces `post'` at `pid` with
  `Post.status post' ≡ deleted` while keeping `author`, `text`, `likes`, and
  `replies` unchanged; all other state is unchanged. It returns `success`.
  `visibility` and `parent` are not constrained by this clause.
- **Possible rejections/outcomes:** `expired` via `failed-access`
  (`Twitter.agda:462-466`); `denied` via `failed-delete-non-existant-post`
  when `post-at before pid ≡ nothing` (`Twitter.agda:449-453`); `denied` via
  `failed-delete-not-author` when the post exists and its author is not the
  session user (`Twitter.agda:455-460`).
- **Spec references:** `Interface.agda:37,74-83,350`;
  `Twitter.agda:145-154,193,428-460,462-466`.

### 4. `POST /api/like-tweet`

- **Action constructor and fields:** `like (LoginToken) (TweetId)`
  (`Interface.agda:38`); fields in order are `tk : LoginToken`,
  `twt : TweetId`.
- **Method and path:** `POST /api/like-tweet` (`Interface.agda:85`).
- **Body shape (2 lines, in order):** `show tk`, then `show twt`.
- **Content-Length body expression:**
  `(show ∘ octet-strlen ∘ unlines-crlf $ show tk ∷ show twt ∷ [])`
  (`Interface.agda:89`).
- **Authentication:** required;
  `extract-sid (like sid _) = just sid` (`Twitter.agda:202`).
- **Model command:** `like tk twt` (`Interface.agda:351`).
- **Successful transition:** `like-post` (`Twitter.agda:585-611`) requires
  `ValidSession before sid acc user` and `CanReadPost before sid pid`
  (`Twitter.agda:166-185`), adds `user` to `Post.likes post'`, leaves the rest
  of the post and all other state unchanged, and returns `success`.
- **Possible rejections/outcomes:** `expired` via `failed-access`
  (`Twitter.agda:462-466`); `denied` via `failed-like-post` when
  `¬ CanReadPost before sid pid` (`Twitter.agda:613-617`).
- **Spec references:** `Interface.agda:38,84-93,351`;
  `Twitter.agda:145-154,166-185,202,585-617,462-466`.

### 5. `POST /api/unlike-tweet`

- **Action constructor and fields:** `unlike (LoginToken) (TweetId)`
  (`Interface.agda:39`); fields in order are `tk : LoginToken`,
  `twt : TweetId`.
- **Method and path:** `POST /api/unlike-tweet` (`Interface.agda:95`).
- **Body shape (2 lines, in order):** `show tk`, then `show twt`.
- **Content-Length body expression:**
  `(show ∘ octet-strlen ∘ unlines-crlf $ show tk ∷ show twt ∷ [])`
  (`Interface.agda:99`).
- **Authentication:** required;
  `extract-sid (unlike sid _) = just sid` (`Twitter.agda:203`).
- **Model command:** `unlike tk twt` (`Interface.agda:352`).
- **Successful transition:** `unlike-post` (`Twitter.agda:619-645`) requires
  `ValidSession before sid acc user` and `CanReadPost before sid pid`
  (`Twitter.agda:166-185`), removes `user` from `Post.likes post`, leaves the
  rest of the post and all other state unchanged, and returns `success`.
- **Possible rejections/outcomes:** `expired` via `failed-access`
  (`Twitter.agda:462-466`); `denied` via `failed-unlike-post` when
  `¬ CanReadPost before sid pid` (`Twitter.agda:647-651`).
- **Spec references:** `Interface.agda:39,94-103,352`;
  `Twitter.agda:145-154,166-185,203,619-651,462-466`.

### 6. `POST /api/follow-user`

- **Action constructor and fields:** `follow (LoginToken) (String)`
  (`Interface.agda:40`); fields in order are `tk : LoginToken`,
  `username : String`.
- **Method and path:** `POST /api/follow-user` (`Interface.agda:105`).
- **Body shape (2 lines, in order):** `show tk`, then `username`.
- **Content-Length body expression:**
  `(show ∘ octet-strlen ∘ unlines-crlf $ show tk ∷ username ∷ [])`
  (`Interface.agda:109`).
- **Authentication:** required;
  `extract-sid (follow sid _) = just sid` (`Twitter.agda:200`).
- **Model command:** `follow tk username` (`Interface.agda:353`).
- **Successful transition:** `follow-user` (`Twitter.agda:653-662`) requires
  `ValidSession before sid acc follower`, sets
  `World.follows after ≡ add-follower (World.follows before) follower followee`,
  leaves accounts, sessions, posts, and `newest-first` unchanged, and returns
  `success`.
- **Possible rejections/outcomes:** `expired` via `failed-access`
  (`Twitter.agda:462-466`). The spec has no `denied` transition for `follow`.
- **Spec references:** `Interface.agda:40,104-113,353`;
  `Twitter.agda:145-154,200,462-466,653-662`.

### 7. `POST /api/unfollow-user`

- **Action constructor and fields:** `unfollow (LoginToken) (String)`
  (`Interface.agda:41`); fields in order are `tk : LoginToken`,
  `username : String`.
- **Method and path:** `POST /api/unfollow-user` (`Interface.agda:115`).
- **Body shape (2 lines, in order):** `show tk`, then `username`.
- **Content-Length body expression:**
  `(show ∘ octet-strlen ∘ unlines-crlf $ show tk ∷ username ∷ [])`
  (`Interface.agda:119`).
- **Authentication:** required;
  `extract-sid (unfollow sid _) = just sid` (`Twitter.agda:201`).
- **Model command:** `unfollow tk username` (`Interface.agda:354`).
- **Successful transition:** `unfollow-user` (`Twitter.agda:664-673`) requires
  `ValidSession before sid acc follower`, sets
  `World.follows after ≡ remove-follower (World.follows before) follower followee`,
  leaves accounts, sessions, posts, and `newest-first` unchanged, and returns
  `success`.
- **Possible rejections/outcomes:** `expired` via `failed-access`
  (`Twitter.agda:462-466`). The spec has no `denied` transition for `unfollow`.
- **Spec references:** `Interface.agda:41,114-123,354`;
  `Twitter.agda:145-154,201,462-466,664-673`.

### 8. `POST /api/get-tweet`

- **Action constructor and fields:** `get-tweet (Maybe LoginToken) (TweetId)`
  (`Interface.agda:42`); fields in order are `msid : Maybe LoginToken`,
  `twt : TweetId`.
- **Method and path:** `POST /api/get-tweet` (`Interface.agda:125,135`).
- **Authentication:** optional at the endpoint level;
  `extract-sid (read-post msid _) = msid` (`Twitter.agda:194`).
- **Spec references:** `Interface.agda:42,124-142,343-344`;
  `Twitter.agda:194,516-553,462-466`.

#### 8a. Authenticated variant (`just (token tk)`)

- **Body shape (2 lines, in order):** `show tk`, then `show twt`
  (`Interface.agda:131-132`).
- **Content-Length body expression:**
  `(show ∘ octet-strlen ∘ unlines-crlf $ show tk ∷ show twt ∷ [])`
  (`Interface.agda:129`).
- **Authentication:** token supplied; `extract-sid` returns `just sid`.
- **Model command:** `read-post (just tk) twt` (`Interface.agda:343`).
- **Successful transition:** `read-post-logged-in` (`Twitter.agda:538-546`)
  requires `CanReadPost before sid pid` (`Twitter.agda:166-185`), the post
  exists, and returns `returned-post author txt likes replies` where
  `likes = length (Post.likes post)`.
- **Possible rejections/outcomes:** `expired` via `failed-access`
  (`Twitter.agda:462-466`); `denied` via `cant-read-post-public` for a missing
  post (`Twitter.agda:516-520`), `cant-read-post-private` for an unreadable
  followers-only post (`Twitter.agda:522-529`), or
  `cant-read-post-private-deleted` for a deleted post (`Twitter.agda:531-536`).

#### 8b. Anonymous variant (`nothing`)

- **Body shape (1 line):** `show twt` (`Interface.agda:141`).
- **Content-Length body expression:**
  `(show ∘ octet-strlen ∘ unlines-crlf $ show twt ∷ [])`
  (`Interface.agda:139`).
- **Authentication:** no token field; `extract-sid` returns `nothing`.
- **Model command:** `read-post nothing twt` (`Interface.agda:344`).
- **Successful transition:** `read-post-anonymously` (`Twitter.agda:548-553`)
  requires `World.post-at before pid ≡ just p`, `Post.visibility p ≡ everyone`,
  and `Post.status p ≡ live`; its conclusion is written as `return-post p`
  (`Twitter.agda:553`).
- **Possible rejections/outcomes:** there is no explicit anonymous `denied`
  clause. `failed-access` (`Twitter.agda:462-466`) is syntactically applicable
  because `extract-sid (read-post nothing _) = nothing` makes its premise
  vacuous.

### 9. `POST /api/global-timeline`

- **Action constructor and fields:** `global-timeline (Maybe LoginToken) (Nat)`
  (`Interface.agda:43`); fields in order are `msid : Maybe LoginToken`,
  `len : Nat`.
- **Method and path:** `POST /api/global-timeline`
  (`Interface.agda:144,154`).
- **Authentication:** optional at the endpoint level;
  `extract-sid (read-global-timeline msid _) = msid` (`Twitter.agda:196`).
- **Spec references:** `Interface.agda:43,143-161,345-346`;
  `Twitter.agda:196,462-466,566-583`.

#### 9a. Authenticated variant (`just (token tk)`)

- **Body shape (2 lines, in order):** `show tk`, then `show len`
  (`Interface.agda:150-151`).
- **Content-Length body expression:**
  `(show ∘ octet-strlen ∘ unlines-crlf $ show tk ∷ show len ∷ [])`
  (`Interface.agda:148`).
- **Authentication:** token supplied; `extract-sid` returns `just sid`.
- **Model command:** `read-global-timeline (just tk) len`
  (`Interface.agda:345`).
- **Successful transition:** `get-private-global-timeline`
  (`Twitter.agda:566-574`) requires `ValidSession before sid acc user`, filters
  `newest-first` by `can-read-post before sid`, takes the first `len`, and
  returns `returned-timeline`.
- **Possible rejections/outcomes:** `expired` via `failed-access`
  (`Twitter.agda:462-466`). There is no `denied` path; unreadable posts are
  filtered rather than denied.

#### 9b. Anonymous variant (`nothing`)

- **Body shape (1 line):** `show len` (`Interface.agda:160`).
- **Content-Length body expression:**
  `(show ∘ octet-strlen ∘ unlines-crlf $ show len ∷ [])`
  (`Interface.agda:158`).
- **Authentication:** no token field; `extract-sid` returns `nothing`.
- **Model command:** `read-global-timeline nothing len`
  (`Interface.agda:346`).
- **Successful transition:** `get-public-global-timeline`
  (`Twitter.agda:576-583`) has no session precondition, filters `newest-first`
  by `is-post-public before`, takes the first `len`, and returns
  `returned-timeline`.
- **Possible rejections/outcomes:** no explicit failure clause. As with the
  anonymous `get-tweet` variant, `failed-access` (`Twitter.agda:462-466`) is
  syntactically applicable because its premise is vacuous when
  `extract-sid` is `nothing`.

### 10. `POST /api/private-timeline`

- **Action constructor and fields:** `private-timeline (LoginToken) (Nat)`
  (`Interface.agda:44`); fields in order are `tk : LoginToken`, `len : Nat`.
- **Method and path:** `POST /api/private-timeline` (`Interface.agda:163`).
- **Body shape (2 lines, in order):** `show tk`, then `show len`
  (`Interface.agda:169-170`).
- **Content-Length body expression:**
  `(show ∘ octet-strlen ∘ unlines-crlf $ show tk ∷ show len ∷ [])`
  (`Interface.agda:167`).
- **Authentication:** required;
  `extract-sid (read-personal-timeline sid _) = just sid`
  (`Twitter.agda:195`).
- **Model command:** `read-personal-timeline tk len` (`Interface.agda:347`).
- **Successful transition:** `get-personal-timeline` (`Twitter.agda:555-564`)
  requires `ValidSession before sid acc user`, filters `newest-first` by
  `can-read-post before sid` and `follows-post-author before user`, takes the
  first `len`, and returns `returned-timeline`.
- **Possible rejections/outcomes:** `expired` via `failed-access`
  (`Twitter.agda:462-466`). There is no `denied` path; unreadable or unfollowed
  posts are filtered.
- **Spec references:** `Interface.agda:44,162-171,347`;
  `Twitter.agda:145-154,195,462-466,555-564`.

### 11. `POST /api/login`

- **Action constructor and fields:** `login (String) (String)`
  (`Interface.agda:45`); fields in order are `username : String`,
  `passwd : String`.
- **Method and path:** `POST /api/login` (`Interface.agda:182`).
- **Body shape (2 lines, in order):** `username`, then `passwd`.
- **Content-Length body expression:**
  `(show ∘ octet-strlen ∘ unlines-crlf $ username ∷ passwd ∷ [])`
  (`Interface.agda:186`).
- **Authentication:** none; `extract-sid (authenticate _ _) = nothing`
  (`Twitter.agda:197`). No token field is supplied.
- **Model command:** `authenticate username passwd` (`Interface.agda:348`).
- **Successful transition:** `login` (`Twitter.agda:488-503`) requires
  `World.session-at before sid ≡ unused`, an existing account at `username`,
  `Account.password user ≡ passwd`, sets `session-at after sid ≡ active username`,
  leaves all other state unchanged, establishes `ValidSession after sid user username`,
  and returns `issued-session sid`.
- **Possible rejections/outcomes:** `login-failed` via `failed-login-1` when
  the account does not exist (`Twitter.agda:505-508`) or via `failed-login-2`
  when the password does not match (`Twitter.agda:510-514`). As with every
  tokenless endpoint, `failed-access` (`Twitter.agda:462-466`) is syntactically
  applicable because `extract-sid (authenticate _ _) = nothing` makes its
  premise vacuous.
- **Spec references:** `Interface.agda:45,181-190,348`;
  `Twitter.agda:145-154,197,462-466,488-514`.

### 12. `POST /api/signup`

- **Action constructor and fields:** `signup (String) (String)`
  (`Interface.agda:47`); fields in order are `username : String`,
  `passwd : String`.
- **Method and path:** `POST /api/signup` (`Interface.agda:192`).
- **Body shape (2 lines, in order):** `username`, then `passwd`.
- **Content-Length body expression:**
  `(show ∘ octet-strlen ∘ unlines-crlf $ username ∷ passwd ∷ [])`
  (`Interface.agda:196`).
- **Authentication:** none; `extract-sid (register _ _) = nothing`
  (`Twitter.agda:199`). No token field is supplied.
- **Model command:** `register username passwd` (`Interface.agda:349`).
- **Successful transition:** `create-account` (`Twitter.agda:468-481`) requires
  `World.account-at before username ≡ nothing`, sets
  `World.account-at after username ≡ just (account passwd everyone)`, leaves
  all other state unchanged, and returns `success`.
- **Possible rejections/outcomes:** `signup-failed` via
  `failed-create-account` when an account already exists at `username`
  (`Twitter.agda:483-486`). As with every tokenless endpoint, `failed-access`
  (`Twitter.agda:462-466`) is syntactically applicable because
  `extract-sid (register _ _) = nothing` makes its premise vacuous.
- **Spec references:** `Interface.agda:47,191-200,349`;
  `Twitter.agda:199,462-466,468-486`.

### 13. `POST /api/logout`

- **Action constructor and fields:** `logout (LoginToken)`
  (`Interface.agda:46`); single field `tk : LoginToken`.
- **Method and path:** `POST /api/logout` (`Interface.agda:173`).
- **Body shape (1 line):** `show tk` (`Interface.agda:179`).
- **Content-Length body expression:**
  `(show ∘ octet-strlen ∘ unlines-crlf $ show tk ∷ [])`
  (`Interface.agda:177`).
- **Authentication:** required; `extract-sid (revoke-token sid) = just sid`
  (`Twitter.agda:198`).
- **Model command:** `revoke-token tk` (`Interface.agda:355`).
- **Successful transition:** `logout` (`Twitter.agda:675-687`) requires
  `World.session-at before sid ≡ active user`, sets
  `World.session-at after sid ≡ revoked`, leaves all other state unchanged,
  and returns `success`.
- **Possible rejections/outcomes:** `expired` via `failed-access`
  (`Twitter.agda:462-466`) when the session is not valid/active.
- **Spec references:** `Interface.agda:46,172-180,355`;
  `Twitter.agda:198,462-466,675-687`.

## Edge-case and discrepancy notes

- **Numeric domains.** Numeric fields are spec-level `Nat` values (`LoginToken`
  and `TweetId` wrap `Nat`; timeline limits are `Nat`). Backend representations
  such as `u64`/`usize` and implementation bounds such as
  `MAX_TIMELINE_LIMIT = 1000` are implementation constraints, not spec
  validity bounds.
- **`show` is postulated.** `show` is postulated at
  `spec/Interface.agda:15`, so this document describes the `show`-based wire
  representation and the `show`-based `Content-Length` computation without
  asserting an unproven canonical decimal-formatting theorem.
- **Free-text fields.** `String` fields are type-valid for every spec `String`
  value. A single well-framed HTTP request requires one body line per field; an
  embedded line terminator in a free-text field would change the request
  framing. This is a wire-framing caveat, not an additional spec precondition.
- **Empty and zero values.** Empty strings and zero `Nat` values are type-valid;
  no `Action` constructor or `Step` success clause excludes them on shape
  grounds.
- **Headers.** Header names/values and `Content-Length` derive solely from
  `to-request` and `unlines-crlf`; no extra required headers are invented here.
- **`failed-access` vacuity.** `failed-access` (`Twitter.agda:462-466`) has the
  premise `∀ {sid} → extract-sid cmd ≡ just sid → ...`. For commands whose
  `extract-sid` is `nothing` (`login`, `signup`, and anonymous `get-tweet` /
  `global-timeline`), that premise is vacuously true, so an `expired` outcome is
  derivable. This vacuous `expired` outcome is listed consistently in every
  tokenless endpoint section above (login, signup, and both anonymous timeline/
  post variants in addition to their endpoint-specific outcomes); it is not an
  additional shape or endpoint requirement.
- **Excluded commented-out items.** The commented-out `delete-account`
  (`spec/Interface.agda:49-50`) and `collect-dead-posts`
  (`spec/Twitter.agda:123`, with commented transition at
  `spec/Twitter.agda:702-718`) are not endpoints and are excluded.
- **Backend implementation constraint in this repository.** The backend's
  request validation and current route definitions are outside this
  spec-derived catalog and are not used as validity rules here.
