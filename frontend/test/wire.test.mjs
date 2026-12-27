// Wire-format and response-parsing conformance of frontend/app.js against
// spec/Interface.agda: every action is a POST to its `/api/...` endpoint with
// the CRLF-terminated (`unlines-crlf`) body line list, the optional-token
// actions (`get-tweet`, `global-timeline`) in their `just`/`nothing` body
// variants (Interface.agda:124-161), the token-carrying actions refused locally
// when the session has no token (no `to-request` clause matches one without a
// `LoginToken`, Interface.agda:35-41,44,46), and `parseResponse`/`byRegex`
// reading the bodies `to-response` renders (Interface.agda:224-309).
//
// This harness runs the REAL app.js (document/localStorage/fetch stubbed in
// a vm context) and captures every fetch call. The table below covers all
// 13 spec actions (Interface.agda:34-47), with both token variants of
// `get-tweet` and `global-timeline`, each as a POST whose body matches the
// `to-request` clause for that action (Interface.agda:52-200), with the
// expected path and CRLF body transcribed clause by clause.
//
// It pins two things, both needed by the request layer:
//
// - the wire format of every action, including the rule that an action whose
//   `Action` constructor carries a `LoginToken` (Interface.agda:35-41,44,46)
//   has no `to-request` clause without a session token, so it must be refused
//   locally rather than sent with a placeholder token line;
// - response parsing (`parseResponse`/`byRegex`): the fallbacks must read the
//   spec's double-quoted response bodies (Interface.agda:249-309) without
//   corrupting apostrophes in tweet text.
//
// This harness, not Agda, is what pins `app.js`: `to-request` renders every
// body through the postulated `unlines-crlf`, `show` and `octet-strlen`
// (Interface.agda:13-20), which carry no laws, so no postulate-free theorem
// about a rendered body is statable and none is added for it. This harness is
// the falsifiable check on the shipping request layer.
//
// Run in the Nix devShell:  node --test frontend/test/wire.test.mjs

import test from 'node:test';
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import vm from 'node:vm';

const HERE = path.dirname(fileURLToPath(import.meta.url));
const APP_JS = readFileSync(path.join(HERE, '..', 'app.js'), 'utf8');
const TOKEN_KEY = 'formal-twitter-token';

// Load app.js in a vm context with the browser globals stubbed, optionally
// seeded with a session token. Returns the fetch capture list and the
// contextified sandbox (top-level `function` declarations — performAction,
// buildBody, frameBody, currentToken — become sandbox properties).
function loadApp(token) {
  const store = new Map();
  if (token !== null && token !== undefined) store.set(TOKEN_KEY, String(token));
  const elements = new Map();
  const makeElement = () => ({
    hidden: true,
    value: '',
    textContent: '',
    addEventListener() {},
    appendChild() {},
    classList: { add() {}, remove() {} },
  });
  const element = (id) => {
    if (!elements.has(id)) elements.set(id, makeElement());
    return elements.get(id);
  };
  const calls = [];
  const sandbox = {
    document: { getElementById: element, createElement: makeElement },
    localStorage: {
      getItem: (k) => (store.has(k) ? store.get(k) : null),
      setItem: (k, v) => store.set(k, String(v)),
      removeItem: (k) => store.delete(k),
    },
    fetch: async (url, init) => {
      calls.push({ url, ...init });
      return { status: 200, text: async () => '{}' };
    },
    console,
  };
  sandbox.window = sandbox;
  const context = vm.createContext(sandbox);
  vm.runInContext(APP_JS, context);
  return { calls, sandbox };
}

// Drive one performAction call with a seeded token; returns the fetch calls
// it made (the start()-triggered initial load is dropped first).
async function drive(kind, args, token = null) {
  const { calls, sandbox } = loadApp(token);
  calls.length = 0;
  const result = await sandbox.performAction(kind, args, {});
  return { calls, result };
}

// All 13 spec actions (Interface.agda:34-47) and the app.js kind that sends
// them, with the spec's wire format (to-request, Interface.agda:52-200):
// [name, kind, args, token, expected path, expected CRLF body]. All thirteen
// kinds are wired in app.js, so every row passes (performAction rejects
// unknown kinds, app.js:163-164).
const SPEC_ACTIONS = [
  ['post-tweet', 'post-tweet', { text: 'hi' }, '7', '/api/post-tweet', '7\r\nhi\r\n'],
  ['post-reply', 'post-reply', { text: 'hi', id: 5 }, '7', '/api/post-reply', '7\r\nhi\r\n5\r\n'],
  ['delete-tweet', 'delete-tweet', { id: 5 }, '7', '/api/delete-tweet', '7\r\n5\r\n'],
  ['like', 'like', { id: 5 }, '7', '/api/like-tweet', '7\r\n5\r\n'],
  ['unlike', 'unlike', { id: 5 }, '7', '/api/unlike-tweet', '7\r\n5\r\n'],
  ['follow', 'follow', { username: 'bob' }, '7', '/api/follow-user', '7\r\nbob\r\n'],
  ['unfollow', 'unfollow', { username: 'bob' }, '7', '/api/unfollow-user', '7\r\nbob\r\n'],
  ['get-tweet (logged in)', 'get-tweet', { id: 5 }, '7', '/api/get-tweet', '7\r\n5\r\n'],
  ['get-tweet (logged out)', 'get-tweet', { id: 5 }, null, '/api/get-tweet', '5\r\n'],
  ['global-timeline (logged in)', 'timeline', { len: 20 }, '7', '/api/global-timeline', '7\r\n20\r\n'],
  ['global-timeline (logged out)', 'timeline', { len: 20 }, null, '/api/global-timeline', '20\r\n'],
  ['private-timeline', 'private-timeline', { len: 20 }, '7', '/api/private-timeline', '7\r\n20\r\n'],
  ['login', 'login', { username: 'alice', password: 'pw' }, null, '/api/login', 'alice\r\npw\r\n'],
  ['logout', 'logout', {}, '7', '/api/logout', '7\r\n'],
  ['signup', 'signup', { username: 'alice', password: 'pw' }, null, '/api/signup', 'alice\r\npw\r\n'],
];

for (const [name, kind, args, token, pathName, body] of SPEC_ACTIONS) {
  test(`${name}: sent as POST ${pathName} with the spec body variant`, async () => {
    const { calls, result } = await drive(kind, args, token);
    assert.equal(
      calls.length,
      1,
      `frontend/app.js does not send ${name} (kind '${kind}'): performAction answered ${JSON.stringify(result)}`
    );
    const call = calls[0];
    assert.equal(call.method, 'POST');
    assert.equal(call.url, pathName);
    assert.equal(call.body, body);
    // The spec's explicit request headers (every to-request clause).
    assert.equal(call.headers.Accept, 'application/json');
    assert.equal(call.headers['Content-Type'], 'text/plain; charset=utf-8');
  });
}

// The kinds whose `Interface.Action` constructor carries a `LoginToken`
// (Interface.agda:35-41,44,46): `post-tweet`, `post-reply`, `delete-tweet`,
// `like`, `unlike`, `follow`, `unfollow`, `private-timeline` and `logout`.
// Each has no `to-request` clause without a session token (every clause of
// Interface.agda:52-200 for these kinds starts with `show tk`), so app.js must
// refuse them locally instead of sending a body with a placeholder token line.
const TOKEN_REQUIRED = [
  ['post-tweet', { text: 'hi' }],
  ['post-reply', { text: 'hi', id: 5 }],
  ['delete-tweet', { id: 5 }],
  ['like', { id: 5 }],
  ['unlike', { id: 5 }],
  ['follow', { username: 'bob' }],
  ['unfollow', { username: 'bob' }],
  ['private-timeline', { len: 20 }],
  ['logout', {}],
];

for (const [kind, args] of TOKEN_REQUIRED) {
  test(`${kind} (logged out) is refused locally: no to-request clause without a token`, async () => {
    const { calls, result } = await drive(kind, args, null);
    assert.equal(
      calls.length,
      0,
      `app.js sent ${JSON.stringify(calls.map((c) => ({ url: c.url, body: c.body })))} for '${kind}', whose Action carries a LoginToken (Interface.agda:35-41,44,46) — it must be refused before fetch`
    );
    assert.equal(result.error, 'auth-required', "the refusal is reported as 'auth-required'");
    assert.ok(result.message, 'the refusal carries a message');
  });
}

test('post-tweet (logged out) is refused, not sent with an empty token line', async () => {
  // `to-request (post-tweet (token tk) txt)` always carries a token
  // (Interface.agda:53-62), so there is no logged-out body for it: the request
  // layer must not fall back to an empty first line.
  const { calls, result } = await drive('post-tweet', { text: 'hi' }, null);
  assert.equal(calls.length, 0, `app.js sent ${JSON.stringify(calls.map((c) => c.body))}`);
  assert.equal(result.error, 'auth-required');
});

test('an empty session token counts as no token', async () => {
  // The token checks in app.js treat '' as absent (`token ? … : …`), so the
  // refusal must apply to an empty token too — otherwise the body would carry
  // an empty first line, which no to-request clause produces.
  for (const [kind, args] of TOKEN_REQUIRED) {
    const { calls } = await drive(kind, args, '');
    assert.equal(
      calls.length,
      0,
      `'${kind}' with an empty token sent ${JSON.stringify(calls.map((c) => c.body))}`
    );
  }
});

test('get-tweet and timeline are not refused while logged out', async () => {
  // The guard must not be over-broad: these two take a `Maybe LoginToken`
  // (Interface.agda:42-43) and have a token-less clause (Interface.agda:134-142,
  // :153-161), so the logged-out public timeline still loads.
  const tweet = await drive('get-tweet', { id: 5 }, null);
  assert.equal(tweet.calls.length, 1);
  assert.equal(tweet.calls[0].body, '5\r\n');
  const timeline = await drive('timeline', { len: 20 }, null);
  assert.equal(timeline.calls.length, 1);
  assert.equal(timeline.calls[0].body, '20\r\n');
});

test('no logged-out request body carries a placeholder token line', async () => {
  // The wire invariant behind the guard: while logged out, no body may carry a
  // `null` line (a stringified missing token) or an empty first line.
  const kinds = [
    ...SPEC_ACTIONS.map(([name, kind, args]) => [name, kind, args]),
    ...TOKEN_REQUIRED,
  ];
  for (const [name, kind, args] of kinds) {
    const { calls } = await drive(kind, args, null);
    for (const call of calls) {
      const lines = String(call.body).split('\r\n');
      if (lines[lines.length - 1] === '') lines.pop();
      assert.ok(
        !lines.includes('null'),
        `'${name}' sent a 'null' token line: ${JSON.stringify(call.body)}`
      );
      assert.ok(
        lines[0] !== '',
        `'${name}' sent an empty first line: ${JSON.stringify(call.body)}`
      );
    }
  }
});

// -- response parsing -------------------------------------------------------
//
// The spec's response bodies are double-quoted JSON (Interface.agda:249-309),
// with bare, ", "-separated ids in `timeline`/`replies` (`show-tweets`,
// Interface.agda:219-222). `parseResponse` parses them directly; `byRegex` is
// the fallback for a body that is not valid JSON, and must read the same
// shapes without corrupting apostrophes in tweet text.

function parseWith(fn, text) {
  const { sandbox } = loadApp(null);
  // The result is built inside the vm context, whose Object/Array prototypes
  // differ from this realm's, so `deepStrictEqual` needs a plain clone.
  return JSON.parse(JSON.stringify(sandbox[fn](text)));
}

const PARSE_CASES = [
  ['tweet-id', '{"tweet_id": "42"}', { tweet_id: '42' }],
  ['session-token', '{"session_token": "7"}', { session_token: '7' }],
  ['session-expired', '{"error": "session_expired"}', { error: 'session_expired' }],
  ['timeline', '{"timeline": [3, 1]}', { timeline: [3, 1] }],
  ['empty-timeline', '{"timeline": []}', { timeline: [] }],
  [
    'tweet',
    '{"username": "ana", "text": "it\'s fine", "likes": 2, "replies": [4, 7]}',
    { username: 'ana', text: "it's fine", likes: 2, replies: [4, 7] },
  ],
  ['empty-body', '', {}],
];

for (const [name, text, expected] of PARSE_CASES) {
  test(`parseResponse reads the spec's ${name} response`, () => {
    assert.deepEqual(parseWith('parseResponse', text), expected);
  });
  test(`byRegex fallback reads the spec's ${name} response`, () => {
    // The fallback only runs on a body JSON.parse rejects, but it must read the
    // same double-quoted shapes — the single-quote patterns it grew from match
    // nothing the backend or the spec ever emits.
    assert.deepEqual(parseWith('byRegex', text), expected);
  });
}

test('parseResponse keeps apostrophes in tweet text', () => {
  // A text with an apostrophe must survive both the direct parse and the
  // fallback: rewriting every `'` to `"` corrupts it.
  const text = '{"username": "ana", "text": "it\'s fine", "likes": 0, "replies": []}';
  assert.equal(parseWith('parseResponse', text).text, "it's fine");
  assert.equal(parseWith('byRegex', text).text, "it's fine");
});
