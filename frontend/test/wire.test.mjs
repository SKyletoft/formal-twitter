// Wire-format conformance of frontend/app.js against spec/Interface.agda's
// `to-request` (lines 52-200): every action is a POST to its `/api/...`
// endpoint with the CRLF-terminated (`unlines-crlf`) body line list, the
// optional-token actions (`get-tweet`, `global-timeline`) in their
// `just`/`nothing` body variants (Interface.agda:124-161).
//
// This harness runs the REAL app.js (document/localStorage/fetch stubbed in
// a vm context) and captures every fetch call. The table below covers all
// 13 spec actions (Interface.agda:34-47), with both token variants of
// `get-tweet` and `global-timeline`: every row passes — app.js sends all
// thirteen actions (`ENDPOINTS`, app.js:11), each as a POST whose body
// matches the `to-request` clause for that action (Interface.agda:52-200),
// with the expected path and CRLF body transcribed clause by clause. Wire
// conformance is pinned by tests, not proved: `to-request` postulates its
// string helpers (Interface.agda:13-20), so no postulate-free Agda theorem
// about the request body is statable.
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

test('post-tweet (logged out) currently sends an empty token line (deviation pin)', async () => {
  // Deviation pin (not a spec conformance): app.js:139 sends `[token || '',
  // args.text]`, so a logged-out post-tweet posts an empty token line — a
  // body with no spec variant (`to-request (post-tweet ...)` always carries
  // a LoginToken, Interface.agda:53-62). The compose UI is only reachable
  // while logged in (app.js:46-62), so the deviation is unreachable in
  // practice; pinned here so future changes keep it visible.
  const { calls } = await drive('post-tweet', { text: 'hi' }, null);
  assert.equal(calls.length, 1);
  assert.equal(calls[0].body, '\r\nhi\r\n');
});