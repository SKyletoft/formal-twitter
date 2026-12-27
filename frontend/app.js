'use strict';

const TOKEN_KEY = 'formal-twitter-token';
const USER_KEY = 'formal-twitter-user';
const TIMELINE_LEN = 20;
// Every spec action (spec/Interface.agda:34-47) is sendable: login,
// signup, post-tweet, get-tweet, timeline, and logout are driven by the
// UI; post-reply, delete-tweet, like, unlike, follow, unfollow, and
// private-timeline are wired at the request layer (the backend has no
// route for them yet, and the basic UI has no control for them). The kinds
// whose action carries a `LoginToken` are sent only with a session; see
// `TOKEN_REQUIRED`.
const ENDPOINTS = ['login', 'signup', 'post-tweet', 'post-reply', 'delete-tweet', 'like', 'unlike', 'follow', 'unfollow', 'get-tweet', 'timeline', 'private-timeline', 'logout'];
// Action kind → endpoint path where the two differ (`to-request`,
// spec/Interface.agda:84-161): like → /api/like-tweet, follow →
// /api/follow-user, timeline → /api/global-timeline. Every other kind
// targets /api/<kind> verbatim.
const PATHS = {
  timeline: 'global-timeline',
  like: 'like-tweet',
  unlike: 'unlike-tweet',
  follow: 'follow-user',
  unfollow: 'unfollow-user',
};
// The kinds whose spec `Action` constructor carries a `LoginToken`
// (`to-request`, spec/Interface.agda:52-200, matches only a `token tk` for
// these: Interface.agda:35-41,44,46). They have no body clause without a
// session, so they are refused locally rather than sent with a placeholder
// token line — no `to-request` clause produces one. `get-tweet` and `timeline`
// take a `Maybe LoginToken` (`:42-43`) and `login`/`signup` take none
// (`:45,47`), so those always have a clause and are not in this set.
const TOKEN_REQUIRED = new Set([
  'post-tweet', 'post-reply', 'delete-tweet', 'like', 'unlike',
  'follow', 'unfollow', 'private-timeline', 'logout',
]);

const el = (id) => document.getElementById(id);

function currentToken() {
  return localStorage.getItem(TOKEN_KEY);
}

function currentUser() {
  return localStorage.getItem(USER_KEY);
}

function setSession(token, user) {
  localStorage.setItem(TOKEN_KEY, token);
  localStorage.setItem(USER_KEY, user);
}

function clearSession() {
  localStorage.removeItem(TOKEN_KEY);
  localStorage.removeItem(USER_KEY);
}

let pending = null;

function showAuth(noticeText) {
  el('auth-panel').hidden = false;
  el('app-panel').hidden = true;
  el('logout-btn').hidden = true;
  el('session-status').textContent = 'Logged out';
  el('auth-notice').textContent = noticeText || '';
  loadPublicTimeline();
}

function showApp() {
  el('auth-panel').hidden = true;
  el('app-panel').hidden = false;
  el('logout-btn').hidden = false;
  el('session-status').textContent =
    'Logged in as ' + currentUser() + ' (token #' + currentToken() + ')';
  hideTweetDetail();
}

function showTweetDetailError(message) {
  el('tweet-detail').hidden = false;
  el('tweet-detail-content').hidden = true;
  el('tweet-detail-error').textContent = message;
}

function tweetRequiredNotice() {
  if (currentToken()) {
    showTweetDetailError('Please log in again to view this.');
  } else {
    showAuth('You need to log in to view this post.');
  }
}

// The backend answers with real JSON (Rocket's `Json`), so parse the raw text
// first. The regex path is the fallback for a body `JSON.parse` rejects; it
// reads the shapes `to-response` renders (spec/Interface.agda:224-309) — quoted
// `tweet_id`/`session_token`/`error`, the `tweet` record, and the `timeline`/
// `replies` lists of bare ids (`show-tweets`, Interface.agda:219-222). It never
// rewrites the text: an earlier `'` → `"` substitution corrupted apostrophes in
// tweet bodies, and no producer emits single-quoted JSON.
function parseResponse(text) {
  const s = String(text == null ? '' : text);
  try {
    return JSON.parse(s);
  } catch (e) {
    return byRegex(s);
  }
}

function byRegex(s) {
  const grab = (re) => {
    const m = s.match(re);
    return m ? m[1] : undefined;
  };
  const idList = (re) => {
    const raw = grab(re);
    if (raw === undefined) return undefined;
    return raw.split(',').map((x) => parseInt(x.trim(), 10)).filter((n) => Number.isInteger(n) && n >= 0);
  };
  const count = (re) => {
    const raw = grab(re);
    if (raw === undefined) return undefined;
    const n = parseInt(raw, 10);
    return Number.isInteger(n) ? n : undefined;
  };
  // Only the fields the body actually carries are assigned, so an empty body
  // (`ok`, Content-Length: 0, Interface.agda:225-230) parses to `{}`.
  const obj = {};
  const assign = (key, value) => {
    if (value !== undefined) obj[key] = value;
  };
  assign('username', grab(/"username"\s*:\s*"([^"]*)"/));
  assign('text', grab(/"text"\s*:\s*"([\s\S]*)"\s*,\s*"likes"/));
  assign('likes', count(/"likes"\s*:\s*(-?\d+)/));
  assign('replies', idList(/"replies"\s*:\s*\[([^\[\]]*)\]/));
  assign('timeline', idList(/"timeline"\s*:\s*\[([^\[\]]*)\]/));
  assign('session_token', grab(/"session_token"\s*:\s*"([^"]*)"/));
  assign('tweet_id', grab(/"tweet_id"\s*:\s*"([^"]*)"/));
  assign('error', grab(/"error"\s*:\s*"([^"]*)"/));
  return obj;
}

// Every action is a POST whose body is the spec's line list framed with
// CRLF terminators (`unlines-crlf`, Interface.agda:52-200): login/signup
// send [username, password]; post-tweet sends [token, text]; post-reply
// sends [token, text, id]; delete-tweet/like/unlike send [token, id];
// follow/unfollow send [token, username]; get-tweet sends [token, id], or
// just [id] when logged out; the timeline targets global-timeline, sending
// [token, len] when logged in and [len] when logged out
// (Interface.agda:143-161); private-timeline sends [token, len]; logout
// sends [token].
//
// Strictly framed, with no coercion: a kind that needs a token is refused
// before the fetch (see `performAction`), so every line here is a real
// `show tk`, payload, or `show twt`/`show len` line.
function frameBody(lines) {
  return lines.map((line) => line + '\r\n').join('');
}

function buildBody(kind, args, token) {
  switch (kind) {
    case 'login':
    case 'signup':
      return [args.username, args.password];
    case 'post-tweet':
      return [token, args.text];
    case 'post-reply':
      return [token, args.text, String(args.id)];
    case 'delete-tweet':
    case 'like':
    case 'unlike':
      return [token, String(args.id)];
    case 'follow':
    case 'unfollow':
      return [token, args.username];
    case 'get-tweet':
      return token ? [token, String(args.id)] : [String(args.id)];
    case 'timeline':
      return token ? [token, String(args.len)] : [String(args.len)];
    case 'private-timeline':
      return [token, String(args.len)];
    case 'logout':
      return [token];
    default:
      return [];
  }
}

async function performAction(kind, args, opts) {
  if (!ENDPOINTS.includes(kind)) {
    return { error: 'network-error', message: 'Unknown action' };
  }
  const authAction = kind === 'login' || kind === 'signup';
  const token = authAction ? null : currentToken();
  // A kind whose `Action` carries a `LoginToken` has no `to-request` clause
  // without a session (`TOKEN_REQUIRED` above), so it is refused here: sending
  // one anyway would put a `null` or empty token line on the wire, a body no
  // clause produces. The 401 flow below is deliberately not reused — it
  // reports an expiry and queues a replay for a request that was never sent.
  if (TOKEN_REQUIRED.has(kind) && (token === null || token === '')) {
    return { error: 'auth-required', message: 'Log in to do that.' };
  }
  // The timeline is the spec's single global-timeline action
  // (Interface.agda:143-161): the body variant (token+len, or just len)
  // carries the session, not the path. `PATHS` maps the kinds whose
  // endpoint name differs from the kind (`to-request`, Interface.agda:84-
  // 123); every other kind targets `/api/<kind>`. Known backend gap:
  // /api/get-tweet and /api/global-timeline have no route yet, so those
  // calls answer 404 until the backend catches up.
  const pathName = PATHS[kind] || kind;
  const url = '/api/' + pathName;
  let response;
  try {
    response = await fetch(url, {
      method: 'POST',
      headers: {
        'Accept': 'application/json',
        'Content-Type': 'text/plain; charset=utf-8'
      },
      body: frameBody(buildBody(kind, args, token))
    });
  } catch (e) {
    return { error: 'network-error', message: 'Could not reach the server' };
  }
  const text = await response.text();
  const data = parseResponse(text);
  if (response.status === 401) {
    if (authAction) {
      return {
        error: 'auth-failed',
        message: kind === 'login' ? 'Wrong username or password' : 'That username is already taken'
      };
    }
    if (opts.replaying) {
      return { error: 'session-expired', message: 'Session expired again — please log in' };
    }
    const expired = token != null && token !== '';
    clearSession();
    pending = { kind: kind, args: args, opts: opts, via: opts.via };
    showAuth(expired
      ? 'Your session has expired — please log in again. You will be returned to where you left off.'
      : 'You need to log in to do that. You will be returned to where you left off.');
    return { error: 'session-expired', handled: true };
  }
  if (response.status !== 200) {
    const name = data && data.error ? data.error : response.statusText;
    return {
      error: 'request-failed',
      status: response.status,
      message: kind === 'get-tweet' && response.status === 403 ? 'Not allowed to view this post' : name
    };
  }
  return { status: response.status, data: data || {} };
}

async function afterAuthVisitor() {
  showApp();
  const p = pending;
  pending = null;
  if (p && typeof p.via === 'function' && !p.replayed) {
    p.replayed = true;
    const result = await performAction(p.kind, p.args, Object.assign({}, p.opts, { replaying: true }));
    p.via(result);
  } else {
    loadTimeline();
  }
}

function timelineVia(listId, errorId) {
  return (result) => {
    if (result.handled) return;
    const listEl = el(listId);
    const errEl = el(errorId);
    if (result.error) {
      listEl.textContent = '';
      errEl.textContent = result.message;
      return;
    }
    errEl.textContent = '';
    renderTweetIdList(listEl, result.data.timeline, (id) => openTweet(id, {}));
  };
}

async function loadTimelineInto(listId, errorId) {
  const via = timelineVia(listId, errorId);
  const result = await performAction('timeline', { len: TIMELINE_LEN }, { via: via });
  return via(result);
}

function loadPublicTimeline() {
  return loadTimelineInto('public-list', 'public-error');
}

function loadTimeline() {
  return loadTimelineInto('timeline-list', 'timeline-error');
}

function renderTweetIdList(listEl, ids, onOpen) {
  listEl.textContent = '';
  const items = Array.isArray(ids) ? ids : [];
  if (!items.length) {
    const empty = document.createElement('li');
    empty.className = 'muted';
    empty.textContent = 'Nothing here yet.';
    listEl.appendChild(empty);
    return;
  }
  for (const id of items) {
    const li = document.createElement('li');
    const button = document.createElement('button');
    button.type = 'button';
    button.textContent = '#' + id;
    button.addEventListener('click', () => onOpen(id));
    li.appendChild(button);
    listEl.appendChild(li);
    hydrateTweetButton(button, id);
  }
}

// The timeline/replies endpoints only return IDs; look each tweet up
// so the list shows author + text. Clicking still opens the detail view.
function hydrateTweetButton(button, id) {
  performAction('get-tweet', { id: id }, {}).then((result) => {
    if (result.handled) return;
    if (result.error || !result.data) {
      button.classList.add('muted');
      button.textContent = '#' + id + (result.message ? ' — ' + result.message : '');
      return;
    }
    const t = result.data;
    const replies = Array.isArray(t.replies) ? t.replies : [];
    const text = String(t.text || ' ').replace(/\s+/g, ' ');
    button.textContent =
      '@' + (t.username || '?') + ': ' + text +
      '  ·  ' + (t.likes || 0) + ' like' + ((t.likes || 0) === 1 ? '' : 's') +
      (replies.length ? '  ·  ' + replies.length + ' repl' + (replies.length === 1 ? 'y' : 'ies') : '');
  });
}

function hideTweetDetail() {
  el('tweet-detail').hidden = true;
  el('tweet-detail-error').textContent = '';
}

function renderTweetDetail(id, data) {
  el('tweet-detail').hidden = false;
  el('tweet-detail-error').textContent = '';
  const box = el('tweet-detail-content');
  box.hidden = false;
  box.textContent = '';
  const body = document.createElement('p');
  body.textContent = data.text || '';
  const meta = document.createElement('p');
  meta.className = 'meta';
  const replies = Array.isArray(data.replies) ? data.replies : [];
  meta.textContent =
    'Post #' + id + ' — by @' + (data.username || '?') +
    ' — ' + (data.likes || 0) + ' likes — ' +
    (replies.length ? 'replies: ' + replies.map((r) => '#' + r).join(', ') : 'no replies');
  box.appendChild(body);
  box.appendChild(meta);
  const replyList = document.createElement('ul');
  replyList.className = 'tweet-list';
  renderTweetIdList(replyList, replies, (replyId) => openTweet(replyId, {}));
  box.appendChild(replyList);
}

async function openTweet(id, opts) {
  const via = (result) => {
    if (result.handled) return;
    if (result.error) {
      if (result.status === 403) {
        if (currentToken()) {
          showTweetDetailError('This post is restricted.');
        } else {
          showAuth('This post is not visible while logged out.');
        }
      } else {
        tweetRequiredNotice();
      }
      return;
    }
    if (currentToken()) {
      renderTweetDetail(id, result.data);
      if (window.scrollTo) window.scrollTo(0, 0);
    } else {
      showAuth('Log in to view the full post.');
    }
  };
  const result = await performAction('get-tweet', { id: id }, Object.assign({ via: via }, opts || {}));
  return via(result);
}

el('login-form').addEventListener('submit', async (ev) => {
  ev.preventDefault();
  const username = el('login-username').value.trim();
  const password = el('login-password').value;
  el('login-error').textContent = '';
  const result = await performAction('login', { username: username, password: password }, {});
  if (result.status === 200 && result.data && result.data.session_token != null) {
    setSession(result.data.session_token, username);
    await afterAuthVisitor();
  } else {
    el('login-error').textContent = result.message || 'Unexpected response';
  }
});

el('signup-form').addEventListener('submit', async (ev) => {
  ev.preventDefault();
  const username = el('signup-username').value.trim();
  const password = el('signup-password').value;
  el('signup-error').textContent = '';
  const result = await performAction('signup', { username: username, password: password }, {});
  if (result.status === 200 && result.data && result.data.session_token != null) {
    setSession(result.data.session_token, username);
    await afterAuthVisitor();
  } else {
    el('signup-error').textContent = result.message || 'Unexpected response';
  }
});

el('compose-text').addEventListener('keydown', (ev) => {
  if (ev.key === 'Enter' && (ev.ctrlKey || ev.metaKey)) {
    ev.preventDefault();
    el('compose-form').requestSubmit();
  }
});

el('compose-form').addEventListener('submit', async (ev) => {
  ev.preventDefault();
  const text = el('compose-text').value;
  el('compose-error').textContent = '';
  el('compose-ok').textContent = '';
  const via = (result) => {
    if (result.handled) return;
    if (result.error) {
      el('compose-error').textContent = result.message;
      return;
    }
    if (result.data && result.data.tweet_id != null) {
      el('compose-ok').textContent = 'Posted as #' + result.data.tweet_id;
      el('compose-text').value = '';
      loadTimeline();
      return;
    }
    el('compose-error').textContent = 'Unexpected response';
  };
  const result = await performAction('post-tweet', { text: text }, { via: via });
  return via(result);
});

el('logout-btn').addEventListener('click', async () => {
  // Spec logout (Interface.agda:172-180): revoke the token server-side,
  // best-effort — awaited so the request carries the current token, then
  // the local session is cleared regardless of the server's answer.
  await performAction('logout', {}, {});
  clearSession();
  pending = null;
  showAuth('');
});

el('back-btn').addEventListener('click', hideTweetDetail);

function start() {
  if (currentToken()) {
    showApp();
    loadTimeline();
  } else {
    clearSession();
    showAuth('');
  }
}

start();
