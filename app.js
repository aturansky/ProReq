{
'use strict';

/* ---------- Model ----------
 * One shared set, stored as two collections:
 *   reqs/<id>  {key,title,text,type,status,priority,verification,parent,order,x,y,updated}
 *   links/<id> {from,to,kind,updated}   "from <kind> to", e.g. TC-001 verifies FRS-002
 * parent/order give the outline (document numbering, table order, diagram tree).
 * x/y are diagram positions (missing = auto layout).
 * Every view reads and writes the same in-memory store S; the store persists to db (or this device).
 */
const TYPES = [
  {id:'section', label:'Section', prefix:'SEC', color:'#a7b0da'},
  {id:'user', label:'User', prefix:'URS', color:'#7b8cff'},
  {id:'functional', label:'Functional', prefix:'FRS', color:'#4fc1c6'},
  {id:'design', label:'Design', prefix:'DS', color:'#f7e463'},
  {id:'test', label:'Test', prefix:'TC', color:'#e8452c'},
];
const STATUSES = ['Draft','In review','Approved','Obsolete'];
const PRIORITIES = ['High','Medium','Low'];
const VERIFY = ['','Test','Inspection','Analysis','Demonstration'];
const KINDS = [
  {id:'satisfies', label:'satisfies', inv:'satisfied by'},
  {id:'verifies', label:'verifies', inv:'verified by'},
  {id:'derives', label:'derives from', inv:'source of'},
  {id:'relates', label:'relates to', inv:'related to'},
];
const W = 210, H = 74, GX = 34, GY = 70;

const S = {reqs:new Map(), links:new Map()};
let view = 'table', sel = null, selLink = null, panelOpen = false;
let db = null, mode = 'loading', loaded = false, readOnly = false, localEdited = false;
let hist = [], focusNext = null;
const tbl = {q:'', type:'', status:'', sort:'num', dir:1};
const vp = {tx:40, ty:40, k:1, init:false};
let drag = null, dragPos = null, linkKind = 'child';
const ptrs = new Map();

const $ = s => document.querySelector(s);
const main = $('#main'), panel = $('#panel');
const esc = v => String(v ?? '').replace(/[&<>"']/g, c => ({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));
const uid = p => p + Date.now().toString(36) + Math.random().toString(36).slice(2, 7);
const clone = o => o ? JSON.parse(JSON.stringify(o)) : null;
const typeOf = id => TYPES.find(t => t.id === id) || TYPES[1];
const kindOf = id => KINDS.find(k => k.id === id) || KINDS[3];
const opts = (list, cur) => list.map(o => { const v = typeof o === 'object' ? o.id : o, l = typeof o === 'object' ? o.label : (o || '—'); return `<option value="${esc(v)}"${v === cur ? ' selected' : ''}>${esc(l)}</option>`; }).join('');
const str = (v, n = 4000) => typeof v === 'string' ? v.slice(0, n) : (v == null ? '' : String(v).slice(0, n));
const numOr = (v, d) => Number.isFinite(+v) && v !== '' && v != null ? +v : d;

/* ---------- Tree helpers ---------- */
const effParent = r => r.parent && r.parent !== r.id && S.reqs.has(r.parent) ? r.parent : '';
const cmp = (a, b) => numOr(a.order, 0) - numOr(b.order, 0) || String(a.key).localeCompare(String(b.key));
function kidsOf(pid) { return [...S.reqs.values()].filter(r => effParent(r) === (pid || '')).sort(cmp); }
function tree() {
  const kids = new Map();
  for (const r of S.reqs.values()) { const p = effParent(r); if (!kids.has(p)) kids.set(p, []); kids.get(p).push(r); }
  for (const a of kids.values()) a.sort(cmp);
  const out = [], seen = new Set();
  const walk = (pid, depth, pre) => (kids.get(pid) || []).forEach((r, i) => {
    if (seen.has(r.id)) return; seen.add(r.id);
    const num = pre ? pre + '.' + (i + 1) : String(i + 1);
    out.push({r, depth, num}); walk(r.id, depth + 1, num);
  });
  walk('', 0, '');
  for (const r of S.reqs.values()) if (!seen.has(r.id)) { seen.add(r.id); out.push({r, depth:0, num:'–'}); walk(r.id, 1, '–'); }
  return out;
}
function isDesc(anc, id) {
  let c = S.reqs.get(id), n = 0;
  while (c && n++ < 2000) { const p = effParent(c); if (!p) return false; if (p === anc) return true; c = S.reqs.get(p); }
  return false;
}
function nextKey(type) {
  const pre = typeOf(type).prefix; let max = 0;
  for (const r of S.reqs.values()) { const m = String(r.key || '').match(/^([A-Za-z]+)-(\d+)$/); if (m && m[1] === pre) max = Math.max(max, +m[2]); }
  return pre + '-' + String(max + 1).padStart(3, '0');
}
const label = id => { const r = S.reqs.get(id); return r ? (r.key || '(no ID)') : '(deleted)'; };
const linksOf = id => [...S.links.values()].filter(l => (l.from === id || l.to === id) && S.reqs.has(l.from) && S.reqs.has(l.to));

/* ---------- Persistence ---------- */
const pending = new Map(), chains = new Map(); let flushT = null, inflight = 0;
const LS = 'reqapp.v1';
function setSave(s) {
  const el = $('#save');
  const t = {saving:'Saving…', saved:'Saved', local:'Saved on this device', loading:'Connecting…', error:'Not saved', ro:'View only'}[s] || s;
  el.textContent = t; el.className = 'pill' + (s === 'saved' || s === 'local' ? ' ok' : '');
}
function setNote(t) { const n = $('#note'); n.textContent = t; n.hidden = !t; }
function queue(col, id, val) {
  pending.set(col + '/' + id, val);
  if (mode === 'db') setSave('saving');
  clearTimeout(flushT); flushT = setTimeout(flush, 350);
}
function flush() {
  if (mode === 'local') { pending.clear(); saveLocal(); setSave('local'); return; }
  if (mode !== 'db') return;
  const items = [...pending]; pending.clear();
  for (const [path, val] of items) writeOne(path, val);
}
function writeOne(path, val) {
  inflight++;
  const prev = chains.get(path) || Promise.resolve();
  const p = prev.then(() => doWrite(path, val)).catch(onWriteError).finally(() => {
    inflight--; if (chains.get(path) === p) chains.delete(path);
    if (!inflight && !pending.size && !readOnly) setSave('saved');
  });
  chains.set(path, p);
}
async function doWrite(path, val) {
  const ref = db.doc(path);
  const go = () => val ? ref.set(val) : ref.delete();
  try { await go(); }
  catch (e) { if (e && e.code === 'unavailable') { await new Promise(r => setTimeout(r, 500 + Math.random() * 900)); await go(); } else throw e; }
}
function onWriteError(e) {
  const c = e && e.code;
  if (c === 'invalid_argument' || c === 'not_granted') { readOnly = true; setSave('ro'); setNote('You can view these requirements, but changes from this view are not being saved.'); }
  else if (c === 'quota_exceeded') { setSave('error'); setNote('Storage is full, so new changes aren\'t saving. Delete unused requirements, or copy your data out from Data.'); }
  else { setSave('error'); setNote('A change didn\'t save. Check your connection; copy your data out from Data if this keeps happening.'); }
}
function loadLocal() {
  try { const d = JSON.parse(localStorage.getItem(LS) || 'null'); if (d) { for (const r of d.reqs || []) S.reqs.set(r.id, r); for (const l of d.links || []) S.links.set(l.id, l); } } catch {}
}
function saveLocal() {
  try { localStorage.setItem(LS, JSON.stringify({reqs:[...S.reqs.values()], links:[...S.links.values()]})); }
  catch { setNote('This browser isn\'t saving. Copy your data out from Data before closing.'); }
}
function startLocal() {
  mode = 'local'; loadLocal(); loaded = true; setSave('local');
  setNote('Saving on this device only. Open it from Claude to keep requirements across devices.');
  renderNow();
}
function subscribe() {
  const got = {reqs:false, links:false};
  const to = setTimeout(() => { if (!loaded) { loaded = true; setNote('Your requirements can\'t be reached yet, so what you see may be out of date.'); renderNow(); } }, 10000);
  for (const col of ['reqs', 'links']) {
    db.collection(col).onSnapshot(snap => {
      for (const ch of snap.docChanges()) {
        const path = col + '/' + ch.doc.id;
        if (pending.has(path) || chains.has(path)) continue;
        if (ch.type === 'removed') S[col].delete(ch.doc.id);
        else S[col].set(ch.doc.id, {...clean(col, ch.doc.data()), id:ch.doc.id});
      }
      if (!snap.metadata.fromCache) {
        got[col] = true;
        if (got.reqs && got.links && !loaded) { loaded = true; clearTimeout(to); setNote(''); }
        else if (got.reqs && got.links) { clearTimeout(to); if ($('#note').textContent.startsWith('Your requirements can')) setNote(''); }
      }
      scheduleRender();
    }, () => { clearTimeout(to); loaded = true; setSave('error'); setNote('Live updates stopped. Reload the page to reconnect; copy your data out from Data first if you have unsaved changes.'); renderNow(); });
  }
}
function clean(col, d) {
  d = d || {};
  if (col === 'links') return {from:str(d.from, 200), to:str(d.to, 200), kind:KINDS.some(k => k.id === d.kind) ? d.kind : 'relates', updated:numOr(d.updated, 0)};
  return {key:str(d.key, 60), title:str(d.title, 500), text:str(d.text, 20000), type:TYPES.some(t => t.id === d.type) ? d.type : 'user',
    status:STATUSES.includes(d.status) ? d.status : 'Draft', priority:PRIORITIES.includes(d.priority) ? d.priority : 'Medium',
    verification:VERIFY.includes(d.verification) ? d.verification : '', parent:str(d.parent, 200), order:numOr(d.order, 0),
    x:d.x == null ? null : numOr(d.x, null), y:d.y == null ? null : numOr(d.y, null), updated:numOr(d.updated, 0)};
}
async function init() {
  setSave('loading'); renderNow();
  if (!(window.claude && window.claude.use)) { startLocal(); return; }
  let settled = false;
  const timer = setTimeout(() => { if (!settled) { settled = true; startLocal(); } }, 12000);
  let ns = null;
  try { ns = await window.claude.use('db'); } catch { ns = null; }
  if (settled) {
    if (ns && !localEdited) { db = ns; mode = 'db'; loaded = false; S.reqs.clear(); S.links.clear(); setNote(''); setSave('saved'); subscribe(); renderNow(); }
    return;
  }
  settled = true; clearTimeout(timer);
  if (ns) { db = ns; mode = 'db'; setSave('saved'); subscribe(); } else startLocal();
}

/* ---------- Changes & undo ---------- */
function put(col, id, val) {
  if (val) S[col].set(id, val); else S[col].delete(id);
  localEdited = true;
  if (readOnly) return;
  let body = null;
  if (val) { const {id:_, ...rest} = val; body = rest; }
  queue(col, id, body);
}
function change(entries, o = {}) {
  if (!entries.length) return;
  const before = entries.map(e => ({col:e.col, id:e.id, val:clone(S[e.col].get(e.id))}));
  for (const e of entries) put(e.col, e.id, e.val);
  if (o.hist !== false) record(before);
  scheduleRender();
}
function record(before) { hist.push(before); if (hist.length > 150) hist.shift(); $('#undo').disabled = !hist.length; }
function undo() {
  const b = hist.pop(); $('#undo').disabled = !hist.length;
  if (!b) return;
  for (const e of b) put(e.col, e.id, e.val ? {...e.val} : null);
  if (sel && !S.reqs.has(sel)) sel = null;
  if (selLink && !S.links.has(selLink)) selLink = null;
  renderNow(); toast('Undone');
}

/* placement in the outline: returns entries putting obj at index among parent's children */
function placeAt(obj, parent, index) {
  const sibs = kidsOf(parent).filter(r => r.id !== obj.id);
  index = Math.max(0, Math.min(index, sibs.length)); sibs.splice(index, 0, obj);
  const out = [], now = Date.now();
  sibs.forEach((r, i) => {
    if (r.id === obj.id) out.push({col:'reqs', id:r.id, val:{...obj, parent, order:i, updated:now}});
    else if (r.order !== i) out.push({col:'reqs', id:r.id, val:{...r, order:i}});
  });
  return out;
}
const idx = r => kidsOf(effParent(r)).findIndex(x => x.id === r.id);
function newReq(type, extra = {}) {
  const id = uid('r');
  return {id, key:nextKey(type), title:'', text:'', type, status:'Draft', priority:'Medium', verification:type === 'test' ? 'Test' : '', parent:'', order:0, x:null, y:null, updated:Date.now(), ...extra};
}
const childType = t => ({section:'user', user:'functional', functional:'design', design:'design', test:'test'})[t] || 'user';
function addAfter(id, type) {
  const r = S.reqs.get(id);
  if (!r) return addRoot(type || 'user');
  const n = newReq(type || r.type);
  change(placeAt(n, effParent(r), idx(r) + 1)); afterAdd(n.id);
}
function addChild(id) {
  const r = S.reqs.get(id); if (!r) return;
  const n = newReq(childType(r.type));
  change(placeAt(n, r.id, kidsOf(r.id).length)); afterAdd(n.id);
}
function addRoot(type, pos) {
  const n = newReq(type, pos || {});
  change(placeAt(n, '', kidsOf('').length)); afterAdd(n.id);
}
function afterAdd(id) { sel = id; selLink = null; focusNext = id; if (view === 'diagram') panelOpen = true; renderNow(); }
function move(id, d) { const r = S.reqs.get(id); if (!r) return; const i = idx(r); if (i + d < 0) return; change(placeAt(r, effParent(r), i + d)); }
function indent(id) {
  const r = S.reqs.get(id); if (!r) return; const i = idx(r); if (i < 1) return toast('Nothing above to put it under');
  const prev = kidsOf(effParent(r))[i - 1]; change(placeAt(r, prev.id, kidsOf(prev.id).length));
}
function outdent(id) {
  const r = S.reqs.get(id); if (!r) return; const p = effParent(r); if (!p) return toast('Already at the top level');
  const pr = S.reqs.get(p); change(placeAt(r, effParent(pr), idx(pr) + 1));
}
function setParent(id, pid) {
  const r = S.reqs.get(id); if (!r) return;
  if (pid === id || (pid && isDesc(id, pid))) return toast('That would put it inside itself');
  change(placeAt(r, pid, kidsOf(pid).length));
}
function delReq(id) {
  const r = S.reqs.get(id); if (!r) return;
  const p = effParent(r), base = numOr(r.order, 0), now = Date.now();
  const ents = kidsOf(id).map((k, i) => ({col:'reqs', id:k.id, val:{...k, parent:p, order:base + (i + 1) / 1000, updated:now}}));
  ents.push({col:'reqs', id, val:null});
  for (const l of S.links.values()) if (l.from === id || l.to === id) ents.push({col:'links', id:l.id, val:null});
  if (sel === id) sel = null;
  change(ents); toast(`Deleted ${r.key || 'requirement'}`, true);
}
function addLink(from, to, kind) {
  if (!from || !to || from === to) return toast('Pick a different requirement');
  if ([...S.links.values()].some(l => l.from === from && l.to === to && l.kind === kind)) return toast('That link already exists');
  const id = uid('l'); change([{col:'links', id, val:{id, from, to, kind, updated:Date.now()}}]);
  return id;
}
function delLink(id) { if (selLink === id) selLink = null; change([{col:'links', id, val:null}]); toast('Link removed', true); }

/* inline field editing shared by table, document and panel */
function fieldVal(el) { return el.isContentEditable ? el.innerText.replace(/\n+$/, '') : el.value; }
function bindFields(root) {
  root.addEventListener('focusin', e => { const el = e.target.closest('[data-f]'); if (el) el._start = clone(S.reqs.get(el.dataset.id)); });
  const onEdit = e => {
    const el = e.target.closest('[data-f]'); if (!el) return;
    const id = el.dataset.id, f = el.dataset.f, r = S.reqs.get(id); if (!r) return;
    if (f === 'parent') { if (e.type === 'change') { el._start = null; setParent(id, el.value); } return; }
    let v = fieldVal(el); if (f === 'title' || f === 'key') v = v.replace(/\n/g, ' ');
    if (r[f] === v) return;
    put('reqs', id, {...r, [f]:v, updated:Date.now()});
    if (f === 'type') { const row = el.closest('[data-row]'); if (row) row.style.setProperty('--c', typeOf(v).color); }
    scheduleRender();
  };
  root.addEventListener('input', onEdit);
  root.addEventListener('change', onEdit);
  root.addEventListener('focusout', e => {
    const el = e.target.closest('[data-f]'); if (!el || !el._start) return;
    const cur = S.reqs.get(el.dataset.id);
    if (cur && JSON.stringify(cur) !== JSON.stringify(el._start)) record([{col:'reqs', id:cur.id, val:el._start}]);
    el._start = null;
  });
  root.addEventListener('keydown', e => {
    const el = e.target.closest('[data-f]');
    if (el && e.key === 'Enter' && (el.dataset.f === 'title' || el.dataset.f === 'key') && el.isContentEditable) { e.preventDefault(); el.blur(); }
  });
  root.addEventListener('paste', e => {
    const el = e.target.closest('[contenteditable]'); if (!el) return;
    e.preventDefault(); const t = (e.clipboardData || window.clipboardData).getData('text/plain');
    document.execCommand('insertText', false, t);
  });
}

/* ---------- Rendering ---------- */
let rq = 0, dirty = {main:false, panel:false};
const editingIn = el => { const a = document.activeElement; return !!(a && a !== document.body && el.contains(a) && a.matches('input,textarea,select,[contenteditable]')); };
function scheduleRender() { if (!rq) rq = requestAnimationFrame(() => { rq = 0; renderNow(true); }); }
function renderNow(soft) {
  $('#count').textContent = S.reqs.size ? `${S.reqs.size} item${S.reqs.size === 1 ? '' : 's'}` : '';
  document.querySelectorAll('.tabs a').forEach(a => a.setAttribute('aria-selected', a.dataset.v === view));
  if (soft && (editingIn(main) || drag)) dirty.main = true; else { dirty.main = false; renderMain(); }
  if (soft && editingIn(panel)) dirty.panel = true; else { dirty.panel = false; renderPanel(); }
  doFocus();
}
document.addEventListener('focusout', () => setTimeout(() => {
  if (dirty.main && !editingIn(main) && !drag) { dirty.main = false; renderMain(); }
  if (dirty.panel && !editingIn(panel)) { dirty.panel = false; renderPanel(); }
}, 220));

function renderMain() {
  if (!loaded) { main.innerHTML = '<div class="empty"><h2>Loading your requirements…</h2></div>'; return; }
  if (!S.reqs.size) {
    main.innerHTML = `<div class="empty"><h2>No requirements yet</h2><p>Add one here, or load a small example set to see how the table, diagram and document stay in step.</p>
      <div class="bar"><button class="pri" data-act="add">+ Requirement</button><button data-act="example">Load example set</button></div></div>`;
    return;
  }
  if (view === 'table') renderTable(); else if (view === 'diagram') renderDiagram(); else renderDoc();
}
function doFocus() {
  if (!focusNext) return;
  const id = focusNext; focusNext = null;
  const el = (view === 'diagram' ? panel : main).querySelector(`[data-id="${CSS.escape(id)}"][data-f="title"]`);
  if (el) { el.focus(); el.scrollIntoView({block:'center'}); }
}

function traceChips(id) {
  return linksOf(id).map(l => {
    const out = l.from === id, other = out ? l.to : l.from, k = kindOf(l.kind);
    return `<button class="chip" data-jump="${esc(other)}" title="${esc(out ? k.label : k.inv)} ${esc(label(other))}"><b>${esc(out ? k.label : k.inv)}</b> ${esc(label(other))}</button>`;
  }).join('');
}
function parentOpts(r) {
  const t = tree();
  return `<option value="">— top level —</option>` + t.filter(x => x.r.id !== r.id && !isDesc(r.id, x.r.id))
    .map(x => `<option value="${esc(x.r.id)}"${effParent(r) === x.r.id ? ' selected' : ''}>${esc(x.num + ' ' + (x.r.key || '') + ' ' + (x.r.title || '').slice(0, 40))}</option>`).join('');
}

/* Table */
function renderTable() {
  const hd = [['num','#'],['key','ID'],['title','Title'],[null,'Text'],['type','Type'],['status','Status'],['priority','Priority'],[null,'Parent'],[null,'Trace'],[null,'']];
  main.innerHTML = `<div class="bar">
      <input type="search" id="q" placeholder="Search ID, title or text" value="${esc(tbl.q)}" aria-label="Search">
      <select id="ft" aria-label="Filter by type"><option value="">All types</option>${opts(TYPES, tbl.type)}</select>
      <select id="fs" aria-label="Filter by status"><option value="">All statuses</option>${opts(STATUSES, tbl.status)}</select>
      <span class="hint">Edits save as you type. Tap a column name to sort.</span></div>
    <div class="scroll"><table class="grid"><thead><tr>${hd.map(([k, l]) => `<th${k ? ` data-sort="${k}"` : ''}>${l}${tbl.sort === k ? (tbl.dir > 0 ? ' ↑' : ' ↓') : ''}</th>`).join('')}</tr></thead>
    <tbody id="tb"></tbody></table></div>`;
  renderRows();
}
function renderRows() {
  const tb = $('#tb'); if (!tb) return;
  let rows = tree();
  const q = tbl.q.trim().toLowerCase();
  if (q) rows = rows.filter(x => [x.r.key, x.r.title, x.r.text].join(' ').toLowerCase().includes(q));
  if (tbl.type) rows = rows.filter(x => x.r.type === tbl.type);
  if (tbl.status) rows = rows.filter(x => x.r.status === tbl.status);
  if (tbl.sort !== 'num') {
    const key = tbl.sort, rank = {type:TYPES.map(t => t.id), status:STATUSES, priority:PRIORITIES}[key];
    rows = rows.slice().sort((a, b) => {
      const va = rank ? rank.indexOf(a.r[key]) : String(a.r[key] || '').toLowerCase(), vb = rank ? rank.indexOf(b.r[key]) : String(b.r[key] || '').toLowerCase();
      return (va > vb ? 1 : va < vb ? -1 : 0) * tbl.dir;
    });
  } else if (tbl.dir < 0) rows = rows.slice().reverse();
  const flat = tbl.sort !== 'num' || q;
  tb.innerHTML = rows.map(({r, depth, num}) => `<tr data-row="${esc(r.id)}" class="${r.id === sel ? 'sel' : ''}" style="--c:${typeOf(r.type).color}">
    <td class="num">${esc(num)}</td>
    <td class="key"><input data-id="${esc(r.id)}" data-f="key" value="${esc(r.key)}" aria-label="ID"></td>
    <td class="tt"><input data-id="${esc(r.id)}" data-f="title" value="${esc(r.title)}" placeholder="Title" aria-label="Title" style="padding-left:${flat ? 8 : 8 + depth * 16}px"></td>
    <td class="tx"><textarea data-id="${esc(r.id)}" data-f="text" placeholder="Requirement text" aria-label="Text">${esc(r.text)}</textarea></td>
    <td><select data-id="${esc(r.id)}" data-f="type" aria-label="Type">${opts(TYPES, r.type)}</select></td>
    <td><select data-id="${esc(r.id)}" data-f="status" aria-label="Status">${opts(STATUSES, r.status)}</select></td>
    <td><select data-id="${esc(r.id)}" data-f="priority" aria-label="Priority">${opts(PRIORITIES, r.priority)}</select></td>
    <td><select data-id="${esc(r.id)}" data-f="parent" aria-label="Parent" style="max-width:180px">${parentOpts(r)}</select></td>
    <td><div class="chips">${traceChips(r.id)}</div></td>
    <td><button class="ghost" data-open="${esc(r.id)}">Details</button></td></tr>`).join('')
    || `<tr><td colspan="10" class="empty">Nothing matches that search.</td></tr>`;
}

/* Diagram */
function layout() {
  const pos = new Map(); let x = 0;
  const place = (r, d) => {
    const ks = kidsOf(r.id);
    if (!ks.length) { pos.set(r.id, {x, y:d * (H + GY)}); x += W + GX; return; }
    ks.forEach(k => place(k, d + 1));
    const a = pos.get(ks[0].id), b = pos.get(ks[ks.length - 1].id);
    pos.set(r.id, {x:(a.x + b.x) / 2, y:d * (H + GY)});
  };
  const seen = new Set();
  for (const {r, depth} of tree()) if (depth === 0 && !seen.has(r.id)) { seen.add(r.id); place(r, 0); x += GX; }
  return pos;
}
let autoPos = null;
function posOf(r) {
  if (dragPos && dragPos.id === r.id) return dragPos;
  if (r.x != null && r.y != null && Number.isFinite(r.x) && Number.isFinite(r.y)) return {x:r.x, y:r.y};
  return (autoPos && autoPos.get(r.id)) || {x:0, y:0};
}
function wrap(t, n) {
  const w = String(t || '').split(/\s+/), lines = [''];
  for (const s of w) { const L = lines.length - 1; if ((lines[L] + ' ' + s).trim().length > n && lines[L]) { if (lines.length === 2) { lines[1] += '…'; break; } lines.push(s); } else lines[L] = (lines[L] + ' ' + s).trim(); }
  return lines.map(l => l.length > n + 2 ? l.slice(0, n) + '…' : l);
}
function anchor(a, b) {
  const ca = {x:a.x + W / 2, y:a.y + H / 2}, cb = {x:b.x + W / 2, y:b.y + H / 2}, dx = cb.x - ca.x, dy = cb.y - ca.y;
  if (Math.abs(dx) * H > Math.abs(dy) * W) { const s = Math.sign(dx) || 1; return [{x:ca.x + s * W / 2, y:ca.y}, {x:cb.x - s * W / 2, y:cb.y}, 'h']; }
  const s = Math.sign(dy) || 1; return [{x:ca.x, y:ca.y + s * H / 2}, {x:cb.x, y:cb.y - s * H / 2}, 'v'];
}
const curve = (p, q, o) => { const c = o === 'h' ? (q.x - p.x) / 2 : (q.y - p.y) / 2; return o === 'h' ? `M${p.x},${p.y} C${p.x + c},${p.y} ${q.x - c},${q.y} ${q.x},${q.y}` : `M${p.x},${p.y} C${p.x},${p.y + c} ${q.x},${q.y - c} ${q.x},${q.y}`; };
function edgesSvg() {
  let s = '';
  for (const r of S.reqs.values()) {
    const p = effParent(r); if (!p) continue;
    const a = posOf(S.reqs.get(p)), b = posOf(r);
    const P = {x:a.x + W / 2, y:a.y + H}, Q = {x:b.x + W / 2, y:b.y};
    s += `<path class="e-par" d="${curve(P, Q, 'v')}"/>`;
  }
  for (const l of S.links.values()) {
    const a = S.reqs.get(l.from), b = S.reqs.get(l.to); if (!a || !b) continue;
    const [P, Q, o] = anchor(posOf(a), posOf(b)), d = curve(P, Q, o), k = kindOf(l.kind);
    s += `<path class="e-tr ${esc(l.kind)}${l.id === selLink ? ' sel' : ''}" d="${d}" marker-end="url(#ar)"/><path class="hit" data-link="${esc(l.id)}" d="${d}"/>
      <text class="elab" x="${(P.x + Q.x) / 2}" y="${(P.y + Q.y) / 2 - 4}" text-anchor="middle">${esc(k.label)}</text>`;
  }
  return s;
}
function nodesSvg() {
  return [...S.reqs.values()].map(r => {
    const p = posOf(r), t = typeOf(r.type), lines = wrap(r.title || 'Untitled', 24);
    return `<g class="node${r.type === 'section' ? ' sec' : ''}${r.id === sel ? ' sel' : ''}" data-node="${esc(r.id)}" transform="translate(${p.x},${p.y})">
      <rect class="box" width="${W}" height="${H}" rx="10"/><rect width="6" height="${H - 16}" x="0" y="8" rx="3" fill="${t.color}"/>
      <text class="k" x="16" y="20">${esc(r.key || '')}  ·  ${esc(t.label)}</text>
      ${lines.map((l, i) => `<text class="t" x="16" y="${40 + i * 17}">${esc(l)}</text>`).join('')}
      ${lines.length < 2 ? `<text class="st" x="16" y="${H - 10}">${esc(r.status)} · ${esc(r.priority)}</text>` : ''}
      <circle class="handle" data-handle="${esc(r.id)}" cx="${W}" cy="${H / 2}" r="8"/></g>`;
  }).join('');
}
function renderDiagram() {
  autoPos = layout();
  if (!main.querySelector('.dia')) {
    main.innerHTML = `<div class="bar">
      <label class="hint" for="lk">Drag a card's dot onto another card. The first card</label>
      <select id="lk" aria-label="Link meaning">${opts([{id:'child', label:'is the parent of'}, ...KINDS], linkKind)}</select>
      <span class="hint">the second.</span>
      <button id="arr">Tidy layout</button>
      <span class="hint">Double-click empty space to add.</span></div>
      <div class="dia"><svg id="svg" aria-label="Requirements diagram"><defs>
        <marker id="ar" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="8" markerHeight="8" orient="auto-start-reverse"><path d="M0,0L10,5L0,10z" fill="context-stroke"/></marker></defs>
        <g id="vp"><g id="eg"></g><g id="ng"></g><path id="tmp" class="tmp" d=""/></g></svg>
      <div class="zoom"><button data-z="out" aria-label="Zoom out">−</button><button data-z="fit">Fit</button><button data-z="in" aria-label="Zoom in">+</button></div></div>`;
    bindDiagram();
  }
  $('#eg').innerHTML = edgesSvg(); $('#ng').innerHTML = nodesSvg();
  if (!vp.init) { vp.init = true; fit(); } else applyVp();
}
function applyVp() { const g = $('#vp'); if (g) g.setAttribute('transform', `translate(${vp.tx},${vp.ty}) scale(${vp.k})`); }
function fit() {
  const svg = $('#svg'); if (!svg) return;
  const ps = [...S.reqs.values()].map(posOf); if (!ps.length) return;
  const x0 = Math.min(...ps.map(p => p.x)), y0 = Math.min(...ps.map(p => p.y)), x1 = Math.max(...ps.map(p => p.x)) + W, y1 = Math.max(...ps.map(p => p.y)) + H;
  const cw = svg.clientWidth || 800, ch = svg.clientHeight || 500;
  vp.k = Math.max(.2, Math.min(1.3, Math.min((cw - 40) / (x1 - x0), (ch - 40) / (y1 - y0))));
  vp.tx = (cw - (x1 - x0) * vp.k) / 2 - x0 * vp.k; vp.ty = (ch - (y1 - y0) * vp.k) / 2 - y0 * vp.k; applyVp();
}
function zoomAt(f, cx, cy) {
  const k = Math.max(.15, Math.min(2.5, vp.k * f)); f = k / vp.k;
  vp.tx = cx - (cx - vp.tx) * f; vp.ty = cy - (cy - vp.ty) * f; vp.k = k; applyVp();
}
function toWorld(e) { const b = $('#svg').getBoundingClientRect(); return {x:(e.clientX - b.left - vp.tx) / vp.k, y:(e.clientY - b.top - vp.ty) / vp.k, sx:e.clientX - b.left, sy:e.clientY - b.top}; }
function bindDiagram() {
  const svg = $('#svg');
  svg.addEventListener('pointerdown', e => {
    ptrs.set(e.pointerId, {x:e.clientX, y:e.clientY});
    try { svg.setPointerCapture(e.pointerId); } catch {}
    if (ptrs.size === 2) { const [a, b] = [...ptrs.values()]; drag = {kind:'pinch', d:Math.hypot(a.x - b.x, a.y - b.y), k:vp.k}; dragPos = null; return; }
    const p = toWorld(e), h = e.target.closest('[data-handle]'), n = e.target.closest('[data-node]'), l = e.target.closest('[data-link]');
    if (h) drag = {kind:'connect', from:h.dataset.handle};
    else if (n) { const r = S.reqs.get(n.dataset.node); const q = posOf(r); drag = {kind:'node', id:r.id, ox:p.x - q.x, oy:p.y - q.y, sx:e.clientX, sy:e.clientY, moved:false, el:n}; }
    else if (l) { drag = null; selLink = l.dataset.link; sel = null; panelOpen = true; renderNow(); }
    else drag = {kind:'pan', sx:e.clientX, sy:e.clientY, tx:vp.tx, ty:vp.ty, moved:false};
  });
  svg.addEventListener('pointermove', e => {
    if (ptrs.has(e.pointerId)) ptrs.set(e.pointerId, {x:e.clientX, y:e.clientY});
    if (!drag) return;
    if (drag.kind === 'pinch' && ptrs.size === 2) {
      const [a, b] = [...ptrs.values()], d = Math.hypot(a.x - b.x, a.y - b.y), r = svg.getBoundingClientRect();
      zoomAt((drag.k * d / drag.d) / vp.k, (a.x + b.x) / 2 - r.left, (a.y + b.y) / 2 - r.top); return;
    }
    const p = toWorld(e);
    if (drag.kind === 'node') {
      if (!drag.moved && Math.hypot(e.clientX - drag.sx, e.clientY - drag.sy) < 5) return;
      drag.moved = true; dragPos = {id:drag.id, x:Math.round(p.x - drag.ox), y:Math.round(p.y - drag.oy)};
      drag.el.setAttribute('transform', `translate(${dragPos.x},${dragPos.y})`); $('#eg').innerHTML = edgesSvg();
    } else if (drag.kind === 'pan') {
      if (Math.hypot(e.clientX - drag.sx, e.clientY - drag.sy) > 4) drag.moved = true;
      vp.tx = drag.tx + e.clientX - drag.sx; vp.ty = drag.ty + e.clientY - drag.sy; applyVp();
    } else if (drag.kind === 'connect') {
      const a = posOf(S.reqs.get(drag.from)); $('#tmp').setAttribute('d', `M${a.x + W},${a.y + H / 2} L${p.x},${p.y}`);
    }
  });
  const end = e => {
    ptrs.delete(e.pointerId);
    const d = drag; if (!d) return;
    if (d.kind === 'pinch') { if (!ptrs.size) drag = null; return; }
    drag = null;
    if (d.kind === 'node') {
      if (d.moved && dragPos) { const r = S.reqs.get(d.id), np = dragPos; dragPos = null; if (r) change([{col:'reqs', id:r.id, val:{...r, x:np.x, y:np.y}}]); }
      else { dragPos = null; sel = d.id; selLink = null; panelOpen = true; renderNow(); }
    } else if (d.kind === 'pan') { if (!d.moved && e.type === 'pointerup') { sel = null; selLink = null; renderNow(); } }
    else if (d.kind === 'connect') {
      $('#tmp').setAttribute('d', '');
      const t = document.elementFromPoint(e.clientX, e.clientY), n = t && t.closest && t.closest('[data-node]');
      if (n && n.dataset.node !== d.from) connect(d.from, n.dataset.node);
    }
    if (dirty.main) { dirty.main = false; renderMain(); }
  };
  svg.addEventListener('pointerup', end); svg.addEventListener('pointercancel', end);
  svg.addEventListener('wheel', e => { e.preventDefault(); const p = toWorld(e); zoomAt(Math.exp(-e.deltaY * .0015), p.sx, p.sy); }, {passive:false});
  svg.addEventListener('dblclick', e => {
    const hit = document.elementFromPoint(e.clientX, e.clientY);
    if (hit && hit.closest && hit.closest('[data-node],[data-link]')) { panelOpen = true; renderPanel(); return; }
    const p = toWorld(e); addRoot('user', {x:Math.round(p.x - W / 2), y:Math.round(p.y - H / 2)});
  });
  main.querySelector('.zoom').addEventListener('click', e => {
    const z = e.target.closest('[data-z]'); if (!z) return; const b = svg.getBoundingClientRect();
    if (z.dataset.z === 'fit') fit(); else zoomAt(z.dataset.z === 'in' ? 1.25 : .8, b.width / 2, b.height / 2);
  });
  $('#lk').addEventListener('change', e => { linkKind = e.target.value; });
  $('#arr').addEventListener('click', () => {
    const pos = layout(); const ents = [];
    for (const r of S.reqs.values()) { const p = pos.get(r.id); if (p && (r.x !== p.x || r.y !== p.y)) ents.push({col:'reqs', id:r.id, val:{...r, x:p.x, y:p.y}}); }
    change(ents); setTimeout(fit, 30); toast('Laid out by hierarchy', true);
  });
}
function connect(a, b) {
  if (linkKind === 'child') {
    if (isDesc(b, a)) return toast('That would put it inside itself');
    const r = S.reqs.get(b); change(placeAt(r, a, kidsOf(a).length)); toast(`${label(b)} is now under ${label(a)}`, true);
  } else { if (addLink(a, b, linkKind)) toast(`${label(a)} ${kindOf(linkKind).label} ${label(b)}`, true); }
}

/* Document */
function renderDoc() {
  const t = tree();
  main.innerHTML = `<article class="paper">
    <div class="bar"><button class="pri" data-act="add-sec">+ Section</button><button data-act="add">+ Requirement</button><button data-act="md">Copy as Markdown</button></div>
    <h1>Requirements specification</h1>
    <p class="dm">${t.filter(x => x.r.type !== 'section').length} requirements in ${t.filter(x => x.r.type === 'section').length} sections. Click any text to edit it.</p>
    ${t.map(({r, depth, num}) => {
      const id = esc(r.id);
      if (r.type === 'section') { const h = 'h' + Math.min(4, depth + 2);
        return `<${h} class="dsec" data-row="${id}"><span class="n">${esc(num)}</span><span contenteditable="true" data-id="${id}" data-f="title" data-ph="Section title">${esc(r.title)}</span></${h}>
          <div class="dtext" contenteditable="true" data-id="${id}" data-f="text" data-ph="Optional introduction">${esc(r.text)}</div>
          <div class="dact"><button data-child="${id}">+ Inside</button><button data-after="${id}">+ After</button><button data-open="${id}">Details</button></div>`; }
      return `<section class="dreq${r.id === sel ? ' sel' : ''}" data-row="${id}" style="--c:${typeOf(r.type).color};margin-left:${Math.min(depth, 4) * 14}px">
        <div class="dhead"><span class="n">${esc(num)}</span><span class="dkey">${esc(r.key)}</span><span class="dtitle" contenteditable="true" data-id="${id}" data-f="title" data-ph="Title">${esc(r.title)}</span></div>
        <div class="dtext" contenteditable="true" data-id="${id}" data-f="text" data-ph="The system shall…">${esc(r.text)}</div>
        <div class="dmeta"><select data-id="${id}" data-f="type" aria-label="Type">${opts(TYPES, r.type)}</select><select data-id="${id}" data-f="status" aria-label="Status">${opts(STATUSES, r.status)}</select><select data-id="${id}" data-f="priority" aria-label="Priority">${opts(PRIORITIES, r.priority)}</select>${traceChips(r.id)}</div>
        <div class="dact"><button data-child="${id}">+ Inside</button><button data-after="${id}">+ After</button><button data-open="${id}">Details</button></div></section>`;
    }).join('')}</article>`;
}
function markdown() {
  const lines = ['# Requirements specification', ''];
  for (const {r, depth, num} of tree()) {
    if (r.type === 'section') { lines.push('#'.repeat(Math.min(6, depth + 2)) + ` ${num} ${r.title || 'Untitled section'}`, ''); if (r.text) lines.push(r.text, ''); continue; }
    lines.push(`**${num} ${r.key} — ${r.title || 'Untitled'}**  `);
    if (r.text) lines.push(r.text.replace(/\n/g, '  \n') + '  ');
    const tr = linksOf(r.id).map(l => l.from === r.id ? `${kindOf(l.kind).label} ${label(l.to)}` : `${kindOf(l.kind).inv} ${label(l.from)}`);
    lines.push(`*${typeOf(r.type).label} · ${r.status} · ${r.priority} priority${r.verification ? ' · verified by ' + r.verification.toLowerCase() : ''}${tr.length ? ' · ' + tr.join(', ') : ''}*`, '');
  }
  return lines.join('\n');
}

/* Panel */
function renderPanel() {
  const w = $('#wrap');
  const r = sel && S.reqs.get(sel), l = selLink && S.links.get(selLink);
  if (!panelOpen || (!r && !l)) { panel.hidden = true; w.classList.remove('open'); return; }
  panel.hidden = false; w.classList.add('open');
  if (l) {
    panel.innerHTML = `<div class="ph"><h2>Trace link</h2><span class="sp"></span><button class="ghost" data-act="close" aria-label="Close">Close</button></div>
      <div class="fl"><p><button class="chip" data-jump="${esc(l.from)}">${esc(label(l.from))}</button></p>
      <label>Meaning<select id="lkind">${opts(KINDS, l.kind)}</select></label>
      <p><button class="chip" data-jump="${esc(l.to)}">${esc(label(l.to))}</button></p>
      <div class="row"><button id="lswap">Swap direction</button><button class="danger" data-dellink="${esc(l.id)}">Remove link</button></div></div>`;
    return;
  }
  const id = esc(r.id), all = tree().filter(x => x.r.id !== r.id && x.r.type !== 'section');
  panel.innerHTML = `<div class="ph"><h2>${esc(r.key || 'Requirement')}</h2><span class="sp"></span><button class="ghost" data-act="close">Close</button></div>
    <div class="fl">
      <div class="two"><label>ID<input data-id="${id}" data-f="key" value="${esc(r.key)}"></label><label>Type<select data-id="${id}" data-f="type">${opts(TYPES, r.type)}</select></label></div>
      <label>Title<input data-id="${id}" data-f="title" value="${esc(r.title)}"></label>
      <label>Text<textarea data-id="${id}" data-f="text" rows="5">${esc(r.text)}</textarea></label>
      <div class="two"><label>Status<select data-id="${id}" data-f="status">${opts(STATUSES, r.status)}</select></label><label>Priority<select data-id="${id}" data-f="priority">${opts(PRIORITIES, r.priority)}</select></label></div>
      <div class="two"><label>Verified by<select data-id="${id}" data-f="verification">${opts(VERIFY, r.verification)}</select></label><label>Parent<select data-id="${id}" data-f="parent">${parentOpts(r)}</select></label></div>
    </div>
    <div class="grp"><h3>Place in the outline</h3><div class="row">
      <button data-mv="-1" aria-label="Move up">Up</button><button data-mv="1" aria-label="Move down">Down</button><button data-ind="out">Outdent</button><button data-ind="in">Indent</button>
      <button data-child="${id}">+ Inside</button><button data-after="${id}">+ After</button></div></div>
    <div class="grp"><h3>Trace links</h3>
      ${linksOf(r.id).map(k => { const out = k.from === r.id, o = out ? k.to : k.from, kd = kindOf(k.kind);
        return `<div class="lk"><span><b>${esc(out ? kd.label : kd.inv)}</b> <button class="chip" data-jump="${esc(o)}">${esc(label(o))}</button> ${esc((S.reqs.get(o).title || '').slice(0, 40))}</span><button class="ghost" data-dellink="${esc(k.id)}" aria-label="Remove link">Remove</button></div>`; }).join('') || '<p class="muted" style="margin:0">No trace links yet.</p>'}
      <div class="addlk"><select id="nk" aria-label="Link meaning">${opts(KINDS, 'satisfies')}</select>
        <select id="nt" aria-label="Link to"><option value="">Choose…</option>${all.map(x => `<option value="${esc(x.r.id)}">${esc((x.r.key || '') + ' ' + (x.r.title || '').slice(0, 36))}</option>`).join('')}</select>
        <button id="nl">Link</button></div></div>
    <div class="grp"><button class="danger" data-del="${id}">Delete ${esc(r.key || 'requirement')}</button></div>`;
}

/* ---------- Shared UI ---------- */
let toastT;
function toast(msg, canUndo) {
  const t = $('#toast');
  t.innerHTML = `<span>${esc(msg)}</span>${canUndo && hist.length ? '<button data-act="undo">Undo</button>' : ''}`;
  t.hidden = false; clearTimeout(toastT); toastT = setTimeout(() => { t.hidden = true; }, 4200);
}
function modal(html) {
  const m = document.createElement('div'); m.className = 'modal'; m.innerHTML = `<div class="box" role="dialog" aria-modal="true">${html}</div>`;
  m.addEventListener('click', e => { if (e.target === m || e.target.closest('[data-x]')) m.remove(); });
  document.body.append(m); return m;
}
async function copy(text, what) {
  try { await navigator.clipboard.writeText(text); toast(`${what} copied`); }
  catch { const m = modal(`<h2>Copy ${esc(what)}</h2><p class="muted">Select all and copy.</p><textarea readonly>${esc(text)}</textarea><div class="bar" style="margin-top:12px"><button data-x>Close</button></div>`); m.querySelector('textarea').select(); }
}
function csv() {
  const q = v => '"' + String(v ?? '').replace(/"/g, '""') + '"';
  const head = ['Number','ID','Title','Text','Type','Status','Priority','Verified by','Parent ID','Trace'];
  return [head.map(q).join(','), ...tree().map(({r, num}) => [num, r.key, r.title, r.text, typeOf(r.type).label, r.status, r.priority, r.verification,
    effParent(r) ? label(effParent(r)) : '', linksOf(r.id).filter(l => l.from === r.id).map(l => kindOf(l.kind).label + ' ' + label(l.to)).join('; ')].map(q).join(','))].join('\n');
}
function dataDialog() {
  const json = JSON.stringify({format:'requirements-app/1', reqs:[...S.reqs.values()], links:[...S.links.values()]}, null, 2);
  const m = modal(`<h2>Your data</h2><p class="muted">Copy everything out, or paste a copy back in. Importing adds new items and replaces ones with the same internal id, and you can undo it.</p>
    <div class="bar"><button data-c="json">Copy JSON</button><button data-c="csv">Copy CSV for Excel</button><button data-c="md">Copy as Markdown</button></div>
    <textarea id="imp" placeholder="Paste exported JSON here to import" aria-label="Import JSON"></textarea>
    <div class="bar" style="margin-top:12px"><button class="pri" id="doimp">Import</button>${S.reqs.size ? '' : '<button id="ex2">Load example set</button>'}<span class="sp" style="flex:1"></span><button data-x>Close</button></div>`);
  m.addEventListener('click', e => {
    const c = e.target.closest('[data-c]');
    if (c) copy(c.dataset.c === 'json' ? json : c.dataset.c === 'csv' ? csv() : markdown(), c.dataset.c === 'json' ? 'JSON' : c.dataset.c === 'csv' ? 'CSV' : 'Markdown');
    if (e.target.id === 'ex2') { m.remove(); loadExample(); }
    if (e.target.id === 'doimp') {
      let d; try { d = JSON.parse(m.querySelector('#imp').value); } catch { return toast('That isn\'t valid JSON'); }
      if (!d || !Array.isArray(d.reqs)) return toast('No requirements found in that JSON');
      const ents = [];
      for (const r of d.reqs.slice(0, 5000)) { const id = str(r && r.id, 200); if (!/^[\w.~:@+-]+$/.test(id)) continue; ents.push({col:'reqs', id, val:{...clean('reqs', r), id}}); }
      for (const l of (Array.isArray(d.links) ? d.links : []).slice(0, 10000)) { const id = str(l && l.id, 200); if (!/^[\w.~:@+-]+$/.test(id)) continue; ents.push({col:'links', id, val:{...clean('links', l), id}}); }
      m.remove(); change(ents); toast(`Imported ${ents.filter(x => x.col === 'reqs').length} requirements`, true);
    }
  });
}
function loadExample() {
  if (!loaded) return;
  const mk = [], ids = {};
  const R = (k, type, title, text, parent, o, extra = {}) => { const id = uid('r'); ids[k] = id; mk.push({id, key:type === 'section' ? '' : k, title, text, type, status:'Draft', priority:'Medium', verification:type === 'test' ? 'Test' : '', parent:parent ? ids[parent] : '', order:o, x:null, y:null, updated:Date.now(), ...extra}); };
  R('S1', 'section', 'Batch execution', 'How operators record work at the line.', '', 0);
  R('URS-001', 'user', 'Record batch steps electronically', 'Operators shall record each batch step electronically at the line, without paper.', 'S1', 0, {priority:'High', status:'Approved'});
  R('FRS-001', 'functional', 'Step entry screen', 'The step screen shall capture the value, the operator ID and a timestamp for each step.', 'URS-001', 0, {status:'In review'});
  R('FRS-002', 'functional', 'Block out-of-range entries', 'Entries outside the defined range shall be blocked until a supervisor reviews them.', 'URS-001', 1, {priority:'High'});
  R('S2', 'section', 'Data integrity', 'Audit trail and electronic signatures.', '', 1);
  R('URS-002', 'user', 'Complete audit trail', 'The system shall keep a complete, secure audit trail of every change to a batch record.', 'S2', 0, {priority:'High', status:'Approved'});
  R('FRS-003', 'functional', 'Audit record per change', 'Every create, change and delete shall write an audit record with old value, new value, user, time and reason.', 'URS-002', 0);
  R('DS-001', 'design', 'Append-only audit table', 'Audit records are stored in an append-only table written by database triggers.', 'FRS-003', 0, {priority:'Low'});
  R('URS-003', 'user', 'Signed batch release', 'Batch release shall require an electronic signature by Quality.', 'S2', 1, {priority:'High'});
  R('FRS-004', 'functional', 'Release signature', 'The release signature shall ask for user ID and password and record the meaning of the signature.', 'URS-003', 0);
  R('S3', 'section', 'Verification', 'Tests that show the requirements are met.', '', 2);
  R('TC-001', 'test', 'Out-of-range entry is blocked', 'Enter a value above the limit and check the entry is blocked and a review is requested.', 'S3', 0);
  R('TC-002', 'test', 'Audit record content', 'Change a recorded value and check the audit record holds old and new value, user, time and reason.', 'S3', 1);
  R('TC-003', 'test', 'Signature prompts and meaning', 'Release a batch and check both credentials are asked for and the meaning is stored.', 'S3', 2);
  const L = (a, b, kind) => { const id = uid('l'); return {id, from:ids[a], to:ids[b], kind, updated:Date.now()}; };
  const links = [L('TC-001', 'FRS-002', 'verifies'), L('TC-002', 'FRS-003', 'verifies'), L('TC-003', 'FRS-004', 'verifies'), L('FRS-004', 'FRS-003', 'relates')];
  change([...mk.map(v => ({col:'reqs', id:v.id, val:v})), ...links.map(v => ({col:'links', id:v.id, val:v}))]);
  vp.init = false; renderNow(); toast('Example set loaded', true);
}
function jump(id) {
  if (!S.reqs.has(id)) return;
  sel = id; selLink = null;
  if (view === 'diagram') {
    panelOpen = true; renderNow();
    const svg = $('#svg'), p = posOf(S.reqs.get(id));
    if (svg) { vp.tx = svg.clientWidth / 2 - (p.x + W / 2) * vp.k; vp.ty = svg.clientHeight / 2 - (p.y + H / 2) * vp.k; applyVp(); }
    return;
  }
  if (view === 'table' && (tbl.q || tbl.type || tbl.status)) { tbl.q = tbl.type = tbl.status = ''; }
  renderNow();
  const el = main.querySelector(`[data-row="${CSS.escape(id)}"]`);
  if (el) { el.scrollIntoView({block:'center', behavior:'smooth'}); el.classList.remove('flash'); void el.offsetWidth; el.classList.add('flash'); }
}
function markSel() {
  main.querySelectorAll('[data-row]').forEach(el => el.classList.toggle('sel', el.dataset.row === sel));
  main.querySelectorAll('[data-node]').forEach(el => el.classList.toggle('sel', el.dataset.node === sel));
}

/* ---------- Events ---------- */
bindFields(main); bindFields(panel);
document.addEventListener('click', e => {
  const t = e.target.closest('button,[data-sort]'); if (!t) return;
  const a = t.dataset;
  if (a.act === 'add' || t.id === 'add') { if (!loaded) return; return sel && view !== 'diagram' ? addAfter(sel, (S.reqs.get(sel) || {}).type === 'section' ? 'user' : undefined) : addRoot('user'); }
  if (a.act === 'add-sec') return addRoot('section');
  if (a.act === 'example') return loadExample();
  if (a.act === 'md') return copy(markdown(), 'Markdown');
  if (a.act === 'undo' || t.id === 'undo') { $('#toast').hidden = true; return undo(); }
  if (a.act === 'close') { panelOpen = false; return renderPanel(); }
  if (t.id === 'data') return dataDialog();
  if (a.sort) { if (tbl.sort === a.sort) tbl.dir *= -1; else { tbl.sort = a.sort; tbl.dir = 1; } return renderTable(); }
  if (a.open) { sel = a.open; selLink = null; panelOpen = true; markSel(); return renderPanel(); }
  if (a.jump) return jump(a.jump);
  if (a.child) return addChild(a.child);
  if (a.after) return addAfter(a.after);
  if (a.del) return delReq(a.del);
  if (a.dellink) return delLink(a.dellink);
  if (a.mv) return move(sel, +a.mv);
  if (a.ind) return a.ind === 'in' ? indent(sel) : outdent(sel);
  if (t.id === 'nl') { const to = $('#nt').value; if (!to) return toast('Choose a requirement to link to'); if (addLink(sel, to, $('#nk').value)) toast('Linked', true); return; }
  if (t.id === 'lswap') { const l = S.links.get(selLink); if (l) change([{col:'links', id:l.id, val:{...l, from:l.to, to:l.from, updated:Date.now()}}]); return; }
});
main.addEventListener('pointerdown', e => {
  if (view === 'diagram') return;
  const row = e.target.closest('[data-row]'); if (row && row.dataset.row !== sel) { sel = row.dataset.row; selLink = null; markSel(); if (panelOpen) renderPanel(); }
});
main.addEventListener('input', e => {
  if (e.target.id === 'q') { tbl.q = e.target.value; renderRows(); }
});
main.addEventListener('change', e => {
  if (e.target.id === 'ft') { tbl.type = e.target.value; renderRows(); }
  if (e.target.id === 'fs') { tbl.status = e.target.value; renderRows(); }
});
panel.addEventListener('change', e => {
  if (e.target.id === 'lkind') { const l = S.links.get(selLink); if (l) change([{col:'links', id:l.id, val:{...l, kind:e.target.value, updated:Date.now()}}]); }
});
document.addEventListener('keydown', e => {
  const a = document.activeElement, typing = a && a.matches && a.matches('input,textarea,select,[contenteditable]');
  if ((e.ctrlKey || e.metaKey) && e.key.toLowerCase() === 'z' && !e.shiftKey && !typing) { e.preventDefault(); undo(); }
  if (e.key === 'Escape' && document.querySelector('.modal')) document.querySelector('.modal').remove();
  if (view === 'diagram' && !typing && (e.key === 'Delete' || e.key === 'Backspace')) { if (selLink) delLink(selLink); else if (sel) delReq(sel); }
});
function route() {
  const h = location.hash.slice(1);
  view = ['table', 'diagram', 'document'].includes(h) ? h : 'table';
  if (view === 'diagram') vp.init = false;
  main.innerHTML = ''; renderNow();
}
window.addEventListener('hashchange', route);
route();
init();
}
