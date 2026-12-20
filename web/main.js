// Interface do Tarski: editor, paleta, menus, avaliação no worker e painel de resultados.
import { Editor } from './editor/editor.js';
import { SYMBOLS, EXTRA_PALETTE } from '../src/lang/symbols.js';
import { Interpreter } from '../src/runtime/evaluator.js';
import { EXAMPLES } from './examples.js';
import { helpHTML } from './help.js';

const $ = (sel) => document.querySelector(sel);
const STORE = 'tarski.';
const TIMEOUT_MS = 15000;
const DEBOUNCE_MS = 350;

const esc = (s) => String(s).replace(/[&<>"]/g, (c) => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;' })[c]);

// ---------- preferências ----------
const settings = {
  autoReplace: true, palette: true, autoRun: true, theme: 'system',
  ...JSON.parse(localStorage.getItem(STORE + 'settings') || '{}'),
};
const saveSettings = () => localStorage.setItem(STORE + 'settings', JSON.stringify(settings));

// ---------- editor ----------
const builtins = new Set(new Interpreter().global.vars.keys());
const editor = new Editor($('#editor'), {
  builtins,
  onChange: (src) => {
    localStorage.setItem(STORE + 'source', src);
    if (settings.autoRun) scheduleRun();
    else $('#results').classList.add('stale');
  },
  onRun: () => runNow(),
  onSave: () => saveFile(),
});
editor.autoReplace = settings.autoReplace;

// ---------- avaliação ----------
let worker = null;
let runId = 0;
let pending = null;   // { id, timer }
let debounce = null;
let lastResults = [];

function startWorker() {
  worker = new Worker(new URL('./worker.js', import.meta.url), { type: 'module' });
  worker.onmessage = ({ data }) => { if (data.type === 'result') handleResult(data); };
  worker.onerror = (e) => {
    finishPending();
    setStatus(`falha ao carregar o avaliador: ${e.message ?? 'erro desconhecido'}`, true);
  };
}

function scheduleRun() {
  clearTimeout(debounce);
  debounce = setTimeout(runNow, DEBOUNCE_MS);
}

function finishPending() {
  if (pending) clearTimeout(pending.timer);
  pending = null;
  $('#busy').hidden = true;
}

function runNow() {
  clearTimeout(debounce);
  if (pending) { worker.terminate(); startWorker(); finishPending(); } // descarta a avaliação anterior
  const id = ++runId;
  const timer = setTimeout(() => {
    worker.terminate();
    startWorker();
    finishPending();
    showError({ message: `a avaliação passou de ${TIMEOUT_MS / 1000} s e foi interrompida`, line: null }, []);
    setStatus('tempo esgotado', true);
  }, TIMEOUT_MS);
  pending = { id, timer };
  setTimeout(() => { if (pending?.id === id) $('#busy').hidden = false; }, 150);
  worker.postMessage({ type: 'run', id, source: editor.value });
}

function handleResult(data) {
  if (!pending || data.id !== pending.id) return;
  finishPending();
  lastResults = data.results;
  renderResults(data.results, data.error);
  editor.setErrors(data.error ? [data.error] : []);
  const n = data.results.length;
  const t = `${Math.round(data.time)} ms`;
  if (data.error) setStatus(`erro${data.error.line ? ` na linha ${data.error.line}` : ''}: ${data.error.message}`, true);
  else setStatus(`${n} ${n === 1 ? 'consulta' : 'consultas'} · ${t}`);
}

// ---------- resultados ----------
const boolHTML = (b) => `<span class="${b ? 'bool-v' : 'bool-f'}">${b ? 'V' : 'F'}</span>`;
const modelHTML = (entries) => {
  if (entries.length === 0) return '<span class="note">(nenhuma incógnita)</span>';
  const plain = entries.filter((e) => !e[2]);
  const rich = entries.filter((e) => e[2]);
  return (plain.length ? `<div class="model">${plain.map(([n, v]) => `<span class="assign"><b>${esc(n)}</b> = ${valueText(v)}</span>`).join('')}</div>` : '')
    + rich.map(([n, , view]) => `<div class="rich-entry"><span class="assign"><b>${esc(n)}</b> =</span>${viewHTML(view)}</div>`).join('');
};

// ---------- Mundo de Tarski (como tarski_world.js, com as cores dos slides) ----------
const WORLD_FILL = { azul: '#3f6fd8', cinza: '#9a9aa0', rosa: '#e86fa6' };
function worldSVG(w) {
  const cell = w.n <= 5 ? 56 : Math.max(32, Math.floor(300 / w.n));
  const pad = 22, board = w.n * cell, size = board + 2 * pad;
  const parts = [];
  parts.push(`<rect x="${pad}" y="${pad}" width="${board}" height="${board}" class="w-board"/>`);
  for (let i = 0; i <= w.n; i++) {
    const v = pad + i * cell;
    parts.push(`<line x1="${v}" y1="${pad}" x2="${v}" y2="${pad + board}" class="w-grid"/>`);
    parts.push(`<line x1="${pad}" y1="${v}" x2="${pad + board}" y2="${v}" class="w-grid"/>`);
  }
  for (let i = 1; i <= w.n; i++) {
    parts.push(`<text x="${pad + (i - 0.5) * cell}" y="${pad + board + 15}" class="w-coord">${i}</text>`);
    parts.push(`<text x="${pad - 9}" y="${pad + (w.n - i + 0.5) * cell + 4}" class="w-coord">${i}</text>`);
  }
  const r = cell * 0.27;
  for (const o of w.objects) {
    const cx = pad + (o.x - 0.5) * cell, cy = pad + (w.n - o.y + 0.5) * cell - 4;
    const fill = WORLD_FILL[o.cor] ?? '#888';
    let shape;
    if (o.forma === 'tri') {
      shape = `<polygon points="${cx},${cy - r * 1.1} ${cx - r * 1.1},${cy + r * 0.9} ${cx + r * 1.1},${cy + r * 0.9}" fill="${fill}" class="w-shape"/>`;
    } else if (o.forma === 'quad') {
      shape = `<rect x="${cx - r}" y="${cy - r}" width="${2 * r}" height="${2 * r}" fill="${fill}" class="w-shape"/>`;
    } else {
      shape = `<circle cx="${cx}" cy="${cy}" r="${r}" fill="${fill}" class="w-shape"/>`;
    }
    parts.push(`<g><title>${esc(o.name)}: ${o.forma} ${o.cor} (${o.x}, ${o.y})</title>${shape}<text x="${cx}" y="${cy + r + 13}" class="w-name">${esc(o.name)}</text></g>`);
  }
  return `<svg class="world" width="${size}" height="${size + 6}" viewBox="0 0 ${size} ${size + 6}" role="img" aria-label="Mundo de Tarski ${w.n}×${w.n}">${parts.join('')}</svg>`;
}
const valueText = (t) => (t === 'V' || t === 'F' ? boolHTML(t === 'V') : esc(t));

function viewHTML(v) {
  switch (v.kind) {
    case 'verdict': {
      let h = `<span class="badge ${v.ok ? 'good' : 'bad'}">${v.ok ? '✓' : '✗'} ${esc(v.label)}</span>`;
      if (v.model) h += `<div class="model-title">${v.modelTitle}</div>${modelHTML(v.model)}`;
      if (v.note) h += `<div class="note">${esc(v.note)}</div>`;
      return h;
    }
    case 'model': return modelHTML(v.entries);
    case 'models': {
      const more = v.total > v.items.length ? `<div class="note">… e mais ${v.total - v.items.length}</div>` : '';
      return `<div class="model-title">${v.total} ${v.total === 1 ? 'modelo' : 'modelos'}</div>
        <ol class="models">${v.items.map((e) => `<li>${modelHTML(e)}</li>`).join('')}</ol>${more}`;
    }
    case 'table': {
      const head = v.headers.map((h, i) => `<th class="${i === v.varCount && i > 0 ? 'sep' : ''}">${esc(h)}</th>`).join('');
      const rows = v.rows.map((r) => `<tr>${r.map((b, i) =>
        `<td class="${b ? 'v' : 'f'}${i === v.varCount && i > 0 ? ' sep' : ''}">${b ? 'V' : 'F'}</td>`).join('')}</tr>`).join('');
      return `<div style="overflow-x:auto"><table class="truth"><thead><tr>${head}</tr></thead><tbody>${rows}</tbody></table></div>`;
    }
    case 'grid': {
      const head = v.colLabels ? `<tr>${v.rowLabels ? '<th></th>' : ''}${v.colLabels.map((c) => `<th>${esc(c)}</th>`).join('')}</tr>` : '';
      const rows = v.cells.map((r, i) => `<tr>${v.rowLabels ? `<th>${esc(v.rowLabels[i])}</th>` : ''}${r.map((c) => `<td>${esc(c)}</td>`).join('')}</tr>`).join('');
      return `<table class="grid${v.colLabels ? ' labeled' : ''}">${head}${rows}</table>`;
    }
    case 'datatable':
      return `<div style="overflow-x:auto"><table class="data"><thead><tr>${v.headers.map((h) => `<th>${esc(h)}</th>`).join('')}</tr></thead>`
        + `<tbody>${v.rows.map((r) => `<tr>${r.map((c) => `<td>${esc(c)}</td>`).join('')}</tr>`).join('')}</tbody></table></div>`
        + (v.caption ? `<div class="note">${esc(v.caption)}</div>` : '');
    case 'derivation':
      return `<div style="overflow-x:auto"><table class="derivation"><tbody>${v.steps.map((st, i) =>
        (i === 0 ? '' : `<tr class="hint"><td class="eq">≡</td><td class="law">⟨ ${esc(st.law)} ⟩</td></tr>`)
        + `<tr><td></td><td class="expr">${esc(st.expr)}</td></tr>`).join('')}</tbody></table></div>`;
    case 'bool': return boolHTML(v.value);
    case 'world': return worldSVG(v);
    case 'svg': return `<div class="diagram-wrap">${v.svg}</div>`;
    case 'code':
      return `<div class="code-tools"><button type="button" class="code-copy">Copiar</button>`
        + `<button type="button" class="code-save" data-ext="${v.lang === 'smt' ? 'smt2' : 'py'}">Baixar .${v.lang === 'smt' ? 'smt2' : 'py'}</button></div>`
        + `<pre class="code">${esc(v.text)}</pre>`;
    default: return `<pre${v.text.includes('\n') ? '' : ' class="wrap"'}>${esc(v.text)}</pre>`;
  }
}

function renderResults(results, error) {
  const box = $('#results');
  box.classList.remove('stale');
  let html = results.map((r, i) => `
    <div class="result" data-i="${i}">
      <div class="query" title="ir para a linha ${r.line}"><code>» ${esc(r.source.replace(/\s*\n\s*/g, ' '))}</code><span class="line">linha ${r.line}</span></div>
      <div class="value">${viewHTML(r.view)}</div>
    </div>`).join('');
  if (error) {
    html += `<div class="result error-card"><div>${esc(error.message)}</div>
      ${error.line ? `<div class="where" data-start="${error.start}" data-end="${error.end}">linha ${error.line}, coluna ${error.col}</div>` : ''}</div>`;
  }
  if (!html) html = '<div class="empty">Nenhuma consulta. Escreva uma expressão numa linha (por exemplo <code>sat(p ∧ ¬q)</code>) para ver o resultado aqui.</div>';
  box.innerHTML = html;
}

function showError(error) { renderResults(lastResults, error); }

$('#results').addEventListener('click', (e) => {
  const copy = e.target.closest('.code-copy');
  const save = e.target.closest('.code-save');
  if (copy || save) {
    const text = (copy ?? save).closest('.value').querySelector('pre.code').textContent;
    if (copy) {
      navigator.clipboard.writeText(text).then(() => { copy.textContent = 'Copiado'; setTimeout(() => { copy.textContent = 'Copiar'; }, 1500); });
    } else {
      const a = document.createElement('a');
      a.href = URL.createObjectURL(new Blob([text + '\n'], { type: 'text/plain' }));
      a.download = `tarski.${save.dataset.ext}`;
      a.click();
      setTimeout(() => URL.revokeObjectURL(a.href), 1000);
    }
    return;
  }
  const q = e.target.closest('.query');
  if (q) {
    const r = lastResults[Number(q.parentElement.dataset.i)];
    if (r) editor.jumpTo(r.start, r.end);
    return;
  }
  const w = e.target.closest('.where');
  if (w) editor.jumpTo(Number(w.dataset.start), Number(w.dataset.end));
});

// destaca o resultado da linha do cursor
function syncActive() {
  const ta = editor.ta;
  const pos = ta.selectionStart;
  const line = ta.value.slice(0, pos).split('\n').length;
  const col = pos - ta.value.lastIndexOf('\n', pos - 1);
  $('#cursor').textContent = `linha ${line}, coluna ${col}`;
  document.querySelectorAll('.result.active').forEach((el) => el.classList.remove('active'));
  const i = lastResults.findIndex((r) => pos >= r.start && pos <= r.end);
  if (i >= 0) {
    const el = document.querySelector(`.result[data-i="${i}"]`);
    el?.classList.add('active');
    el?.scrollIntoView({ block: 'nearest' });
  }
}
for (const ev of ['keyup', 'click', 'select']) editor.ta.addEventListener(ev, syncActive);

function setStatus(text, isError = false) {
  const s = $('#status');
  s.textContent = text;
  s.classList.toggle('error', isError);
}

function toast(text) {
  const t = document.createElement('div');
  t.className = 'toast';
  t.textContent = text;
  document.body.appendChild(t);
  setTimeout(() => t.remove(), 2200);
}

// ---------- paleta ----------
function buildPalette() {
  const groups = new Map();
  for (const s of [...SYMBOLS, ...EXTRA_PALETTE]) {
    if (!s.group) continue;
    if (!groups.has(s.group)) groups.set(s.group, []);
    groups.get(s.group).push(s);
  }
  const order = ['definição', 'lógica', 'conjuntos', 'relações', 'números'];
  $('#palette').innerHTML = order.filter((g) => groups.has(g)).map((g) => `<div class="palette-group" title="${g}">${
    groups.get(g).map((s) => `<button data-sym="${esc(s.sym)}" title="${esc(s.name)}${s.latex?.length ? ' — \\' + s.latex[0] : ''}">${s.sym}</button>`).join('')
  }</div>`).join('');
  $('#palette').addEventListener('mousedown', (e) => {
    const b = e.target.closest('button[data-sym]');
    if (!b) return;
    e.preventDefault();
    editor.insert(b.dataset.sym);
  });
  $('#palette').hidden = !settings.palette;
}

// ---------- arquivos e links ----------
async function encodeProgram(src) {
  const stream = new Blob([src]).stream().pipeThrough(new CompressionStream('deflate-raw'));
  const bytes = new Uint8Array(await new Response(stream).arrayBuffer());
  let bin = '';
  for (const b of bytes) bin += String.fromCharCode(b);
  return btoa(bin).replace(/\+/g, '-').replace(/\//g, '_').replace(/=+$/, '');
}

async function decodeProgram(code) {
  const bin = atob(code.replace(/-/g, '+').replace(/_/g, '/'));
  const bytes = Uint8Array.from(bin, (c) => c.charCodeAt(0));
  const stream = new Blob([bytes]).stream().pipeThrough(new DecompressionStream('deflate-raw'));
  return new Response(stream).text();
}

async function share() {
  const url = `${location.origin}${location.pathname}#p=${await encodeProgram(editor.value)}`;
  history.replaceState(null, '', url);
  try {
    await navigator.clipboard.writeText(url);
    toast('Link copiado');
  } catch {
    toast('O link está na barra de endereço');
  }
}

function saveFile() {
  const blob = new Blob([editor.value], { type: 'text/plain;charset=utf-8' });
  const a = document.createElement('a');
  a.href = URL.createObjectURL(blob);
  a.download = (settings.fileName || 'programa') + '.tarski';
  a.click();
  URL.revokeObjectURL(a.href);
}

$('#file-input').addEventListener('change', async (e) => {
  const f = e.target.files[0];
  if (!f) return;
  settings.fileName = f.name.replace(/\.[^.]*$/, '');
  saveSettings();
  editor.value = await f.text();
  editor.onChange(editor.value);
  e.target.value = '';
});

async function loadExample(file) {
  const res = await fetch(`exemplos/${file}.tarski`);
  if (!res.ok) { toast(`não consegui abrir o exemplo ${file}`); return; }
  editor.value = await res.text();
  settings.fileName = file;
  saveSettings();
  history.replaceState(null, '', location.pathname);
  editor.onChange(editor.value);
  runNow();
}

// ---------- menus ----------
function closeMenus() {
  document.querySelectorAll('.menu').forEach((m) => { m.hidden = true; });
  document.querySelectorAll('.menu-button').forEach((b) => b.setAttribute('aria-expanded', 'false'));
}

document.querySelectorAll('.menu-root').forEach((root) => {
  const btn = root.querySelector('.menu-button');
  const menu = root.querySelector('.menu');
  if (!menu) return;
  btn.addEventListener('click', (e) => {
    e.stopPropagation();
    const open = menu.hidden;
    closeMenus();
    menu.hidden = !open;
    btn.setAttribute('aria-expanded', String(open));
  });
});
document.addEventListener('click', closeMenus);

$('#examples-menu').innerHTML = EXAMPLES.map((e) => (e.group
  ? `<div class="menu-group">${esc(e.group)}</div>`
  : `<button role="menuitem" data-example="${e.file}">${esc(e.title)}</button>`)).join('');

const ACTIONS = {
  run: () => runNow(),
  new: () => { editor.value = ''; settings.fileName = null; history.replaceState(null, '', location.pathname); editor.onChange(''); },
  open: () => $('#file-input').click(),
  save: () => saveFile(),
  share: () => share(),
  comment: () => editor.toggleComment(),
  help: () => openHelp(),
};

document.addEventListener('click', (e) => {
  const el = e.target.closest('[data-action],[data-setting],[data-example],[data-theme-choice]');
  if (!el) return;
  if (el.dataset.action) ACTIONS[el.dataset.action]?.();
  if (el.dataset.example) loadExample(el.dataset.example);
  if (el.dataset.setting) {
    const k = el.dataset.setting;
    settings[k] = !settings[k];
    saveSettings();
    applySettings();
    if (k === 'autoRun' && settings.autoRun) runNow();
  }
  if (el.dataset.themeChoice) {
    settings.theme = el.dataset.themeChoice;
    saveSettings();
    applySettings();
  }
  closeMenus();
});

function applySettings() {
  editor.autoReplace = settings.autoReplace;
  $('#palette').hidden = !settings.palette;
  document.querySelectorAll('[data-setting]').forEach((b) => b.setAttribute('aria-checked', String(!!settings[b.dataset.setting])));
  document.querySelectorAll('[data-theme-choice]').forEach((b) => b.setAttribute('aria-checked', String(settings.theme === b.dataset.themeChoice)));
  if (settings.theme === 'system') delete document.documentElement.dataset.theme;
  else document.documentElement.dataset.theme = settings.theme;
}

function openHelp() {
  const content = $('#help-content');
  if (!content.innerHTML) content.innerHTML = helpHTML();
  $('#help').showModal();
}

document.addEventListener('keydown', (e) => {
  if (e.key === 'F1') { e.preventDefault(); openHelp(); }
  if ((e.ctrlKey || e.metaKey) && e.key === 'Enter') { e.preventDefault(); runNow(); }
});

// ---------- divisória ----------
const splitter = $('#splitter');
splitter.addEventListener('pointerdown', (e) => {
  splitter.setPointerCapture(e.pointerId);
  const ws = $('#workspace').getBoundingClientRect();
  const move = (ev) => {
    const pct = Math.min(80, Math.max(20, ((ev.clientX - ws.left) / ws.width) * 100));
    document.documentElement.style.setProperty('--editor-width', `${pct}%`);
  };
  const up = () => {
    splitter.removeEventListener('pointermove', move);
    localStorage.setItem(STORE + 'split', getComputedStyle(document.documentElement).getPropertyValue('--editor-width'));
  };
  splitter.addEventListener('pointermove', move);
  splitter.addEventListener('pointerup', up, { once: true });
});
const savedSplit = localStorage.getItem(STORE + 'split');
if (savedSplit) document.documentElement.style.setProperty('--editor-width', savedSplit);

// ---------- início ----------
async function init() {
  buildPalette();
  applySettings();
  startWorker();
  const hash = new URLSearchParams(location.hash.slice(1));
  if (hash.get('p')) {
    try {
      editor.value = await decodeProgram(hash.get('p'));
    } catch {
      toast('O link do programa está corrompido');
    }
  } else if (hash.get('exemplo')) {
    await loadExample(hash.get('exemplo'));
    return;
  } else {
    const saved = localStorage.getItem(STORE + 'source');
    if (saved !== null) editor.value = saved;
    else { await loadExample('proposicional'); return; }
  }
  runNow();
  editor.focus();
}
init();
