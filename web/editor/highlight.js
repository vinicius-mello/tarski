// Tokenizador tolerante para o realce de sintaxe: nunca lança erro e preserva cada
// caractere. Percorre por code points (𝔹 e 𝒫 ocupam dois code units).
const LOGIC = '¬∧∨→↔⊕⊤⊥∀∃⋀⋁≡⊨';
const SETS = '∈∉∪∩∖△×⊆⊂⊇⊃∅⋃⋂𝔹𝒫';
const RELS = '∘⁺⁻¹²³⁰⁴⁵⁶⁷⁸⁹';
const NUMS = '≠≤≥·Σ∏∣=<>+-−*/^';
const DEF = '≔:';
const BRACKETS = '()[]{}|';
const WORD_OPS = new Set(['and', 'or', 'not', 'xor', 'implies', 'iff', 'in', 'forall', 'exists', 'mod', 'div']);
const CONSTANTS = new Set(['true', 'false', 'verdadeiro', 'falso', 'Bool']);

const escapeHtml = (s) => s.replace(/[&<>"]/g, (c) => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;' })[c]);
const isIdentStart = (c) => /[\p{L}_]/u.test(c) && !'Σ∏𝔹𝒫'.includes(c);
const isIdentPart = (c) => /[\p{L}\p{N}_'′₀-₉]/u.test(c) && !'Σ∏⁰¹²³⁴⁵⁶⁷⁸⁹'.includes(c);

export function tokenize(src, builtins) {
  const out = [];
  let i = 0;
  const ch = (j) => { const cp = src.codePointAt(j); return cp === undefined ? '' : String.fromCodePoint(cp); };
  const push = (end, cls) => { out.push([i, end, cls]); i = end; };
  let lineStart = true;
  let declEnd = -1; // nas declarações "a, b : T", fim da lista de incógnitas
  const DECL = /^[ \t]*[\p{L}_][\p{L}\p{N}_'′₀-₉]*([ \t]*,[ \t]*[\p{L}_][\p{L}\p{N}_'′₀-₉]*)*[ \t]*:(?!=)/u;
  const checkDecl = (j) => {
    const m = DECL.exec(src.slice(j, j + 200));
    declEnd = m ? j + m[0].length : -1;
  };
  checkDecl(0);
  while (i < src.length) {
    const c = ch(i);
    if (c === '\n') { push(i + 1, null); lineStart = true; checkDecl(i); continue; }
    if (c === ' ' || c === '\t') { let j = i; while (src[j] === ' ' || src[j] === '\t') j++; push(j, null); continue; }
    const atLineStart = lineStart;
    lineStart = false;
    if (c === '#') { let j = i; while (j < src.length && src[j] !== '\n') j++; push(j, 'tk-comment'); continue; }
    if (c === '"') {
      let j = i + 1;
      while (j < src.length && src[j] !== '"') j++;
      push(Math.min(src.length, j + 1), 'tk-string');
      continue;
    }
    if (c === '\\' && /[A-Za-z]/.test(src[i + 1] ?? '')) {
      let j = i + 1; while (/[A-Za-z]/.test(src[j] ?? '')) j++;
      push(j, 'tk-latex');
      continue;
    }
    if (/[0-9]/.test(c)) {
      let j = i; while (/[0-9]/.test(src[j] ?? '')) j++;
      push(j, 'tk-number');
      continue;
    }
    if (isIdentStart(c)) {
      let j = i + c.length;
      while (j < src.length && isIdentPart(ch(j))) j += ch(j).length;
      const word = src.slice(i, j);
      const rest = src.slice(j, j + 120).split('\n')[0];
      let cls = 'tk-ident';
      if (WORD_OPS.has(word)) cls = 'tk-keyword';
      else if (CONSTANTS.has(word)) cls = 'tk-logic';
      else if (atLineStart && /^\s*(\([^)]*\))?\s*(≔|:=)/.test(rest)) cls = 'tk-def';
      else if (i < declEnd) cls = 'tk-unknown';
      else if (builtins.has(word)) cls = 'tk-builtin';
      push(j, cls);
      continue;
    }
    const three = src.slice(i, i + 3), two = src.slice(i, i + 2);
    if (['<->', '<=>', '..<'].includes(three)) { push(i + 3, three === '..<' ? 'tk-op' : 'tk-logic'); continue; }
    if ([':=', '->', '|=', '<=', '>=', '!=', '..'].includes(two)) {
      push(i + 2, two === ':=' ? 'tk-def' : two === '->' || two === '|=' ? 'tk-logic' : 'tk-op');
      continue;
    }
    let cls = 'tk-op';
    if (LOGIC.includes(c)) cls = 'tk-logic';
    else if (SETS.includes(c)) cls = 'tk-set';
    else if (RELS.includes(c)) cls = 'tk-rel';
    else if (DEF.includes(c)) cls = 'tk-def';
    else if (BRACKETS.includes(c)) cls = 'tk-bracket';
    else if (NUMS.includes(c)) cls = 'tk-op';
    push(i + c.length, cls);
  }
  return out;
}

// Gera o HTML do realce, com os trechos de erro marcados.
export function renderHighlight(src, builtins, errors = []) {
  const tokens = tokenize(src, builtins);
  const cuts = new Set([0, src.length]);
  for (const [s, e] of tokens) { cuts.add(s); cuts.add(e); }
  const ranges = errors
    .filter((e) => e.start != null)
    .map((e) => [e.start, Math.max(e.end ?? e.start + 1, e.start + 1)]);
  for (const [s, e] of ranges) { cuts.add(Math.min(s, src.length)); cuts.add(Math.min(e, src.length)); }
  // nunca cortar no meio de um par substituto
  const points = [...cuts].filter((p) => !(p > 0 && p < src.length && /[\uDC00-\uDFFF]/.test(src[p])))
    .sort((a, b) => a - b);
  let html = '';
  let ti = 0;
  for (let k = 0; k + 1 < points.length; k++) {
    const s = points[k], e = points[k + 1];
    while (ti < tokens.length && tokens[ti][1] <= s) ti++;
    const cls = tokens[ti] && tokens[ti][0] <= s ? tokens[ti][2] : null;
    const err = ranges.some(([a, b]) => s >= a && e <= b);
    const text = escapeHtml(src.slice(s, e));
    const classes = [cls, err ? 'tk-error' : null].filter(Boolean).join(' ');
    html += classes ? `<span class="${classes}">${text}</span>` : text;
  }
  if (ranges.some(([a]) => a >= src.length)) html += '<span class="tk-error"> </span>';
  return html + '\n';
}
