// Diagramas: Venn, Hasse, grafo de relação e diagrama de setas.
//
// Cada função devolve um Diagram com o SVG pronto (string) e um texto equivalente
// para a linha de comando. As cores vêm de classes CSS (dg-*), então seguem o tema.
import { LangError } from '../lang/errors.js';
import { FSet, Tuple, FuncTable, Diagram, show, key, isSymbolic } from './values.js';

let uid = 0;
const esc = (s) => String(s).replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;').replace(/"/g, '&quot;');
const r1 = (x) => Math.round(x * 10) / 10;
const textW = (s) => [...String(s)].length * 7.6 + 10; // largura aproximada (13 px, monoespaçada)

function svg(w, h, body, label) {
  return `<svg class="diagram" width="${r1(w)}" height="${r1(h)}" viewBox="0 0 ${r1(w)} ${r1(h)}" role="img" aria-label="${esc(label)}">${body}</svg>`;
}

function arrowMarker(id) {
  return `<defs><marker id="${id}" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto-start-reverse"><path d="M0,0 L10,5 L0,10 z" class="dg-arrowhead"/></marker></defs>`;
}

// rótulo dentro de uma pílula
function pill(x, y, text, cls = '') {
  const w = Math.max(22, textW(text));
  return `<g class="dg-node ${cls}"><rect x="${r1(x - w / 2)}" y="${r1(y - 11)}" width="${r1(w)}" height="22" rx="11"/><text x="${r1(x)}" y="${r1(y + 4.5)}">${esc(text)}</text></g>`;
}

const pairsOf = (R, what) => {
  if (isSymbolic(R)) throw new LangError(`${what}: a relação ainda tem incógnitas; use um modelo, por exemplo ${what}(m[R])`);
  if (!(R instanceof FSet)) throw new LangError(`${what} espera uma relação (conjunto de pares) conhecida, não ${show(R)}`);
  return R.values().map((p) => {
    if (!(p instanceof Tuple) || p.items.length !== 2) throw new LangError(`${what}: ${show(p)} não é um par`);
    return p.items;
  });
};

const fieldOf = (pairs) => FSet.from(pairs.flat());

// ---------- Hasse ----------
export function hasse(R, A) {
  const pairs = pairsOf(R, 'hasse');
  const S = A ?? fieldOf(pairs);
  if (!(S instanceof FSet)) throw new LangError(`hasse: o segundo argumento deve ser um conjunto, não ${show(S)}`);
  const elems = S.values();
  if (elems.length > 60) throw new LangError(`hasse: ${elems.length} elementos são demais para desenhar (limite 60)`);
  const idx = new Map(elems.map((e, i) => [key(e), i]));
  const n = elems.length;
  const le = Array.from({ length: n }, () => new Uint8Array(n));
  for (const [a, b] of pairs) {
    const i = idx.get(key(a)), j = idx.get(key(b));
    if (i === undefined || j === undefined) throw new LangError(`hasse: o par (${show(a)}, ${show(b)}) sai do conjunto`);
    le[i][j] = 1;
  }
  // ordem parcial? (reflexividade é presumida: o diagrama não a mostra)
  for (let i = 0; i < n; i++) {
    for (let j = 0; j < n; j++) {
      if (i !== j && le[i][j] && le[j][i]) {
        throw new LangError(`hasse: não é uma ordem parcial — ${show(elems[i])} e ${show(elems[j])} se relacionam nos dois sentidos`);
      }
      if (!le[i][j]) continue;
      for (let k = 0; k < n; k++) {
        if (le[j][k] && !le[i][k] && i !== k) {
          throw new LangError(`hasse: não é transitiva — falta (${show(elems[i])}, ${show(elems[k])})`);
        }
      }
    }
  }
  // coberturas: a ⋖ b se a < b e não há c com a < c < b
  const covers = [];
  for (let i = 0; i < n; i++) {
    for (let j = 0; j < n; j++) {
      if (i === j || !le[i][j]) continue;
      let direct = true;
      for (let k = 0; k < n && direct; k++) if (k !== i && k !== j && le[i][k] && le[k][j]) direct = false;
      if (direct) covers.push([i, j]);
    }
  }
  // nível = maior cadeia abaixo
  const level = new Array(n).fill(-1);
  const below = Array.from({ length: n }, () => []);
  const above = Array.from({ length: n }, () => []);
  for (const [i, j] of covers) { below[j].push(i); above[i].push(j); }
  const lv = (j) => {
    if (level[j] >= 0) return level[j];
    level[j] = 0;
    level[j] = below[j].length ? 1 + Math.max(...below[j].map(lv)) : 0;
    return level[j];
  };
  for (let j = 0; j < n; j++) lv(j);
  const H = Math.max(0, ...level);
  const rows = Array.from({ length: H + 1 }, () => []);
  for (let j = 0; j < n; j++) rows[level[j]].push(j);
  // ordem em cada nível: baricentro dos vizinhos, algumas passadas
  const pos = new Array(n).fill(0);
  const setPos = () => rows.forEach((row) => row.forEach((v, i) => { pos[v] = i - (row.length - 1) / 2; }));
  setPos();
  const bary = (v, nb) => (nb[v].length ? nb[v].reduce((s, u) => s + pos[u], 0) / nb[v].length : pos[v]);
  for (let pass = 0; pass < 6; pass++) {
    const order = pass % 2 === 0 ? rows.slice(1) : rows.slice(0, -1).reverse();
    for (const row of order) {
      const nb = pass % 2 === 0 ? below : above;
      row.sort((a, b) => bary(a, nb) - bary(b, nb));
      row.forEach((v, i) => { pos[v] = i - (row.length - 1) / 2; });
    }
  }
  // trocas entre vizinhos enquanto diminuírem os cruzamentos
  const crossings = () => {
    let c = 0;
    for (let a = 0; a < covers.length; a++) {
      for (let b = a + 1; b < covers.length; b++) {
        const [i1, j1] = covers[a], [i2, j2] = covers[b];
        if (level[i1] !== level[i2] || level[j1] !== level[j2]) continue;
        if ((pos[i1] - pos[i2]) * (pos[j1] - pos[j2]) < 0) c++;
      }
    }
    return c;
  };
  for (let improved = true, guard = 0; improved && guard < 50; guard++) {
    improved = false;
    for (const row of rows) {
      for (let i = 0; i + 1 < row.length; i++) {
        const before = crossings();
        [row[i], row[i + 1]] = [row[i + 1], row[i]];
        row.forEach((v, t) => { pos[v] = t - (row.length - 1) / 2; });
        if (crossings() < before) { improved = true; continue; }
        [row[i], row[i + 1]] = [row[i + 1], row[i]];
        row.forEach((v, t) => { pos[v] = t - (row.length - 1) / 2; });
      }
    }
  }
  const labels = elems.map(show);
  const colW = Math.max(46, ...labels.map(textW)) + 14;
  const rowH = 70;
  const maxRow = Math.max(...rows.map((r) => r.length));
  const W = Math.max(120, maxRow * colW + 20), Hh = (H + 1) * rowH + 10;
  const X = (v) => W / 2 + pos[v] * colW;
  const Y = (v) => Hh - 25 - level[v] * rowH;
  let body = '';
  for (const [i, j] of covers) body += `<line class="dg-edge" x1="${r1(X(i))}" y1="${r1(Y(i))}" x2="${r1(X(j))}" y2="${r1(Y(j))}"/>`;
  for (let v = 0; v < n; v++) body += pill(X(v), Y(v), labels[v]);
  const text = covers.length
    ? 'coberturas: ' + covers.map(([i, j]) => `${labels[i]} ⋖ ${labels[j]}`).join(', ')
    : 'sem coberturas (anticadeia)';
  return new Diagram('hasse', svg(W, Hh, body, 'diagrama de Hasse'), `diagrama de Hasse — ${text}`);
}

// ---------- grafo de uma relação ----------
export function graph(R, A) {
  const pairs = pairsOf(R, 'grafo');
  const S = A ?? fieldOf(pairs);
  if (!(S instanceof FSet)) throw new LangError(`grafo: o segundo argumento deve ser um conjunto, não ${show(S)}`);
  const elems = S.values();
  const n = elems.length;
  if (n > 40) throw new LangError(`grafo: ${n} vértices são demais para desenhar (limite 40)`);
  const idx = new Map(elems.map((e, i) => [key(e), i]));
  const labels = elems.map(show);
  const nodeR = Math.max(14, ...labels.map((l) => textW(l) / 2));
  const radius = n <= 1 ? 0 : Math.max(70, (n * (2 * nodeR + 22)) / (2 * Math.PI));
  const pad = nodeR + 34;
  const W = 2 * (radius + pad), Hh = W;
  const cx = W / 2, cy = Hh / 2;
  const P = elems.map((_, i) => {
    const t = -Math.PI / 2 + (2 * Math.PI * i) / Math.max(1, n);
    return [cx + radius * Math.cos(t), cy + radius * Math.sin(t), t];
  });
  const set = new Set(pairs.map(([a, b]) => `${idx.get(key(a))},${idx.get(key(b))}`));
  const id = `dgm${++uid}`;
  let body = arrowMarker(id);
  for (const [a, b] of pairs) {
    const i = idx.get(key(a)), j = idx.get(key(b));
    if (i === undefined || j === undefined) throw new LangError(`grafo: o par (${show(a)}, ${show(b)}) sai do conjunto`);
    const [x1, y1, t] = P[i], [x2, y2] = P[j];
    if (i === j) {
      // laço para fora do círculo
      const ox = Math.cos(t), oy = Math.sin(t);
      const bx = x1 + ox * nodeR, by = y1 + oy * nodeR;
      const px = -oy, py = ox;
      const s = 0.55 * nodeR;
      const c1x = bx + ox * 34 + px * 22, c1y = by + oy * 34 + py * 22;
      const c2x = bx + ox * 34 - px * 22, c2y = by + oy * 34 - py * 22;
      body += `<path class="dg-edge" marker-end="url(#${id})" fill="none" d="M${r1(bx + px * s)},${r1(by + py * s)} C${r1(c1x)},${r1(c1y)} ${r1(c2x)},${r1(c2y)} ${r1(bx - px * s)},${r1(by - py * s)}"/>`;
      continue;
    }
    const dx = x2 - x1, dy = y2 - y1, d = Math.hypot(dx, dy);
    const ux = dx / d, uy = dy / d;
    const both = set.has(`${j},${i}`);
    const bend = both ? 18 : 0;
    const sx = x1 + ux * nodeR, sy = y1 + uy * nodeR, ex = x2 - ux * (nodeR + 2), ey = y2 - uy * (nodeR + 2);
    const mx = (sx + ex) / 2 - uy * bend, my = (sy + ey) / 2 + ux * bend;
    body += `<path class="dg-edge" marker-end="url(#${id})" fill="none" d="M${r1(sx)},${r1(sy)} Q${r1(mx)},${r1(my)} ${r1(ex)},${r1(ey)}"/>`;
  }
  for (let v = 0; v < n; v++) {
    body += `<g class="dg-node"><circle cx="${r1(P[v][0])}" cy="${r1(P[v][1])}" r="${r1(nodeR)}"/><text x="${r1(P[v][0])}" y="${r1(P[v][1] + 4.5)}">${esc(labels[v])}</text></g>`;
  }
  return new Diagram('graph', svg(W, Hh, body, 'grafo da relação'),
    `grafo com ${n} vértices e ${pairs.length} arestas`);
}

// ---------- diagrama de setas ----------
export function arrows(R, A, B, { title = null } = {}) {
  let pairs;
  if (R instanceof FuncTable) {
    if (isSymbolic(R)) {
      throw new LangError('setas: a função ainda tem incógnitas; use um modelo, por exemplo setas(m[f])');
    }
    A = A ?? R.domain;
    pairs = R.domain.values().map((d) => [d, R.table.get(key(d))]);
    B = B ?? R.codomain ?? FSet.from(pairs.map(([, b]) => b));
  } else {
    pairs = pairsOf(R, 'setas');
    A = A ?? FSet.from(pairs.map(([a]) => a));
    B = B ?? FSet.from(pairs.map(([, b]) => b));
  }
  if (!(A instanceof FSet) || !(B instanceof FSet)) throw new LangError('setas: domínio e contradomínio devem ser conjuntos conhecidos');
  const as = A.values(), bs = B.values();
  if (as.length > 30 || bs.length > 30) throw new LangError('setas: no máximo 30 elementos de cada lado');
  const la = as.map(show), lb = bs.map(show);
  const wa = Math.max(40, ...la.map(textW)), wb = Math.max(40, ...lb.map(textW));
  const rowH = 30, gap = 150;
  const rows = Math.max(as.length, bs.length);
  const Hh = rows * rowH + 50;
  const xa = 20 + wa / 2 + 12, xb = xa + wa / 2 + gap + wb / 2;
  const W = xb + wb / 2 + 32;
  const ya = (i) => 35 + (Hh - 50 - as.length * rowH) / 2 + (i + 0.5) * rowH - 10;
  const yb = (i) => 35 + (Hh - 50 - bs.length * rowH) / 2 + (i + 0.5) * rowH - 10;
  const id = `dgm${++uid}`;
  let body = arrowMarker(id);
  body += `<ellipse class="dg-set" cx="${r1(xa)}" cy="${r1(Hh / 2 + 5)}" rx="${r1(wa / 2 + 14)}" ry="${r1((Hh - 30) / 2)}"/>`;
  body += `<ellipse class="dg-set" cx="${r1(xb)}" cy="${r1(Hh / 2 + 5)}" rx="${r1(wb / 2 + 14)}" ry="${r1((Hh - 30) / 2)}"/>`;
  const ia = new Map(as.map((e, i) => [key(e), i])), ib = new Map(bs.map((e, i) => [key(e), i]));
  for (const [a, b] of pairs) {
    const i = ia.get(key(a)), j = ib.get(key(b));
    if (i === undefined || j === undefined) throw new LangError(`setas: o par (${show(a)}, ${show(b)}) sai dos conjuntos`);
    body += `<line class="dg-edge" marker-end="url(#${id})" x1="${r1(xa + wa / 2 - 2)}" y1="${r1(ya(i))}" x2="${r1(xb - wb / 2 - 4)}" y2="${r1(yb(j))}"/>`;
  }
  as.forEach((e, i) => { body += `<text class="dg-elem" x="${r1(xa)}" y="${r1(ya(i) + 4.5)}">${esc(la[i])}</text>`; });
  bs.forEach((e, i) => { body += `<text class="dg-elem" x="${r1(xb)}" y="${r1(yb(i) + 4.5)}">${esc(lb[i])}</text>`; });
  return new Diagram('arrows', svg(W, Hh, body, title ?? 'diagrama de setas'),
    pairs.map(([a, b]) => `${show(a)} ↦ ${show(b)}`).join(', '));
}

// ---------- Venn ----------
// Regiões numeradas por máscara de bits: bit i ligado ⇔ dentro do conjunto i.
const VENN = {
  1: { W: 260, H: 170, circles: [[130, 88, 62]], labels: [[130, 18]] },
  2: { W: 320, H: 190, circles: [[125, 98, 68], [195, 98, 68]], labels: [[85, 22], [235, 22]] },
  3: { W: 320, H: 290, circles: [[125, 112, 72], [195, 112, 72], [160, 172, 72]], labels: [[60, 30], [260, 30], [160, 280]] },
};
// pontos de referência para pôr elementos em cada região
const ANCHORS = {
  1: { 0: [30, 30], 1: [130, 88] },
  2: { 0: [30, 30], 1: [95, 98], 2: [225, 98], 3: [160, 98] },
  3: { 0: [28, 30], 1: [95, 90], 2: [225, 90], 4: [160, 210], 3: [160, 82], 5: [120, 160], 6: [200, 160], 7: [160, 135] },
};

function vennFrame(k, names, id) {
  const { W, H, circles, labels } = VENN[k];
  let defs = '<defs>';
  circles.forEach(([x, y, r], i) => { defs += `<clipPath id="${id}c${i}"><circle cx="${x}" cy="${y}" r="${r}"/></clipPath>`; });
  defs += '</defs>';
  const outline = `<rect class="dg-universe" x="4" y="4" width="${W - 8}" height="${H - 8}" rx="6"/>`;
  const rings = circles.map(([x, y, r]) => `<circle class="dg-ring" cx="${x}" cy="${y}" r="${r}"/>`).join('');
  const texts = labels.map(([x, y], i) => `<text class="dg-setname" x="${x}" y="${y}">${esc(names[i])}</text>`).join('');
  return { W, H, defs, outline, rings, texts };
}

// região de máscara m: dentro dos conjuntos de m, fora dos outros
function region(k, m, id) {
  const { W, H, circles } = VENN[k];
  const excluded = circles.map((c, i) => [c, i]).filter(([, i]) => !(m >> i & 1));
  let shape = `<rect x="4" y="4" width="${W - 8}" height="${H - 8}" class="dg-shade"/>`;
  if (excluded.length) {
    const mid = `${id}m${m}`;
    const mask = `<mask id="${mid}"><rect x="0" y="0" width="${W}" height="${H}" fill="white"/>${excluded.map(([[x, y, r]]) => `<circle cx="${x}" cy="${y}" r="${r}" fill="black"/>`).join('')}</mask>`;
    shape = `${mask}<g mask="url(#${mid})">${shape}</g>`;
  }
  for (let i = 0; i < k; i++) if (m >> i & 1) shape = `<g clip-path="url(#${id}c${i})">${shape}</g>`;
  return shape;
}

const regionName = (k, m, names) => {
  const parts = [];
  for (let i = 0; i < k; i++) parts.push((m >> i & 1) ? names[i] : `${names[i]}ᶜ`);
  return parts.join(' ∩ ');
};

// Sombreamento: shaded = máscaras das regiões dentro da expressão.
export function vennShade(names, shaded, title) {
  const k = names.length;
  if (k < 1 || k > 3) throw new LangError('venn: a expressão deve usar de 1 a 3 conjuntos');
  const id = `dgv${++uid}`;
  const f = vennFrame(k, names, id);
  const regions = [...shaded].sort((a, b) => a - b);
  const body = f.defs + f.outline + regions.map((m) => region(k, m, id)).join('') + f.rings + f.texts;
  const text = regions.length
    ? `regiões: ${regions.map((m) => (m === 0 ? `fora de ${names.join(', ')}` : regionName(k, m, names))).join(' ∪ ')}`
    : 'nenhuma região (conjunto vazio)';
  return new Diagram('venn', svg(f.W, f.H, body, `diagrama de Venn de ${title}`), `Venn de ${title} — ${text}`);
}

// Elementos: cada elemento vai para a região dos conjuntos a que pertence.
export function vennElements(names, sets, universe = null) {
  const k = sets.length;
  if (k < 1 || k > 3) throw new LangError('venn espera de 1 a 3 conjuntos');
  const all = universe ?? sets.reduce((acc, S) => FSet.from([...acc.values(), ...S.values()]), FSet.from([]));
  const byRegion = new Map();
  for (const e of all.values()) {
    let m = 0;
    sets.forEach((S, i) => { if (S.has(e)) m |= 1 << i; });
    if (!byRegion.has(m)) byRegion.set(m, []);
    byRegion.get(m).push(show(e));
  }
  for (const [m, list] of byRegion) {
    if (list.length > (m === 0 ? 8 : 9)) throw new LangError(`venn: elementos demais numa região (${list.length}); o limite é 9`);
  }
  const id = `dgv${++uid}`;
  const f = vennFrame(k, names, id);
  let body = f.defs + f.outline + f.rings + f.texts;
  for (const [m, list] of byRegion) {
    const [ax, ay] = ANCHORS[k][m];
    const cols = m === 0 ? 1 : Math.min(3, Math.ceil(Math.sqrt(list.length)));
    const cw = Math.max(18, ...list.map((l) => textW(l) - 4));
    list.forEach((l, i) => {
      const c = i % cols, r = Math.floor(i / cols);
      const nrows = Math.ceil(list.length / cols);
      const x = m === 0 ? ax : ax + (c - (Math.min(cols, list.length) - 1) / 2) * cw;
      const y = m === 0 ? ay + r * 16 : ay + (r - (nrows - 1) / 2) * 16 + 4;
      body += `<text class="dg-elem" x="${r1(x)}" y="${r1(y)}">${esc(l)}</text>`;
    });
  }
  const text = [...byRegion].sort((a, b) => a[0] - b[0])
    .map(([m, l]) => `${m === 0 ? 'fora' : regionName(k, m, names)}: ${l.join(', ')}`).join('; ');
  return new Diagram('venn', svg(f.W, f.H, body, 'diagrama de Venn'), `Venn — ${text}`);
}

// ---------- árvore do DPLL ----------
const vf = (b) => (b ? 'V' : 'F');
const lit = ([n, v]) => (v ? n : `¬${n}`);
const clauseStr = (c) => (c.length === 0 ? '□' : c.length === 1 ? lit(c[0]) : `(${c.map(lit).join(' ∨ ')})`);

export function dpllTree({ clauses, root }) {
  const lines = (n) => {
    const out = n.units.map(([x, v, i]) => `${x} = ${vf(v)}  (C${i + 1})`);
    if (n.status === 'conflict') out.push(`✗ C${n.conflict + 1} falsa`);
    else if (n.status === 'sat' && n.children.length === 0) out.push('✓ modelo');
    if (out.length === 0) out.push(n.decision ? 'sem propagação' : 'início');
    return out;
  };
  // texto
  const text = ['cláusulas: ' + clauses.map((c, i) => `C${i + 1} = ${clauseStr(c)}`).join(', ')];
  const walk = (n, depth) => {
    const head = n.decision ? `${n.decision[0]} = ${vf(n.decision[1])}: ` : '';
    text.push('  '.repeat(depth) + head + lines(n).join(', '));
    n.children.forEach((c) => walk(c, depth + 1));
  };
  walk(root, 0);
  text.push(root.status === 'sat' ? 'satisfatível' : 'insatisfatível: todos os ramos terminam em conflito');
  // posições: folhas em sequência, pais no meio dos filhos
  const all = [];
  let leaf = 0, depthMax = 0;
  const place = (n, d) => {
    n.depth = d; depthMax = Math.max(depthMax, d);
    n.lines = lines(n);
    n.w = Math.max(...n.lines.map(textW)) + 8;
    all.push(n);
    if (n.children.length === 0) n.slot = leaf++;
    else { n.children.forEach((c) => place(c, d + 1)); n.slot = (n.children[0].slot + n.children[n.children.length - 1].slot) / 2; }
  };
  place(root, 0);
  const slotW = Math.max(...all.map((n) => n.w)) + 18;
  const maxLines = Math.max(...all.map((n) => n.lines.length));
  const boxH = (n) => n.lines.length * 17 + 8;
  const rowH = maxLines * 17 + 62;
  const clauseLines = [];
  let cur = '';
  clauses.forEach((c, i) => {
    const s = `C${i + 1} = ${clauseStr(c)}`;
    if (cur && textW(cur + ', ' + s) > Math.max(420, leaf * slotW)) { clauseLines.push(cur + ','); cur = s; } else cur = cur ? cur + ', ' + s : s;
  });
  if (cur) clauseLines.push(cur);
  const top = clauseLines.length * 18 + 22;
  const W = Math.max(leaf * slotW + 20, ...clauseLines.map(textW).map((x) => x + 20));
  const Hh = top + (depthMax + 1) * rowH;
  const off = (W - leaf * slotW) / 2;
  const X = (n) => off + (n.slot + 0.5) * slotW;
  const Y = (n) => top + n.depth * rowH + 6;
  let body = clauseLines.map((l, i) => `<text class="dg-clauses" x="10" y="${18 + i * 18}">${esc(l)}</text>`).join('');
  for (const n of all) {
    for (const c of n.children) {
      const x1 = X(n), y1 = Y(n) + boxH(n), x2 = X(c), y2 = Y(c);
      body += `<line class="dg-edge" x1="${r1(x1)}" y1="${r1(y1)}" x2="${r1(x2)}" y2="${r1(y2)}"/>`;
      const label = `${c.decision[0]} = ${vf(c.decision[1])}`;
      const lw = textW(label);
      const mx = (x1 + x2) / 2, my = (y1 + y2) / 2;
      body += `<g class="dg-decision"><rect x="${r1(mx - lw / 2)}" y="${r1(my - 10)}" width="${r1(lw)}" height="20" rx="4"/><text x="${r1(mx)}" y="${r1(my + 4.5)}">${esc(label)}</text></g>`;
    }
  }
  for (const n of all) {
    const cls = n.status === 'conflict' ? 'dg-bad' : n.status === 'sat' && n.children.length === 0 ? 'dg-good' : '';
    const x = X(n), y = Y(n);
    body += `<g class="dg-node ${cls}"><rect x="${r1(x - n.w / 2)}" y="${r1(y)}" width="${r1(n.w)}" height="${boxH(n)}" rx="6"/>`;
    n.lines.forEach((l, i) => { body += `<text x="${r1(x)}" y="${r1(y + 17 + i * 17)}">${esc(l)}</text>`; });
    body += '</g>';
  }
  return new Diagram('dpll', svg(W, Hh, body, 'árvore do DPLL'), text.join('\n'));
}
