// Valores da linguagem.
//
// Concretos: number (inteiro), boolean, string, Tuple, FSet (conjunto finito),
//            Seq (lista, sem eliminar repetições), FuncTable (função finita), Model.
// Simbólicos: Node (fórmula, ver logic/circuit.js) e SymEnum (valor desconhecido
//            num conjunto finito); FuncTable cujas entradas são simbólicas.
// Outros: Closure, Builtin, Verdict, TruthTable, Grid.
import { Node, formatFormula } from '../logic/circuit.js';

export class Tuple {
  constructor(items) { this.items = items; }
}

// Conjunto finito: chave → valor, com os elementos mantidos em ordem canônica.
export class FSet {
  constructor(map) {
    this.map = map;
    this._sorted = null;
  }
  static from(values) {
    const map = new Map();
    for (const v of values) map.set(key(v), v);
    return new FSet(map);
  }
  get size() { return this.map.size; }
  has(v) { return this.map.has(key(v)); }
  values() {
    if (!this._sorted) this._sorted = [...this.map.values()].sort(compare);
    return this._sorted;
  }
}

// Conjunto das partes, sem enumerar: 𝒫(U) só vira um FSet quando percorrido.
export class PowerSet {
  constructor(base) { this.base = base; this._set = null; }
  get size() { return 2 ** this.base.size; }
  materialize() {
    if (!this._set) {
      if (this.base.size > 20) {
        throw new TypeError(`𝒫 de um conjunto com ${this.base.size} elementos é grande demais para ser percorrido`);
      }
      const elems = this.base.values();
      const out = [];
      for (let m = 0; m < 2 ** elems.length; m++) out.push(FSet.from(elems.filter((_, i) => (m >> i) & 1)));
      this._set = FSet.from(out);
    }
    return this._set;
  }
}

// Conjunto desconhecido: para cada elemento do universo, um literal que diz se ele pertence.
// Elementos fora do universo não pertencem.
export class SymSet {
  constructor(universe, lits) {
    this.universe = universe; // FSet
    this.lits = lits;         // chave → literal (Node ou boolean)
  }
  lit(v) { const l = this.lits.get(key(v)); return l === undefined ? false : l; }
  // pares [elemento, literal], na ordem do universo
  entries() { return this.universe.values().map((e) => [e, this.lits.get(key(e))]); }
}

// Objeto do Mundo de Tarski. Os atributos podem ser desconhecidos (SymEnum).
export class Obj {
  constructor(name, forma, cor, x, y) { Object.assign(this, { name, forma, cor, x, y }); }
}

// Mundo de Tarski: tabuleiro n × n e seus objetos.
export class World {
  constructor(n, objects, { name = null } = {}) {
    this.n = n;
    this.objects = objects;
    this.name = name;
    this.universe = null; // FSet dos objetos, criado sob demanda
  }
}

export class Seq {
  constructor(items) { this.items = items; }
  get size() { return this.items.length; }
}

// Função finita: domínio (FSet) e tabela chave do argumento → valor.
// name só existe nas incógnitas (para exibir); entries simbólicas são Node/SymEnum.
export class FuncTable {
  constructor(domain, table, { name = null, codomain = null } = {}) {
    this.domain = domain;
    this.table = table;
    this.name = name;
    this.codomain = codomain;
  }
}

export class Closure {
  constructor(name, params, body, scope) {
    Object.assign(this, { name, params, body, scope });
    // definição por casos: fib(0) ≔ 0, fib(1) ≔ 1, fib(n) ≔ …  (a primeira que casar vale)
    this.clauses = [{ params, body }];
    this.memo = new Map();
  }
  // o último caso só tem nomes: a definição está completa
  get complete() { return this.clauses.at(-1).params.every((p) => typeof p === 'string'); }
}

export class Builtin {
  constructor(name, fn) { this.name = name; this.fn = fn; }
}

// Valor desconhecido num conjunto finito: entradas [valor, literal], com
// "exatamente um literal verdadeiro" garantido pelas restrições das incógnitas.
export class SymEnum {
  constructor(entries) { this.entries = entries; }
}

// Inteiro desconhecido em binário (complemento de dois, bit menos significativo
// primeiro); lo..hi limita os valores possíveis.
export class SymInt {
  constructor(bits, lo, hi) { this.bits = bits; this.lo = lo; this.hi = hi; }
}

// Diagrama pronto: SVG (para a página) e texto (para a linha de comando).
export class Diagram {
  constructor(kind, svg, text) { this.kind = kind; this.svg = svg; this.text = text; }
}

// Texto de programa (exportação para SMT-LIB2 ou z3py).
export class Code {
  constructor(lang, text) { this.lang = lang; this.text = text; }
}

// Uma valoração das incógnitas: entries = [[incógnita, valor concreto]], raw = id da variável → boolean.
export class Model {
  constructor(entries, raw) { this.entries = entries; this.raw = raw; }
}

// Resposta de uma consulta (sat, válida, ≡, ⊨).
export class Verdict {
  constructor(kind, ok, model = null, extra = {}) {
    Object.assign(this, { kind, ok, model, extra });
  }
}

export class TruthTable {
  constructor(headers, rows, varCount) { Object.assign(this, { headers, rows, varCount }); }
}

export class Grid {
  // matriz de strings, com rótulos opcionais das linhas e colunas
  constructor(cells, rowLabels = null, colLabels = null) { Object.assign(this, { cells, rowLabels, colLabels }); }
}

// Tabela de texto com cabeçalho (passos de algoritmos).
export class Table {
  constructor(headers, rows, caption = null) { Object.assign(this, { headers, rows, caption }); }
}

// Cadeia de equivalências: passos { expr, law }.
// Prova em dedução natural já verificada (proof.js): linhas, veredito e o texto pronto.
export class Proof {
  constructor(lines, ok, summary, text) { Object.assign(this, { lines, ok, summary, text }); }
}

export class Derivation {
  constructor(steps, title) { Object.assign(this, { steps, title }); }
}

export const isSymbolic = (v) =>
  v instanceof Node || v instanceof SymEnum || v instanceof SymSet || v instanceof SymInt ||
  (v instanceof Obj && [v.forma, v.cor, v.x, v.y].some(isSymbolic)) ||
  (v instanceof World && v.objects.some(isSymbolic)) ||
  (v instanceof Tuple && v.items.some(isSymbolic)) ||
  (v instanceof FuncTable && [...v.table.values()].some(isSymbolic));

// ---------- chaves e ordem ----------
export function key(v) {
  switch (typeof v) {
    case 'number': return 'n' + v;
    case 'boolean': return v ? 'b1' : 'b0';
    case 'string': return 's' + JSON.stringify(v);
  }
  if (v instanceof Tuple) return '(' + v.items.map(key).join(',') + ')';
  if (v instanceof FSet) return '{' + v.values().map(key).join(',') + '}';
  if (v instanceof Node) return '#' + v.id;
  if (v instanceof FuncTable) {
    return 'f{' + v.domain.values().map((d) => key(d) + ':' + key(v.table.get(key(d)))).join(',') + '}';
  }
  if (v instanceof Model) return 'm{' + v.entries.map(([u, x]) => u.name + '=' + key(x)).join(',') + '}';
  if (v instanceof PowerSet) return key(v.materialize());
  if (v instanceof Obj) return 'o' + v.name;
  if (v instanceof World) {
    if (isSymbolic(v)) throw new TypeError('um mundo desconhecido não pode ser elemento de um conjunto');
    return 'w' + v.n + '[' + v.objects.map((o) => [o.name, o.forma, o.cor, o.x, o.y].join(':')).join(',') + ']';
  }
  if (v instanceof SymEnum || v instanceof SymSet) {
    throw new TypeError('um valor desconhecido não pode ser elemento de um conjunto');
  }
  throw new TypeError(`valor sem chave: ${show(v)}`);
}

const rank = (v) =>
  typeof v === 'boolean' ? 0 : typeof v === 'number' ? 1 : typeof v === 'string' ? 2 :
  v instanceof Obj ? 3 : v instanceof Tuple ? 4 : v instanceof FSet ? 5 : 6;

export function compare(a, b) {
  const ra = rank(a), rb = rank(b);
  if (ra !== rb) return ra - rb;
  if (typeof a === 'number') return a - b;
  if (typeof a === 'boolean') return (b ? 1 : 0) - (a ? 1 : 0); // V antes de F
  if (typeof a === 'string') return a < b ? -1 : a > b ? 1 : 0;
  if (a instanceof Obj) return a.name < b.name ? -1 : a.name > b.name ? 1 : 0;
  if (a instanceof Tuple) {
    for (let i = 0; i < Math.min(a.items.length, b.items.length); i++) {
      const c = compare(a.items[i], b.items[i]);
      if (c) return c;
    }
    return a.items.length - b.items.length;
  }
  if (a instanceof FSet) {
    if (a.size !== b.size) return a.size - b.size;
    const va = a.values(), vb = b.values();
    for (let i = 0; i < va.length; i++) {
      const c = compare(va[i], vb[i]);
      if (c) return c;
    }
    return 0;
  }
  const ka = key(a), kb = key(b);
  return ka < kb ? -1 : ka > kb ? 1 : 0;
}

// ---------- exibição ----------
export const showBool = (b) => (b ? 'V' : 'F');

export function showArgs(k) {
  return k instanceof Tuple ? k.items.map(show).join(', ') : show(k);
}

export function show(v) {
  if (typeof v === 'boolean') return showBool(v);
  if (typeof v === 'number') return v < 0 ? '−' + -v : String(v);
  if (typeof v === 'string') return JSON.stringify(v);
  if (v instanceof Node) return formatFormula(v);
  if (v instanceof Tuple) return '(' + v.items.map(show).join(', ') + ')';
  if (v instanceof FSet) return v.size === 0 ? '∅' : '{' + v.values().map(show).join(', ') + '}';
  if (v instanceof Seq) {
    if (v.ofModels && v.items.length === 0) return 'nenhum modelo';
    if (v.items.length && v.items.every((m) => m instanceof Model)) {
      const w = String(v.items.length).length;
      return v.items.map((m, i) => `${String(i + 1).padStart(w)}. ${show(m)}`).join('\n');
    }
    return '[' + v.items.map(show).join(', ') + ']';
  }
  if (v instanceof FuncTable) {
    if (isSymbolic(v)) return `‹função desconhecida${v.name ? ' ' + v.name : ''}›`;
    return '{' + v.domain.values().map((d) => `${showArgs(d)} ↦ ${show(v.table.get(key(d)))}`).join(', ') + '}';
  }
  if (v instanceof Model) {
    if (v.entries.length === 0) return '(nenhuma incógnita)';
    const parts = v.entries.map(([u, x]) => [u.name, show(x)]);
    if (parts.every(([, t]) => !t.includes('\n'))) return parts.map(([n, t]) => `${n} = ${t}`).join(', ');
    return '\n' + parts.map(([n, t]) => `${n} =\n${t.split('\n').map((l) => '  ' + l).join('\n')}`).join('\n');
  }
  if (v instanceof Closure) return `‹função ${v.name ?? 'anônima'}›`;
  if (v instanceof Builtin) return `‹função ${v.name}›`;
  if (v instanceof Obj) return v.name;
  if (v instanceof World) return showWorld(v);
  if (v instanceof Diagram) return v.text;
  if (v instanceof Code) return v.text;
  if (v instanceof Table) return showTextTable(v);
  if (v instanceof Derivation) return showDerivation(v);
  if (v instanceof Proof) return v.text;
  if (v instanceof SymEnum) return '‹valor desconhecido›';
  if (v instanceof SymInt) return `‹inteiro desconhecido em ${v.lo}..${v.hi}›`;
  if (v instanceof SymSet) return '‹conjunto desconhecido›';
  if (v instanceof PowerSet) return v.base.size <= 4 ? show(v.materialize()) : `𝒫(${show(v.base)})`;
  if (v instanceof Verdict) return showVerdict(v);
  if (v instanceof TruthTable) return showTable(v);
  if (v instanceof Grid) return showGrid(v);
  return String(v);
}

function showVerdict(v) {
  const cx = v.model ? show(v.model) : '';
  switch (v.kind) {
    case 'sat':
      return v.ok ? `satisfatível: ${cx}` : 'insatisfatível';
    case 'valid':
      return v.ok ? 'válida' : `não é válida — contraexemplo: ${cx}`;
    case 'equiv':
      return v.ok ? 'equivalentes'
        : `não são equivalentes — contraexemplo: ${cx} (a primeira fica ${showBool(v.extra.left)}, a segunda ${showBool(v.extra.right)})`;
    case 'entails':
      return v.ok ? 'é consequência lógica'
        : `não é consequência lógica — contraexemplo: ${cx} (premissas V, conclusão F)`;
    case 'world':
    case 'truth': {
      const w = v.extra.witness;
      const tail = w ? ` — ${v.extra.witnessTitle}: ${w.map(([n, x]) => `${n} = ${x}`).join(', ')}` : '';
      return (v.ok ? 'verdadeira' : 'falsa') + tail;
    }
    default:
      return v.ok ? 'sim' : 'não';
  }
}

function showTable(t) {
  const widths = t.headers.map((h) => [...h].length);
  const center = (s, w) => {
    const pad = w - [...s].length;
    const l = Math.floor(pad / 2);
    return ' '.repeat(l) + s + ' '.repeat(pad - l);
  };
  const line = (cells) => cells.map((c, i) => center(c, widths[i]))
    .map((c, i) => (i === t.varCount && i > 0 ? '│ ' + c : c)).join('  ');
  const sep = widths.map((w, i) => (i === t.varCount && i > 0 ? '┼─' : '') + '─'.repeat(w)).join('──');
  return [line(t.headers), sep, ...t.rows.map((r) => line(r.map(showBool)))].join('\n');
}

function showGrid(g) {
  const len = (s) => [...s].length;
  const w = Math.max(1, ...g.cells.flat().map(len), ...(g.colLabels ?? []).map(len));
  const lw = g.rowLabels ? Math.max(...g.rowLabels.map(len)) : 0;
  const left = (i) => (g.rowLabels ? ' '.repeat(lw - len(g.rowLabels[i])) + g.rowLabels[i] + ' │ ' : '');
  const lines = g.cells.map((row, i) => left(i) + row.map((s) => ' '.repeat(w - len(s)) + s).join(' '));
  if (g.colLabels) {
    const head = (g.rowLabels ? ' '.repeat(lw) + '   ' : '') + g.colLabels.map((s) => ' '.repeat(w - len(s)) + s).join(' ');
    lines.unshift(head, (g.rowLabels ? '─'.repeat(lw) + '─┼─' : '') + '─'.repeat(g.colLabels.length * (w + 1) - 1));
  }
  return lines.join('\n');
}

// ---------- mundos em texto ----------
const SHAPE_GLYPH = { quad: '■', tri: '▲', circ: '●' };
const SHAPE_NAME = { quad: 'quadrado', tri: 'triângulo', circ: 'círculo' };

export function showWorld(w) {
  if (isSymbolic(w)) return `‹mundo desconhecido ${w.n}×${w.n} com ${w.objects.length} objetos›`;
  const cellW = Math.max(3, ...w.objects.map((o) => o.name.length + 2));
  const lines = [];
  for (let y = w.n; y >= 1; y--) {
    let row = `${String(y).padStart(2)} │`;
    for (let x = 1; x <= w.n; x++) {
      const o = w.objects.find((ob) => ob.x === x && ob.y === y);
      row += (o ? `${SHAPE_GLYPH[o.forma]}${o.name}` : '·').padEnd(cellW);
    }
    lines.push(row.trimEnd());
  }
  lines.push('   └' + '─'.repeat(cellW * w.n));
  lines.push('    ' + Array.from({ length: w.n }, (_, i) => String(i + 1).padEnd(cellW)).join('').trimEnd());
  for (const o of w.objects) lines.push(`${o.name}: ${SHAPE_NAME[o.forma]} ${o.cor} (${o.x}, ${o.y})`);
  return lines.join('\n');
}

// ---------- tabelas e derivações em texto ----------
const pad = (s, n) => s + ' '.repeat(Math.max(0, n - [...s].length));

function showTextTable(t) {
  const w = t.headers.map((h, i) => Math.max([...h].length, ...t.rows.map((r) => [...r[i]].length)));
  const line = (r) => r.map((c, i) => pad(c, w[i])).join(' │ ').trimEnd();
  const out = [line(t.headers), w.map((n) => '─'.repeat(n)).join('─┼─'), ...t.rows.map(line)];
  if (t.caption) out.push(t.caption);
  return out.join('\n');
}

function showDerivation(d) {
  const w = Math.max(...d.steps.map((s) => [...s.expr].length));
  return d.steps.map((s, i) => `${i === 0 ? ' ' : '≡'} ${s.law ? pad(s.expr, w) + '   (' + s.law + ')' : s.expr}`).join('\n');
}
