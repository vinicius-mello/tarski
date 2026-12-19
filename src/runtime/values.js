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
  }
}

export class Builtin {
  constructor(name, fn) { this.name = name; this.fn = fn; }
}

// Valor desconhecido num conjunto finito: entradas [valor, literal], com
// "exatamente um literal verdadeiro" garantido pelas restrições das incógnitas.
export class SymEnum {
  constructor(entries) { this.entries = entries; }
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
  constructor(cells) { this.cells = cells; } // matriz de strings
}

export const isSymbolic = (v) =>
  v instanceof Node || v instanceof SymEnum || v instanceof SymSet ||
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
  if (v instanceof SymEnum || v instanceof SymSet) {
    throw new TypeError('um valor desconhecido não pode ser elemento de um conjunto');
  }
  throw new TypeError(`valor sem chave: ${show(v)}`);
}

const rank = (v) =>
  typeof v === 'boolean' ? 0 : typeof v === 'number' ? 1 : typeof v === 'string' ? 2 :
  v instanceof Tuple ? 3 : v instanceof FSet ? 4 : 5;

export function compare(a, b) {
  const ra = rank(a), rb = rank(b);
  if (ra !== rb) return ra - rb;
  if (typeof a === 'number') return a - b;
  if (typeof a === 'boolean') return (b ? 1 : 0) - (a ? 1 : 0); // V antes de F
  if (typeof a === 'string') return a < b ? -1 : a > b ? 1 : 0;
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
    return v.entries.map(([u, x]) => `${u.name} = ${show(x)}`).join(', ');
  }
  if (v instanceof Closure) return `‹função ${v.name ?? 'anônima'}›`;
  if (v instanceof Builtin) return `‹função ${v.name}›`;
  if (v instanceof SymEnum) return '‹valor desconhecido›';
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
  const w = Math.max(1, ...g.cells.flat().map((s) => [...s].length));
  return g.cells.map((row) => row.map((s) => s.padStart(w)).join(' ')).join('\n');
}
