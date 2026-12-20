// Consultas: satisfatibilidade, validade, equivalência, consequência, modelos,
// tabela-verdade e formas normais canônicas.
import { LangError } from '../lang/errors.js';
import {
  Node, mkNot, mkAnd, mkOr, mkIff, support, subformulas, evaluate, formatFormula,
} from '../logic/circuit.js';
import { Encoder } from '../logic/cnf.js';
import { FSet, Seq, Model, Verdict, TruthTable, show, compare } from './values.js';

const DEFAULT_LIMIT = 100_000;
const MAX_TABLE_VARS = 12;

// Converte o argumento de uma consulta numa fórmula: valor lógico, ou conjunto/lista
// de fórmulas (lidas como conjunção).
export function asFormula(v, what = 'a consulta') {
  if (v === true || v === false || v instanceof Node) return v;
  if (v instanceof Verdict) return v.ok;
  if (v instanceof FSet || v instanceof Seq) {
    const items = v instanceof FSet ? v.values() : v.items;
    return mkAnd(items.map((x) => asFormula(x, what)));
  }
  throw new LangError(`${what} espera uma fórmula ou um conjunto de fórmulas, não ${show(v)}`);
}

// Incógnitas que aparecem nas fórmulas, na ordem de declaração.
// As restrições de uma incógnita (por exemplo, as auxiliares de div e mod) podem
// trazer outras incógnitas.
function unknownsOf(...formulas) {
  const owners = new Map();
  const todo = [...formulas];
  while (todo.length) {
    for (const n of support(todo.pop())) {
      const u = n.info.owner;
      if (owners.has(u.index)) continue;
      owners.set(u.index, u);
      if (u.constraint !== undefined) todo.push(u.constraint);
    }
  }
  return [...owners.values()].sort((a, b) => a.index - b.index);
}

// Gera os modelos de `formula`, projetados nas incógnitas que aparecem em `scope`.
export function* models(formula, { scope = [formula], limit = DEFAULT_LIMIT } = {}) {
  const unknowns = unknownsOf(formula, ...scope);
  const enc = new Encoder();
  for (const u of unknowns) {
    for (const n of u.vars) enc.atom(n);
    for (const g of u.groups) enc.exactlyOne(g);
  }
  for (const u of unknowns) if (u.constraint !== undefined) enc.assert(u.constraint, true);
  enc.assert(formula, true);
  const all = unknowns.flatMap((u) => u.vars);
  const shown = unknowns.filter((u) => !u.hidden);
  const vars = shown.flatMap((u) => u.vars);
  const s = enc.solver;
  let count = 0;
  while (s.solve()) {
    const raw = new Map(all.map((n) => [n.id, s.value(enc.atom(n))]));
    const assign = (n) => raw.get(n.id);
    yield new Model(shown.map((u) => [u, u.decode(assign)]), raw);
    if (++count >= limit) return;
    if (vars.length === 0) return;
    s.addClause(vars.map((n) => (raw.get(n.id) ? -enc.atom(n) : enc.atom(n))));
  }
}

const first = (gen) => { for (const m of gen) return m; return null; };

// Esforço do resolvedor para decidir se f é satisfatível: tamanho da FNC e estatísticas
// da busca (decisões e conflitos não dependem da máquina, ao contrário do tempo).
export function effort(f) {
  const unknowns = unknownsOf(f);
  const enc = new Encoder();
  for (const u of unknowns) {
    for (const n of u.vars) enc.atom(n);
    for (const g of u.groups) enc.exactlyOne(g);
  }
  for (const u of unknowns) if (u.constraint !== undefined) enc.assert(u.constraint, true);
  enc.assert(f, true);
  const s = enc.solver;
  const nClauses = s.clauses.length;
  const ok = s.solve();
  return { sat: ok, vars: s.nVars, clauses: nClauses, decisions: s.stats.decisions, conflicts: s.stats.conflicts };
}

export function sat(f) {
  const m = first(models(f));
  return new Verdict('sat', m !== null, m);
}

export function valid(f) {
  const m = first(models(mkNot(f), { scope: [f] }));
  return new Verdict('valid', m === null, m);
}

export function equivalent(f, g) {
  const m = first(models(mkNot(mkIff(f, g)), { scope: [f, g] }));
  if (!m) return new Verdict('equiv', true);
  const assign = (n) => m.raw.get(n.id);
  return new Verdict('equiv', false, m, { left: evaluate(f, assign), right: evaluate(g, assign) });
}

export function entails(premises, concl) {
  const m = first(models(mkAnd([premises, mkNot(concl)]), { scope: [premises, concl] }));
  return new Verdict('entails', m === null, m);
}

export function allModels(f, limit = DEFAULT_LIMIT) {
  const list = [...models(f, { limit: limit + 1 })];
  if (list.length > limit) {
    throw new LangError(`mais de ${limit} modelos; passe um limite maior como segundo argumento`);
  }
  return new Seq(sortModels(list));
}

// Ordem crescente dos valores (a ordem do resolvedor é arbitrária).
function sortModels(list) {
  const cmp = (m1, m2) => {
    for (let i = 0; i < m1.entries.length; i++) {
      const c = compare(m1.entries[i][1], m2.entries[i][1]);
      if (c) return c;
    }
    return 0;
  };
  try { return [...list].sort(cmp); } catch { return list; }
}

export function oneModel(f) {
  const m = first(models(f));
  if (!m) throw new LangError('a fórmula é insatisfatível: não há modelo');
  return m;
}

// ---------- tabela-verdade ----------
function tableVars(formulas) {
  const vars = new Map();
  for (const f of formulas) for (const n of support(f)) vars.set(n.id, n);
  const list = [...vars.values()].sort((a, b) => a.id - b.id);
  for (const n of list) {
    if (n.info.owner.kind !== 'bool') {
      throw new LangError(`a tabela-verdade só aceita incógnitas lógicas (𝔹); ${n.info.owner.name} não é`);
    }
  }
  if (list.length > MAX_TABLE_VARS) {
    throw new LangError(`${list.length} variáveis dariam ${2 ** list.length} linhas; o limite é ${MAX_TABLE_VARS} variáveis`);
  }
  return list;
}

// Linhas na ordem dos livros: a primeira com todas as variáveis V.
function* valuations(vars) {
  const n = vars.length;
  for (let m = 0; m < 2 ** n; m++) {
    const val = new Map(vars.map((v, i) => [v.id, ((m >> (n - 1 - i)) & 1) === 0]));
    yield val;
  }
}

export function truthTable(formulas) {
  const vars = tableVars(formulas);
  const cols = [];
  const seen = new Set();
  for (const f of formulas) {
    const subs = f instanceof Node ? subformulas(f) : [];
    for (const s of subs) if (!seen.has(s.id)) { seen.add(s.id); cols.push(s); }
    if (!(f instanceof Node)) cols.push(f);
  }
  const headers = [...vars.map((v) => v.info.label), ...cols.map(formatFormula)];
  const rows = [];
  for (const val of valuations(vars)) {
    const assign = (n) => val.get(n.id);
    const memo = new Map();
    rows.push([...vars.map((v) => val.get(v.id)), ...cols.map((c) => evaluate(c, assign, memo))]);
  }
  return new TruthTable(headers, rows, vars.length);
}

// Formas normais canônicas, lidas da tabela-verdade.
export function dnf(f) {
  const vars = tableVars([f]);
  const terms = [];
  for (const val of valuations(vars)) {
    if (evaluate(f, (n) => val.get(n.id))) terms.push(mkAnd(vars.map((v) => (val.get(v.id) ? v : mkNot(v)))));
  }
  return mkOr(terms);
}

export function cnf(f) {
  const vars = tableVars([f]);
  const clauses = [];
  for (const val of valuations(vars)) {
    if (!evaluate(f, (n) => val.get(n.id))) clauses.push(mkOr(vars.map((v) => (val.get(v.id) ? mkNot(v) : v))));
  }
  return mkAnd(clauses);
}
