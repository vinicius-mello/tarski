// Álgebra de conjuntos e de relações, para conjuntos conhecidos (FSet) e
// desconhecidos (SymSet). Quando nenhum operando é desconhecido, o resultado é um FSet.
//
// Relações são conjuntos de pares. Convenções do curso:
//   R⁻¹ = {(b, a) | (a, b) ∈ R}
//   S ∘ R = {(a, c) | ∃ b : (a, b) ∈ R ∧ (b, c) ∈ S}   (primeiro R, depois S, como g ∘ f)
//   R¹ = R,  Rⁿ⁺¹ = Rⁿ ∘ R,  R⁺ = ⋃ₖ Rᵏ
import { LangError } from '../lang/errors.js';
import { mkNot, mkAnd, mkOr } from '../logic/circuit.js';
import { FSet, SymSet, Tuple, FuncTable, key, show, isSymbolic } from './values.js';
import { lift, asSet, setEntries, eqValues, graphOf, entriesOf } from './symbolic.js';

const isSym = (v) => v instanceof SymSet;

// Constrói um conjunto a partir de pares [elemento, literal], juntando repetições por ∨.
export function buildSet(pairs) {
  const acc = new Map();
  for (const [e0, l0] of pairs) {
    if (l0 === false) continue;
    // elemento desconhecido de valor escalar (como f(x) com f desconhecida): um caso por valor
    if (isSymbolic(e0) && !(e0 instanceof SymSet) && !(e0 instanceof Tuple) && !(e0 instanceof FuncTable)) {
      for (const [w, lw] of entriesOf(e0)) pairs.push([w, mkAnd([l0, lw])]);
      continue;
    }
    const e = e0, l = l0;
    if (isSymbolic(e)) throw new LangError('os elementos de um conjunto devem ser conhecidos');
    const k = key(e);
    const cur = acc.get(k);
    if (cur) cur[1].push(l); else acc.set(k, [e, [l]]);
  }
  const lits = new Map();
  let concrete = true;
  for (const [k, [, ls]] of acc) {
    const l = mkOr(ls);
    lits.set(k, l);
    if (l !== true) concrete = false;
  }
  const universe = new FSet(new Map([...acc].map(([k, [e]]) => [k, e])));
  if (concrete) return universe;
  // elementos que nunca pertencem saem do universo
  for (const [k, l] of lits) if (l === false) { lits.delete(k); universe.map.delete(k); }
  return new SymSet(universe, lits);
}

// ---------- operações booleanas ----------
export function setOp(op, A, B) {
  A = asSet(A); B = asSet(B);
  if (!isSym(A) && !isSym(B)) {
    switch (op) {
      case '∪': return new FSet(new Map([...A.map, ...B.map]));
      case '∩': return new FSet(new Map([...A.map].filter(([k]) => B.map.has(k))));
      case '∖': return new FSet(new Map([...A.map].filter(([k]) => !B.map.has(k))));
      case '△': return new FSet(new Map([
        ...[...A.map].filter(([k]) => !B.map.has(k)), ...[...B.map].filter(([k]) => !A.map.has(k)),
      ]));
    }
  }
  const litIn = (S, e) => (isSym(S) ? S.lit(e) : S.has(e));
  const ea = setEntries(A), eb = setEntries(B);
  const pairs = [];
  switch (op) {
    case '∪':
      for (const [e, l] of ea) pairs.push([e, l]);
      for (const [e, l] of eb) pairs.push([e, l]);
      break;
    case '∩':
      for (const [e, l] of ea) pairs.push([e, mkAnd([l, litIn(B, e)])]);
      break;
    case '∖':
      for (const [e, l] of ea) pairs.push([e, mkAnd([l, mkNot(litIn(B, e))])]);
      break;
    case '△': {
      const xor = (S, T) => (e, l) => [e, mkAnd([l, mkNot(litIn(T, e))])];
      for (const [e, l] of ea) pairs.push(xor(A, B)(e, l));
      for (const [e, l] of eb) pairs.push(xor(B, A)(e, l));
      break;
    }
  }
  return buildSet(pairs);
}

// |S|: soma dos literais de pertinência (em árvore, para os domínios crescerem devagar).
export function cardinality(S) {
  if (!isSym(S)) return asSet(S).size;
  let terms = S.entries().map(([, l]) => l);
  if (terms.length === 0) return 0;
  const add = (x, y) => lift((a, b) => (a === true ? 1 : a === false ? 0 : a) + (b === true ? 1 : b === false ? 0 : b), x, y);
  while (terms.length > 1) {
    const next = [];
    for (let i = 0; i < terms.length; i += 2) next.push(i + 1 < terms.length ? add(terms[i], terms[i + 1]) : terms[i]);
    terms = next;
  }
  const t = terms[0];
  return t === true ? 1 : t === false ? 0 : add(t, 0);
}

// A × B × …
export function productOf(sets, limit) {
  const lists = sets.map((S) => setEntries(asSet(S)));
  let acc = [[[], true]];
  for (const list of lists) {
    const next = [];
    for (const [items, l] of acc) for (const [e, m] of list) next.push([[...items, e], mkAnd([l, m])]);
    acc = next;
    if (acc.length > limit) throw new LangError('produto cartesiano grande demais');
  }
  return buildSet(acc.map(([items, l]) => [new Tuple(items), l]));
}

// ---------- relações ----------
function pairsOf(R, what = 'uma relação') {
  return setEntries(asSet(R)).map(([e, l]) => {
    if (!(e instanceof Tuple) || e.items.length !== 2) {
      throw new LangError(`esperava ${what} (conjunto de pares), mas ${show(e)} não é um par`);
    }
    return [e.items[0], e.items[1], l];
  });
}

export function inverse(R) {
  return buildSet(pairsOf(R).map(([a, b, l]) => [new Tuple([b, a]), l]));
}

// S ∘ R
export function composeRel(S, R) {
  const bySource = new Map();
  for (const [b, c, l] of pairsOf(S)) {
    const k = key(b);
    if (!bySource.has(k)) bySource.set(k, []);
    bySource.get(k).push([c, l]);
  }
  const pairs = [];
  for (const [a, b, l] of pairsOf(R)) {
    for (const [c, m] of bySource.get(key(b)) ?? []) pairs.push([new Tuple([a, c]), mkAnd([l, m])]);
  }
  return buildSet(pairs);
}

export function powerRel(R, n) {
  if (!Number.isInteger(n) || n < 1) {
    throw new LangError('Rⁿ está definida para n ≥ 1 (R⁰ depende do conjunto: use identidade(A))');
  }
  let P = asSet(R);
  for (let i = 1; i < n; i++) P = composeRel(P, R);
  return P;
}

// R⁺: menor relação transitiva que contém R.
export function transitiveClosure(R) {
  let T = asSet(R);
  if (!isSym(T)) {
    for (;;) {
      const next = setOp('∪', T, composeRel(T, T));
      if (next.size === T.size) return T;
      T = next;
    }
  }
  // simbólico: T ← T ∪ (T ∘ T), log₂(n) + 1 vezes (caminhos de até 2ᵏ passos)
  const field = new Set();
  for (const [a, b] of pairsOf(T)) { field.add(key(a)); field.add(key(b)); }
  const steps = Math.ceil(Math.log2(Math.max(2, field.size))) + 1;
  for (let i = 0; i < steps; i++) T = setOp('∪', T, composeRel(T, T));
  return T;
}

// Imagem f[X] = {b | (a, b) ∈ f, a ∈ X} (i = 0) e pré-imagem f⁻¹[Y] = {a | (a, b) ∈ f, b ∈ Y}
// (i = 1), para funções finitas ou relações, conhecidas ou não.
export function imageUnder(f, X, i, member) {
  return buildSet(pairsOf(f).map(([a, b, l]) => {
    const [from, to] = i === 0 ? [a, b] : [b, a];
    return [to, mkAnd([l, member(from, X)])];
  }));
}

// Projeção: dom(R) (i = 0) ou img(R) (i = 1).
export function project(R, i) {
  return buildSet(pairsOf(R).map((p) => [p[i], p[2]]));
}

// ---------- funções finitas ----------
// g ∘ f
export function composeFunc(g, f, apply) {
  const table = new Map();
  for (const a of f.domain.values()) table.set(key(a), apply(g, [f.table.get(key(a))]));
  return new FuncTable(f.domain, table, { codomain: g.codomain });
}

export function inverseFunc(f) {
  // desconhecida: a relação inversa (que é uma função exatamente quando f é bijetora)
  if (isSymbolic(f)) return inverse(graphOf(f));
  const table = new Map();
  const dom = [];
  for (const a of f.domain.values()) {
    const b = f.table.get(key(a));
    if (table.has(key(b))) throw new LangError(`a função não é injetora (${show(b)} tem duas pré-imagens), logo não tem inversa`);
    table.set(key(b), a);
    dom.push(b);
  }
  if (f.codomain && f.codomain.size !== dom.length) {
    throw new LangError('a função não é sobrejetora, logo não tem inversa');
  }
  return new FuncTable(FSet.from(dom), table, { codomain: f.domain });
}

export function imageOf(f) {
  return buildSet(f.domain.values().flatMap((a) => {
    const v = f.table.get(key(a));
    if (!isSymbolic(v)) return [[v, true]];
    if (!f.codomain) throw new LangError('imagem de uma função desconhecida sem contradomínio');
    return f.codomain.values().map((w) => [w, eqValues(v, w)]);
  }));
}
