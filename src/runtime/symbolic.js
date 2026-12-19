// Operações sobre valores simbólicos e criação de incógnitas.
//
// Uma incógnita varia num conjunto finito; o "grounding" acontece naturalmente:
// operar com uma incógnita produz fórmulas (Node) sobre as variáveis que a codificam.
//   p : 𝔹         → uma variável
//   x : A         → uma variável por elemento de A ("x = a"), exatamente uma verdadeira
//   f : A → B     → uma incógnita x_a : B para cada a ∈ A
import { LangError } from '../lang/errors.js';
import {
  Node, mkVar, mkNot, mkAnd, mkOr, mkIff, evaluate,
} from '../logic/circuit.js';
import {
  FSet, Tuple, SymEnum, FuncTable, Seq, key, show, showArgs, isSymbolic,
} from './values.js';

const MAX_PAIRS = 2_000_000;

// [valor, literal] de um valor concreto, lógico ou desconhecido.
function entriesOf(v) {
  if (v instanceof SymEnum) return v.entries;
  if (v instanceof Node) return [[false, mkNot(v)], [true, v]];
  return [[v, true]];
}

// Constrói o resultado a partir de pares (valor, literal) possivelmente repetidos.
function collect(pairs) {
  const acc = new Map();
  for (const [val, lit] of pairs) {
    if (lit === false) continue;
    const k = key(val);
    const e = acc.get(k);
    if (e) e[1].push(lit); else acc.set(k, [val, [lit]]);
  }
  const out = [...acc.values()].map(([val, lits]) => [val, mkOr(lits)]);
  if (out.length === 0) throw new LangError('nenhum valor possível (domínio vazio?)');
  if (out.every(([val]) => typeof val === 'boolean')) {
    const t = out.find(([val]) => val === true);
    return t ? (out.length === 1 ? true : t[1]) : false;
  }
  if (out.length === 1) return out[0][0];
  return new SymEnum(out);
}

// Aplica uma operação concreta f ponto a ponto a valores possivelmente desconhecidos.
export function lift(f, ...args) {
  if (!args.some((a) => a instanceof SymEnum || a instanceof Node)) return f(...args);
  const lists = args.map(entriesOf);
  const total = lists.reduce((n, l) => n * l.length, 1);
  if (total > MAX_PAIRS) throw new LangError(`combinações demais (${total}) numa operação com incógnitas`);
  const pairs = [];
  const rec = (i, vals, lits) => {
    if (i === lists.length) { pairs.push([f(...vals), mkAnd(lits)]); return; }
    for (const [v, l] of lists[i]) rec(i + 1, [...vals, v], [...lits, l]);
  };
  rec(0, [], []);
  return collect(pairs);
}

// Igualdade, possivelmente simbólica.
export function eqValues(a, b) {
  const la = a === true || a === false || a instanceof Node;
  const lb = b === true || b === false || b instanceof Node;
  if (la && lb) return mkIff(a, b);
  if (a instanceof Tuple || b instanceof Tuple) {
    if (!(a instanceof Tuple && b instanceof Tuple) || a.items.length !== b.items.length) return false;
    return mkAnd(a.items.map((x, i) => eqValues(x, b.items[i])));
  }
  if (a instanceof FuncTable && b instanceof FuncTable) {
    if (key(a.domain) !== key(b.domain)) return false;
    return mkAnd(a.domain.values().map((d) => eqValues(a.table.get(key(d)), b.table.get(key(d)))));
  }
  if (a instanceof SymEnum || b instanceof SymEnum) {
    const ea = entriesOf(a), eb = entriesOf(b);
    const mb = new Map(eb.map(([v, l]) => [key(v), l]));
    return mkOr(ea.filter(([v]) => mb.has(key(v))).map(([v, l]) => mkAnd([l, mb.get(key(v))])));
  }
  if (la !== lb) return false;
  return key(a) === key(b);
}

// x ∈ S, com S concreto.
export function member(x, S) {
  const elems = S instanceof FSet ? S.values() : S instanceof Seq ? S.items : null;
  if (!elems) throw new LangError(`«∈» espera um conjunto à direita, não ${show(S)}`);
  if (!isSymbolic(x)) return S instanceof FSet ? S.has(x) : elems.some((e) => key(e) === key(x));
  if (x instanceof SymEnum) {
    const keys = new Set(elems.map((e) => (isSymbolic(e) ? null : key(e))));
    return mkOr(x.entries.filter(([v]) => keys.has(key(v))).map(([, l]) => l));
  }
  return mkOr(elems.map((e) => eqValues(x, e)));
}

// Aplicação de uma função finita (concreta ou incógnita).
export function applyTable(fn, args) {
  const arg = args.length === 1 ? args[0] : new Tuple(args);
  if (!isSymbolic(arg)) {
    const k = key(arg);
    if (!fn.table.has(k)) {
      throw new LangError(`${showArgs(arg)} não está no domínio${fn.name ? ' de ' + fn.name : ''}`);
    }
    return fn.table.get(k);
  }
  // argumento desconhecido: f(x) = ⋁_d (x = d ∧ f(d))
  const pairs = [];
  for (const d of fn.domain.values()) {
    const cond = eqValues(arg, d);
    if (cond === false) continue;
    for (const [w, l] of entriesOf(fn.table.get(key(d)))) pairs.push([w, mkAnd([cond, l])]);
  }
  return collect(pairs);
}

// ---------- incógnitas ----------
//
// Incógnita: { name, index, kind, vars, groups, value, decode(assign) }
//   vars:   nós-variável que a codificam
//   groups: listas de nós das quais exatamente um é verdadeiro
//   decode: assign(nó) → boolean  ⟹  valor concreto

const isBoolSet = (S) => S.size === 2 && S.has(true) && S.has(false);

function scalarUnknown(label, S, owner) {
  if (isBoolSet(S)) {
    const v = mkVar({ label, owner, compound: false });
    return { value: v, vars: [v], groups: [], decode: (assign) => assign(v) };
  }
  const elems = S.values();
  if (elems.some(isSymbolic)) throw new LangError('o conjunto de uma incógnita deve ser concreto');
  const entries = elems.map((e) => [e, mkVar({ label: `${label} = ${show(e)}`, owner, compound: true })]);
  const vars = entries.map(([, n]) => n);
  return {
    value: entries.length === 1 ? elems[0] : new SymEnum(entries),
    vars,
    groups: entries.length > 1 ? [vars] : [],
    decode: (assign) => {
      const hit = entries.find(([, n]) => assign(n));
      return hit ? hit[0] : elems[0];
    },
  };
}

const MAX_DOMAIN = 100_000;

export function declareUnknown(ctx, name, type, span) {
  const u = { name, index: ctx.unknowns.length, kind: null, vars: [], groups: [] };
  const check = (S, what) => {
    if (!(S instanceof FSet)) throw new LangError(`${what} de ${name} deve ser um conjunto finito, não ${show(S)}`, span);
    if (S.size === 0) throw new LangError(`${what} de ${name} é vazio`, span);
    if (S.size > MAX_DOMAIN) throw new LangError(`${what} de ${name} é grande demais (${S.size} elementos)`, span);
  };
  if (type.arrow) {
    const { dom, cod } = type;
    check(dom, 'o domínio'); check(cod, 'o contradomínio');
    u.kind = 'func';
    const parts = new Map();
    const table = new Map();
    for (const d of dom.values()) {
      const p = scalarUnknown(`${name}(${showArgs(d)})`, cod, u);
      parts.set(key(d), p);
      table.set(key(d), p.value);
      u.vars.push(...p.vars);
      u.groups.push(...p.groups);
    }
    u.value = new FuncTable(dom, table, { name, codomain: cod });
    u.decode = (assign) => {
      const t = new Map();
      for (const [k, p] of parts) t.set(k, p.decode(assign));
      return new FuncTable(dom, t, { codomain: cod });
    };
  } else {
    check(type, 'o conjunto');
    const p = scalarUnknown(name, type, u);
    u.kind = isBoolSet(type) ? 'bool' : 'enum';
    Object.assign(u, { value: p.value, vars: p.vars, groups: p.groups, decode: p.decode });
  }
  ctx.unknowns.push(u);
  return u.value;
}

// Valor concreto de uma expressão (já avaliada) num modelo.
export function concretize(v, model) {
  const assign = (n) => {
    if (!model.raw.has(n.id)) {
      throw new LangError(`a incógnita ${n.info.owner?.name ?? n.info.label} não faz parte deste modelo`);
    }
    return model.raw.get(n.id);
  };
  const go = (x) => {
    if (x instanceof Node) return evaluate(x, assign);
    if (x instanceof SymEnum) {
      const hit = x.entries.find(([, l]) => evaluate(l, assign));
      if (!hit) throw new LangError('valor indefinido neste modelo');
      return hit[0];
    }
    if (x instanceof Tuple) return new Tuple(x.items.map(go));
    if (x instanceof FSet) return FSet.from(x.values().map(go));
    if (x instanceof Seq) return new Seq(x.items.map(go));
    if (x instanceof FuncTable) {
      const t = new Map();
      for (const [k, w] of x.table) t.set(k, go(w));
      return new FuncTable(x.domain, t, { codomain: x.codomain });
    }
    return x;
  };
  return go(v);
}
