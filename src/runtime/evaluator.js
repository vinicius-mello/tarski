// Avaliador: árvore sintática → valores. Com incógnitas, as operações produzem
// fórmulas (grounding): ∀/∃ sobre conjuntos finitos viram ⋀/⋁.
import { LangError } from '../lang/errors.js';
import { parse } from '../lang/parser.js';
import {
  Node, mkNot, mkAnd, mkOr, mkImp, mkIff, mkXor,
} from '../logic/circuit.js';
import {
  Tuple, FSet, Seq, FuncTable, Closure, Builtin, SymEnum, Model, Verdict,
  key, show, isSymbolic,
} from './values.js';
import { lift, eqValues, member, applyTable, declareUnknown, concretize } from './symbolic.js';
import * as Q from './queries.js';
import { installBuiltins } from './builtins.js';

const MAX_RANGE = 1_000_000;

export class Scope {
  constructor(parent = null) { this.vars = new Map(); this.parent = parent; }
  lookup(name) {
    for (let s = this; s; s = s.parent) if (s.vars.has(name)) return s.vars.get(name);
    return undefined;
  }
  define(name, v) { this.vars.set(name, v); }
}

const at = (node) => (node?.span ? { start: node.span.start, end: node.span.end } : null);

// Coerções
export function toLogic(v, node) {
  if (v === true || v === false || v instanceof Node) return v;
  if (v instanceof Verdict) return v.ok;
  throw new LangError(`esperava um valor lógico, não ${show(v)}`, at(node));
}

export function toNumber(v) {
  if (typeof v === 'number') return v;
  if (typeof v === 'boolean') return v ? 1 : 0; // convenção de Iverson: [P] ∈ {0, 1}
  throw new LangError(`esperava um número, não ${show(v)}`);
}

function toSet(v, node, what = 'um conjunto') {
  if (v instanceof FSet) return v;
  if (v instanceof Seq) return FSet.from(v.items);
  throw new LangError(`esperava ${what}, não ${show(v)}`, at(node));
}

function iterable(v, node) {
  if (v instanceof FSet) return v.values();
  if (v instanceof Seq) return v.items;
  if (v instanceof Tuple) return v.items;
  throw new LangError(`não dá para percorrer ${show(v)}: esperava um conjunto`, at(node));
}

const ARITH = {
  '+': (a, b) => a + b,
  '-': (a, b) => a - b,
  '·': (a, b) => a * b,
  '/': (a, b) => {
    if (b === 0) throw new LangError('divisão por zero');
    if (a % b !== 0) throw new LangError(`${a}/${b} não é inteiro; use div para a divisão inteira`);
    return a / b;
  },
  div: (a, b) => {
    if (b === 0) throw new LangError('divisão por zero');
    return Math.floor(a / b);
  },
  mod: (a, b) => {
    if (b === 0) throw new LangError('módulo zero');
    return ((a % b) + Math.abs(b)) % Math.abs(b);
  },
  '^': (a, b) => {
    if (b < 0) throw new LangError('expoente negativo');
    return a ** b;
  },
};

const COMPARE = {
  '<': (a, b) => a < b, '>': (a, b) => a > b, '≤': (a, b) => a <= b, '≥': (a, b) => a >= b,
  '∣': (a, b) => (a === 0 ? b === 0 : b % a === 0),
};

const SETOPS = {
  '∪': (A, B) => new FSet(new Map([...A.map, ...B.map])),
  '∩': (A, B) => new FSet(new Map([...A.map].filter(([k]) => B.map.has(k)))),
  '∖': (A, B) => new FSet(new Map([...A.map].filter(([k]) => !B.map.has(k)))),
  '△': (A, B) => new FSet(new Map([
    ...[...A.map].filter(([k]) => !B.map.has(k)), ...[...B.map].filter(([k]) => !A.map.has(k)),
  ])),
};

const subset = (A, B) => [...A.map.keys()].every((k) => B.map.has(k));

export function product(sets) {
  let tuples = [[]];
  for (const S of sets) {
    const next = [];
    for (const t of tuples) for (const x of S.values()) next.push([...t, x]);
    tuples = next;
    if (tuples.length > MAX_RANGE) throw new LangError('produto cartesiano grande demais');
  }
  return FSet.from(tuples.map((t) => new Tuple(t)));
}

export class Interpreter {
  constructor() {
    this.ctx = { unknowns: [] };
    this.global = new Scope();
    installBuiltins(this);
  }

  // Executa um programa. Devolve { outputs, error }.
  run(src) {
    const outputs = [];
    let stmts;
    try {
      stmts = parse(src);
    } catch (e) {
      return { outputs, error: e };
    }
    for (const st of stmts) {
      try {
        const out = this.exec(st);
        if (out) outputs.push(out);
      } catch (e) {
        if (e instanceof LangError && !e.span) e.span = at(st);
        if (e instanceof RangeError) return { outputs, error: new LangError('recursão profunda demais', at(st)) };
        return { outputs, error: e };
      }
    }
    return { outputs, error: null };
  }

  exec(st) {
    switch (st.type) {
      case 'Decl': {
        const type = this.typeOf(st.of);
        for (const name of st.names) {
          this.global.define(name, declareUnknown(this.ctx, name, type, at(st)));
        }
        return null;
      }
      case 'Def': {
        const v = st.params
          ? new Closure(st.name, st.params, st.body, this.global)
          : this.eval(st.body, this.global);
        this.global.define(st.name, v);
        return null;
      }
      case 'Query': {
        const value = this.eval(st.expr, this.global);
        return { source: st.source, span: st.span, value, text: show(value) };
      }
    }
    throw new Error(`instrução desconhecida ${st.type}`);
  }

  typeOf(node) {
    if (node.type === 'Arrow') {
      return {
        arrow: true,
        dom: toSet(this.eval(node.dom, this.global), node.dom, 'um conjunto (domínio)'),
        cod: toSet(this.eval(node.cod, this.global), node.cod, 'um conjunto (contradomínio)'),
      };
    }
    return toSet(this.eval(node, this.global), node, 'um conjunto (o tipo da incógnita)');
  }

  eval(node, scope) {
    try {
      return this.evalInner(node, scope);
    } catch (e) {
      if (e instanceof LangError && !e.span) e.span = at(node);
      throw e;
    }
  }

  evalInner(node, scope) {
    switch (node.type) {
      case 'Num': return node.value;
      case 'Str': return node.value;
      case 'Bool': return node.value;
      case 'Ident': {
        const v = scope.lookup(node.name);
        if (v === undefined) throw new LangError(`nome desconhecido «${node.name}»`, at(node));
        return v;
      }
      case 'Tuple': return new Tuple(node.items.map((i) => this.eval(i, scope)));
      case 'SetLit': {
        const items = node.items.map((i) => this.eval(i, scope));
        for (const [i, v] of items.entries()) {
          if (v instanceof SymEnum) {
            throw new LangError('um valor desconhecido não pode ser elemento de um conjunto', at(node.items[i]));
          }
        }
        return FSet.from(items);
      }
      case 'Range': {
        const lo = this.eval(node.lo, scope), hi = this.eval(node.hi, scope);
        if (!Number.isInteger(lo) || !Number.isInteger(hi)) {
          throw new LangError('os extremos de um intervalo devem ser inteiros conhecidos', at(node));
        }
        const end = node.exclusive ? hi - 1 : hi;
        if (end - lo + 1 > MAX_RANGE) throw new LangError('intervalo grande demais', at(node));
        const xs = [];
        for (let i = lo; i <= end; i++) xs.push(i);
        return FSet.from(xs);
      }
      case 'Product':
        return product(node.items.map((i) => toSet(this.eval(i, scope), i)));
      case 'Comp': {
        const out = [];
        this.comprehend(node.clauses, 0, scope, (s) => out.push(this.eval(node.head, s)));
        return node.list ? new Seq(out) : FSet.from(out);
      }
      case 'Card': {
        const v = this.eval(node.arg, scope);
        if (v instanceof FSet || v instanceof Seq) return v.size;
        if (v instanceof Tuple) return v.items.length;
        if (typeof v === 'string') return [...v].length;
        if (typeof v === 'number') return Math.abs(v);
        throw new LangError(`|…| espera um conjunto, não ${show(v)}`, at(node));
      }
      case 'Unary': {
        const v = this.eval(node.arg, scope);
        if (node.op === '¬') return mkNot(toLogic(v, node.arg));
        return lift((a) => -toNumber(a), v);
      }
      case 'Binary': return this.binary(node, scope);
      case 'Quant': {
        const isAll = node.q === '∀';
        const parts = [];
        let done = false;
        this.bindGroups(node.binders, 0, scope, (s) => {
          if (done) return;
          const v = toLogic(this.eval(node.body, s), node.body);
          if (v === !isAll) done = true; // ∀ achou F, ∃ achou V
          parts.push(v);
        });
        if (done) return !isAll;
        return isAll ? mkAnd(parts) : mkOr(parts);
      }
      case 'BigOp': {
        const items = this.eval(node.arg, scope).items;
        switch (node.op) {
          case '⋀': return mkAnd(items.map((v) => toLogic(v, node)));
          case '⋁': return mkOr(items.map((v) => toLogic(v, node)));
          case 'Σ': return items.reduce((acc, v) => lift((a, b) => toNumber(a) + toNumber(b), acc, v), 0);
          case '∏': return items.reduce((acc, v) => lift((a, b) => toNumber(a) * toNumber(b), acc, v), 1);
        }
        break;
      }
      case 'Call': {
        const fn = this.eval(node.fn, scope);
        const args = node.args.map((a) => this.eval(a, scope));
        return this.apply(fn, args, node);
      }
      case 'Index': {
        const m = this.eval(node.fn, scope);
        if (!(m instanceof Model)) throw new LangError(`[…] espera um modelo à esquerda, não ${show(m)}`, at(node.fn));
        if (node.args.length !== 1) throw new LangError('m[…] recebe uma expressão', at(node));
        return concretize(this.eval(node.args[0], scope), m);
      }
    }
    throw new LangError(`expressão desconhecida ${node.type}`, at(node));
  }

  binary(node, scope) {
    const { op } = node;
    // conectivos com curto-circuito
    if (op === '∧' || op === '∨' || op === '→') {
      const a = toLogic(this.eval(node.left, scope), node.left);
      if (op === '∧' && a === false) return false;
      if (op === '∨' && a === true) return true;
      if (op === '→' && a === false) return true;
      const b = toLogic(this.eval(node.right, scope), node.right);
      return op === '∧' ? mkAnd([a, b]) : op === '∨' ? mkOr([a, b]) : mkImp(a, b);
    }
    const a = this.eval(node.left, scope);
    const b = this.eval(node.right, scope);
    switch (op) {
      case '↔': return mkIff(toLogic(a, node.left), toLogic(b, node.right));
      case '⊕': return mkXor(toLogic(a, node.left), toLogic(b, node.right));
      case '≡': return Q.equivalent(Q.asFormula(a, '≡'), Q.asFormula(b, '≡'));
      case '⊨': return Q.entails(Q.asFormula(a, '⊨'), Q.asFormula(b, '⊨'));
      case '=': return eqValues(a, b);
      case '≠': return mkNot(eqValues(a, b));
      case '∈': return member(a, b);
      case '∉': return mkNot(member(a, b));
      case '⊆': case '⊂': case '⊇': case '⊃': {
        const A = toSet(a, node.left), B = toSet(b, node.right);
        if (op === '⊆') return subset(A, B);
        if (op === '⊇') return subset(B, A);
        if (op === '⊂') return subset(A, B) && A.size < B.size;
        return subset(B, A) && B.size < A.size;
      }
      case '∪': case '∩': case '∖': case '△':
        return SETOPS[op](toSet(a, node.left), toSet(b, node.right));
      case '^':
        if (b === -1 && (a instanceof FSet || a instanceof FuncTable)) {
          throw new LangError('a inversa de relações e funções ainda não está disponível', at(node));
        }
        return lift((x, y) => ARITH['^'](toNumber(x), toNumber(y)), a, b);
    }
    if (ARITH[op]) return lift((x, y) => ARITH[op](toNumber(x), toNumber(y)), a, b);
    if (COMPARE[op]) return lift((x, y) => COMPARE[op](toNumber(x), toNumber(y)), a, b);
    throw new LangError(`operador desconhecido ${op}`, at(node));
  }

  apply(fn, args, node) {
    if (fn instanceof Closure) {
      if (args.length !== fn.params.length) {
        throw new LangError(`${fn.name} espera ${fn.params.length} argumento(s), recebeu ${args.length}`, at(node));
      }
      const s = new Scope(fn.scope);
      fn.params.forEach((p, i) => s.define(p, args[i]));
      return this.eval(fn.body, s);
    }
    if (fn instanceof Builtin) return fn.fn(args, node);
    if (fn instanceof FuncTable) return applyTable(fn, args);
    throw new LangError(`${show(fn)} não é uma função`, at(node?.fn));
  }

  // Liga um padrão (x ou (x, y)) a um valor.
  bind(scope, pat, v, node) {
    if (!pat.tuple) { scope.define(pat.names[0], v); return; }
    if (!(v instanceof Tuple) || v.items.length !== pat.names.length) {
      throw new LangError(`não dá para decompor ${show(v)} em (${pat.names.join(', ')})`, at(node));
    }
    pat.names.forEach((n, i) => scope.define(n, v.items[i]));
  }

  bindGroups(groups, i, scope, k) {
    if (i === groups.length) { k(scope); return; }
    const g = groups[i];
    const elems = iterable(this.eval(g.set, scope), g.set);
    const loop = (j, s) => {
      if (j === g.patterns.length) { this.bindGroups(groups, i + 1, s, k); return; }
      for (const e of elems) {
        const s2 = new Scope(s);
        this.bind(s2, g.patterns[j], e, g.set);
        loop(j + 1, s2);
      }
    };
    loop(0, scope);
  }

  comprehend(clauses, i, scope, k) {
    if (i === clauses.length) { k(scope); return; }
    const c = clauses[i];
    if (c.kind === 'gen') {
      this.bindGroups([c], 0, scope, (s) => this.comprehend(clauses, i + 1, s, k));
      return;
    }
    const v = this.eval(c.cond, scope);
    const b = toLogic(v, c.cond);
    if (b instanceof Node) {
      throw new LangError('o filtro de uma compreensão não pode depender de incógnitas', at(c.cond));
    }
    if (b) this.comprehend(clauses, i + 1, scope, k);
  }
}

export { isSymbolic, key };
