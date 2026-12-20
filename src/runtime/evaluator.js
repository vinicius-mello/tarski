// Avaliador: árvore sintática → valores. Com incógnitas, as operações produzem
// fórmulas (grounding): ∀/∃ sobre conjuntos finitos viram ⋀/⋁.
//
// Percorrer um conjunto desconhecido (SymSet) carrega uma "guarda": o literal que diz
// se o elemento pertence. Assim
//   ∀ x ∈ S : φ   vira   ⋀ₓ (x ∈ S → φ)
//   ∃ x ∈ S : φ   vira   ⋁ₓ (x ∈ S ∧ φ)
//   {e | x ∈ S}   vira   um conjunto desconhecido com e ∈ resultado ↔ ⋁ (x ∈ S ∧ …)
import { LangError } from '../lang/errors.js';
import { parse } from '../lang/parser.js';
import {
  Node, mkNot, mkAnd, mkOr, mkImp, mkIff, mkXor,
} from '../logic/circuit.js';
import {
  Tuple, FSet, Seq, FuncTable, Closure, Builtin, SymEnum, SymSet, PowerSet, Model, Verdict, World,
  show, isSymbolic, key, Table,
} from './values.js';
import { WorldSpace, universeOf } from './world.js';
import * as BV from './bitvec.js';
import * as D from './diagrams.js';
import { annotate, setTerm, termOf, app } from '../export/terms.js';
import { exportFormula } from '../export/export.js';
import { Code } from './values.js';
import { SymInt } from './values.js';
import {
  lift, eqValues, member, applyTable, declareUnknown, concretize, asSet, setEntries, subsetOf,
  isSetLike,
} from './symbolic.js';
import {
  buildSet, setOp, cardinality, productOf, inverse, composeRel, powerRel, transitiveClosure,
  composeFunc, inverseFunc,
} from './sets.js';
import * as Q from './queries.js';
import { installBuiltins } from './builtins.js';
import { PRELUDE } from './prelude.js';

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

// ---------- coerções ----------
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

function setArg(v, node, what = 'um conjunto') {
  if (isSetLike(v) || v instanceof Seq) {
    try { return asSet(v); } catch (e) { if (!e.span) e.span = at(node); throw e; }
  }
  throw new LangError(`esperava ${what}, não ${show(v)}`, at(node));
}

// Elementos de um valor percorrível, com a guarda de pertinência.
function guardedElements(v, node) {
  if (v instanceof FSet || v instanceof SymSet || v instanceof PowerSet) return setEntries(setArg(v, node));
  if (v instanceof Seq) return v.items.map((e) => [e, true]);
  if (v instanceof Tuple) return v.items.map((e) => [e, true]);
  throw new LangError(`não dá para percorrer ${show(v)}: esperava um conjunto`, at(node));
}

// Os inteiros concretos são números do JavaScript: exatos só até 2⁵³ − 1. Melhor um erro
// do que um resultado errado.
function exact(op, x, y, r) {
  if (Number.isInteger(x) && Number.isInteger(y) && typeof r === 'number' && !Number.isSafeInteger(r)) {
    throw new LangError(`${x} ${op} ${y} passa de 2⁵³ − 1 = 9007199254740991, o maior inteiro que o Tarski calcula com exatidão`);
  }
  return r;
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
    // divisão euclidiana: a = b·(a div b) + (a mod b), com 0 ≤ a mod b < |b|
    if (b === 0) throw new LangError('divisão por zero');
    return (a - ARITH.mod(a, b)) / b;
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

// Operações com incógnitas numéricas: valores pequenos são combinados caso a caso
// (lift); a partir deste número de combinações, passa-se à aritmética binária.
const LIFT_LIMIT = 512;
const sizeOf = (v) => (v instanceof SymEnum ? v.entries.length : v instanceof Node ? 2 : 1);
const numericEnum = (v) => !(v instanceof SymEnum) || v.entries.every(([x]) => typeof x === 'number' || typeof x === 'boolean');
const useBinary = (a, b) => a instanceof SymInt || b instanceof SymInt ||
  (sizeOf(a) * sizeOf(b) > LIFT_LIMIT && numericEnum(a) && numericEnum(b) &&
   (isSymbolic(a) || isSymbolic(b)) && [a, b].every((v) => typeof v !== 'object' || v instanceof SymEnum || v instanceof Node));

const isRelationLike = (v) => v instanceof FSet || v instanceof SymSet;

// f(a) para um conjunto de pares f: o único b com (a, b) ∈ f. Devolve undefined quando a
// leitura como predicado é a pretendida (o argumento é um par que não aparece como primeira
// coordenada); acusa erro quando a não tem imagem ou tem mais de uma.
function lookupPairs(f, a) {
  const vals = f.values();
  if (vals.length === 0 || !vals.every((p) => p instanceof Tuple && p.items.length === 2)) return undefined;
  const ka = key(a);
  const imgs = vals.filter((p) => key(p.items[0]) === ka).map((p) => p.items[1]);
  if (imgs.length === 1) return imgs[0];
  if (a instanceof Tuple && a.items.length === 2 && imgs.length === 0) return undefined;
  if (imgs.length === 0) throw new LangError(`${show(a)} não tem imagem: nenhum par (${show(a)}, …) está em ${show(f)}`);
  throw new LangError(`não é uma função: ${show(a)} tem ${imgs.length} imagens (${imgs.map(show).join(', ')})`);
}

export class Interpreter {
  constructor({ prelude = true } = {}) {
    this.ctx = { unknowns: [] };
    this.global = new Scope();
    installBuiltins(this);
    if (prelude) {
      const { error } = this.run(PRELUDE);
      if (error) throw new Error(`erro no prelúdio: ${error.message}`);
    }
  }

  // Executa um programa. Devolve { outputs, error }.
  run(src) {
    this.source = src;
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
        if (e instanceof RangeError) return { outputs, error: new LangError('recursão profunda demais (falta um caso base, ou ele nunca é alcançado?)', at(st)) };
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
        this.generation = (this.generation ?? 0) + 1; // invalida a memoização das funções
        if (st.params) {
          const prev = this.global.vars.get(st.name);
          if (prev instanceof Closure && !prev.complete && prev.params.length === st.params.length) {
            prev.clauses.push({ params: st.params, body: st.body }); // mais um caso
            return null;
          }
        }
        const v = st.params
          ? new Closure(st.name, st.params, st.body, this.global)
          : this.eval(st.body, this.global);
        this.global.define(st.name, v);
        return null;
      }
      case 'Query': {
        // uma sentença quantificada numa estrutura conhecida: veredito com testemunha
        // (∃) ou contraexemplo (∀), como em W ⊨ φ
        const value = (st.expr.type === 'Quant' && (st.expr.q === '∀' || st.expr.q === '∃')
          && this.withWitness(st.expr, this.global, 'truth')) || this.eval(st.expr, this.global);
        return { source: st.source, span: st.span, value, text: show(value) };
      }
    }
    throw new Error(`instrução desconhecida ${st.type}`);
  }

  typeOf(node) {
    const known = (v, n, what) => {
      if (v instanceof SymSet) throw new LangError(`${what} de uma incógnita deve ser um conjunto conhecido`, at(n));
      return setArg(v, n, what);
    };
    if (node.type === 'Arrow') {
      return {
        arrow: true,
        dom: known(this.eval(node.dom, this.global), node.dom, 'o domínio'),
        cod: known(this.eval(node.cod, this.global), node.cod, 'o contradomínio'),
      };
    }
    const v = this.eval(node, this.global);
    if (v instanceof PowerSet) return { powerset: v.base };
    if (v instanceof WorldSpace) return { worldSpace: v };
    return known(v, node, 'o conjunto');
  }

  eval(node, scope) {
    try {
      return this.evalInner(node, scope);
    } catch (e) {
      if (e instanceof LangError && !e.span) e.span = at(node);
      if (e instanceof TypeError && /grande demais|conjunto/.test(e.message)) throw new LangError(e.message, at(node));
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
        if (v === undefined) {
          const esc = node.name.replace(/[.*+?^${}()|[\]\\]/g, '\\$&');
          const hint = /^[a-zα-ω][0-9₀-₉']*$/u.test(node.name) && new RegExp(`[∀∃]\\s*${esc}(?![\\p{L}\\p{N}_'])`, 'u').test(this.source ?? '')
            ? ` — se «${node.name}» é a variável de um quantificador, lembre que ∀${node.name} φ só alcança a fórmula logo à frente: use parênteses, ∀${node.name} (φ ∧ ψ), ou dois-pontos, ∀${node.name} : φ ∧ ψ`
            : '';
          throw new LangError(`nome desconhecido «${node.name}»${hint}`, at(node));
        }
        return v;
      }
      case 'Tuple': return new Tuple(node.items.map((i) => this.eval(i, scope)));
      case 'SetLit': {
        const items = node.items.map((i) => this.eval(i, scope));
        for (const [i, v] of items.entries()) {
          if (v instanceof SymEnum || v instanceof SymSet) {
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
        return productOf(node.items.map((i) => setArg(this.eval(i, scope), i)), MAX_RANGE);
      case 'Comp': {
        const pairs = this.comprehension(node, scope);
        if (node.list) {
          if (pairs.some(([, g]) => g !== true)) {
            throw new LangError('uma lista não pode depender de incógnitas', at(node));
          }
          return new Seq(pairs.map(([v]) => v));
        }
        return buildSet(pairs);
      }
      case 'Card': {
        const v = this.eval(node.arg, scope);
        if (v instanceof PowerSet) return v.size;
        if (v instanceof SymSet) {
          // |S| = Σ [e ∈ S], para a exportação
          const t = app('+', ...v.entries().map(([, l]) => (l === true ? { k: 'num', v: 1 } : l === false ? { k: 'num', v: 0 }
            : app('ite', { k: 'node', n: l }, { k: 'num', v: 1 }, { k: 'num', v: 0 }))));
          return setTerm(cardinality(v), t);
        }
        if (v instanceof FSet) return cardinality(v);
        if (v instanceof Seq) return v.size;
        if (v instanceof Tuple) return v.items.length;
        if (typeof v === 'string') return [...v].length;
        if (typeof v === 'number') return Math.abs(v);
        if (v instanceof SymEnum) return lift((x) => Math.abs(toNumber(x)), v);
        if (v instanceof SymInt) return setTerm(BV.abs(v), app('abs', termOf(v)));
        throw new LangError(`|…| espera um conjunto, não ${show(v)}`, at(node));
      }
      case 'Unary': {
        const v = this.eval(node.arg, scope);
        if (node.op === '¬') return mkNot(toLogic(v, node.arg));
        if (node.op === 'ᶜ') {
          const uName = ['U', 'universo', 'universe', '𝒰', 'Ω'].find((n) => scope.lookup(n) !== undefined);
          if (!uName) throw new LangError('Aᶜ é o complemento em relação ao universo: defina U ≔ … (ou universo ≔ …)', at(node));
          return setOp('∖', setArg(scope.lookup(uName), node), setArg(v, node.arg));
        }
        if (node.op === '⁺') {
          if (!isRelationLike(v)) throw new LangError(`R⁺ espera uma relação, não ${show(v)}`, at(node.arg));
          return transitiveClosure(v);
        }
        if (v instanceof SymInt) return setTerm(BV.neg(v), app('neg', termOf(v)));
        return setTerm(lift((a) => -toNumber(a), v), app('neg', termOf(v)));
      }
      case 'Congr': {
        // a ≡ b (mod n)  ⇔  n ∣ a − b
        const n = this.eval(node.mod, scope);
        if (!Number.isInteger(n) || n === 0) {
          throw new LangError(`o módulo de uma congruência deve ser um inteiro não nulo, não ${show(n)}`, at(node.mod));
        }
        const a = this.eval(node.left, scope), b = this.eval(node.right, scope);
        return this.arith('∣', n, this.arith('-', a, b));
      }
      case 'Binary': return this.binary(node, scope);
      case 'Quant': {
        const isAll = node.q === '∀';
        const parts = [];
        let done = false;
        this.bindGroups(node.binders, 0, scope, true, (s, guard) => {
          if (done) return;
          const v = toLogic(this.eval(node.body, s), node.body);
          const part = isAll ? mkImp(guard, v) : mkAnd([guard, v]);
          if (part === !isAll) done = true; // ∀ achou F, ∃ achou V
          parts.push(part);
        });
        if (done) return !isAll;
        return isAll ? mkAnd(parts) : mkOr(parts);
      }
      case 'BigOp': return this.bigOp(node, scope);
      case 'Call': {
        const fn = this.eval(node.fn, scope);
        if (fn instanceof Builtin && fn.name === 'venn') return this.venn(node, scope);
        if (fn instanceof Builtin && (fn.name === 'smtlib' || fn.name === 'z3py')) {
          if (node.args.length !== 1) throw new LangError(`${fn.name} espera uma fórmula`, at(node));
          const f = Q.asFormula(this.eval(node.args[0], scope), fn.name);
          const src = this.source.slice(node.args[0].span.start, node.args[0].span.end);
          return new Code(fn.name === 'smtlib' ? 'smt' : 'python', exportFormula(f, fn.name === 'smtlib' ? 'smt' : 'py', src));
        }
        if (fn instanceof Builtin && fn.name === 'esforço') {
          if (node.args.length === 0) throw new LangError('esforço espera uma ou mais fórmulas', at(node));
          const rows = node.args.map((a) => {
            const e = Q.effort(Q.asFormula(this.eval(a, scope), 'esforço'));
            const src = this.source.slice(a.span.start, a.span.end);
            return [src, e.sat ? 'satisfatível' : 'insatisfatível', e.vars, e.clauses, e.decisions, e.conflicts].map(String);
          });
          return new Table(['fórmula', 'resultado', 'variáveis', 'cláusulas', 'decisões', 'conflitos'], rows);
        }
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

  bigOp(node, scope) {
    const pairs = this.comprehension(node.arg, scope);
    const num = (g, v, neutral) => {
      if (g === true) return v;
      const t = g instanceof Node ? app('ite', { k: 'node', n: g }, termOf(v), { k: 'num', v: neutral }) : null;
      if (v instanceof SymInt) return setTerm(BV.ite(g, v, neutral), t);
      return setTerm(lift((gv, x) => (gv ? toNumber(x) : neutral), g, v), t);
    };
    switch (node.op) {
      case '⋀': return mkAnd(pairs.map(([v, g]) => mkImp(g, toLogic(v, node))));
      case '⋁': return mkOr(pairs.map(([v, g]) => mkAnd([g, toLogic(v, node)])));
      case 'Σ': return pairs.reduce((acc, [v, g]) => this.arith('+', acc, num(g, v, 0)), 0);
      case '∏': return pairs.reduce((acc, [v, g]) => this.arith('·', acc, num(g, v, 1)), 1);
      case '⋃': case '⋂': {
        if (pairs.some(([, g]) => g !== true)) {
          throw new LangError(`${node.op} sobre uma família que depende de incógnitas ainda não está disponível`, at(node));
        }
        const sets = pairs.map(([v]) => setArg(v, node));
        if (node.op === '⋃') return sets.reduce((a, b) => setOp('∪', a, b), FSet.from([]));
        if (sets.length === 0) throw new LangError('⋂ de uma família vazia', at(node));
        return sets.reduce((a, b) => setOp('∩', a, b));
      }
    }
    throw new LangError(`operador desconhecido ${node.op}`, at(node));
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
    if (op === '⊨') {
      const w = this.eval(node.left, scope);
      if (w instanceof World) return this.inWorld(w, node.right, scope);
      return Q.entails(Q.asFormula(w, '⊨'), Q.asFormula(this.eval(node.right, scope), '⊨'));
    }
    const a = this.eval(node.left, scope);
    const b = this.eval(node.right, scope);
    const L = (v) => setArg(v, node.left), R = (v) => setArg(v, node.right);
    switch (op) {
      case '↔': return mkIff(toLogic(a, node.left), toLogic(b, node.right));
      case '⊕': return mkXor(toLogic(a, node.left), toLogic(b, node.right));
      case '≡': return Q.equivalent(Q.asFormula(a, '≡'), Q.asFormula(b, '≡'));
      case '=': return setTerm(eqValues(a, b), app('=', termOf(a), termOf(b)));
      case '≠': return setTerm(mkNot(eqValues(a, b)), app('not', app('=', termOf(a), termOf(b))));
      case '∈': return member(a, b);
      case '∉': return mkNot(member(a, b));
      case '⊆': return subsetOf(L(a), R(b));
      case '⊇': return subsetOf(R(b), L(a));
      case '⊂': return mkAnd([subsetOf(L(a), R(b)), mkNot(subsetOf(R(b), L(a)))]);
      case '⊃': return mkAnd([subsetOf(R(b), L(a)), mkNot(subsetOf(L(a), R(b)))]);
      case '∪': case '∩': case '∖': case '△':
        return setOp(op, L(a), R(b));
      case '∘':
        if (a instanceof FuncTable && b instanceof FuncTable) {
          return composeFunc(a, b, (f, args) => this.apply(f, args, node));
        }
        if ((isRelationLike(a) || a instanceof FuncTable) && (isRelationLike(b) || b instanceof FuncTable)) {
          return composeRel(a, b); // função com relação: compõem-se os grafos
        }
        throw new LangError(`«∘» compõe duas funções finitas ou duas relações, não ${show(a)} e ${show(b)}`, at(node));
      case '^':
        if (isRelationLike(a)) {
          if (b === -1) return inverse(a);
          return powerRel(a, b);
        }
        if (a instanceof FuncTable) {
          if (b === -1) return inverseFunc(a);
          if (!Number.isInteger(b) || b < 1) throw new LangError('fⁿ está definida para n ≥ 1', at(node));
          let f = a;
          for (let i = 1; i < b; i++) f = composeFunc(a, f, (g, args) => this.apply(g, args, node));
          return f;
        }
        return this.arith('^', a, b);
    }
    if (ARITH[op] || COMPARE[op]) return this.arith(op, a, b);
    throw new LangError(`operador desconhecido ${op}`, at(node));
  }

  // venn(A ∖ (B ∪ C)): sombreia a região da expressão.  venn(A, B, C): põe os elementos.
  venn(node, scope) {
    const UNIVERSE = new Set(['U', 'universo', 'universe', '𝒰', 'Ω']);
    const setLike = (v) => v instanceof FSet || v instanceof SymSet || v instanceof PowerSet;
    if (node.args.length === 0) throw new LangError('venn espera uma expressão de conjuntos ou de 1 a 3 conjuntos', at(node));
    if (node.args.length > 1) {
      const names = [], sets = [];
      let universe = null;
      node.args.forEach((a, i) => {
        const v = this.eval(a, scope);
        if (!(v instanceof FSet)) throw new LangError(`venn: esperava um conjunto conhecido, não ${show(v)}`, at(a));
        const name = a.type === 'Ident' ? a.name : 'ABC'[names.length] ?? `S${i + 1}`;
        if (a.type === 'Ident' && UNIVERSE.has(a.name)) universe = v;
        else { names.push(name); sets.push(v); }
      });
      return D.vennElements(names, sets, universe);
    }
    const arg = node.args[0];
    const names = [];
    let usesUniverse = false;
    const walk = (n) => {
      if (!n || typeof n !== 'object') return;
      if (Array.isArray(n)) { n.forEach(walk); return; }
      if (n.type === 'Ident') {
        if (UNIVERSE.has(n.name)) { usesUniverse = true; return; }
        if (!names.includes(n.name) && setLike(scope.lookup(n.name))) names.push(n.name);
        return;
      }
      for (const [k, v] of Object.entries(n)) if (k !== 'span') walk(v);
    };
    walk(arg);
    if (names.length === 0) throw new LangError('venn: a expressão não usa nenhum conjunto definido', at(arg));
    if (names.length > 3) throw new LangError(`venn: a expressão usa ${names.length} conjuntos (${names.join(', ')}); o limite é 3`, at(arg));
    const k = names.length;
    const masks = Array.from({ length: 2 ** k }, (_, m) => m);
    const s = new Scope(scope);
    names.forEach((n, i) => s.define(n, FSet.from(masks.filter((m) => m >> i & 1))));
    for (const u of UNIVERSE) s.define(u, FSet.from(masks));
    const v = this.eval(arg, s);
    if (!(v instanceof FSet)) throw new LangError(`venn: a expressão deve dar um conjunto, não ${show(v)}`, at(arg));
    const src = this.source ? this.source.slice(arg.span.start, arg.span.end) : names.join(', ');
    return D.vennShade(names, v.values(), src);
  }

  // Aritmética e comparações, concretas ou com incógnitas.
  arith(op, a, b) { return annotate(this.arith0(op, a, b), op, a, b); }

  arith0(op, a, b) {
    // div, mod e ∣ com poucos valores possíveis: caso a caso sai mais barato que
    // introduzir quociente e resto
    const few = (v) => !isSymbolic(v) || (v instanceof SymInt ? v.hi - v.lo < 256 : sizeOf(v) <= 256);
    const divLike = op === 'div' || op === 'mod' || op === '∣';
    if (useBinary(a, b) && !(divLike && few(a) && few(b) && sizeOf(a) * sizeOf(b) <= 256 && !(isSymbolic(a) && isSymbolic(b)))) {
      switch (op) {
        case '+': return BV.add(a, b);
        case '-': return BV.sub(a, b);
        case '·': return BV.mul(a, b);
        case 'div': return BV.divmod(this.ctx, a, b)[0];
        case 'mod': return BV.divmod(this.ctx, a, b)[1];
        case '<': return BV.lt(a, b);
        case '>': return BV.lt(b, a);
        case '≤': return BV.le(a, b);
        case '≥': return BV.le(b, a);
        case '∣': return BV.divides(this.ctx, a, b);
        case '^':
          if (typeof b === 'number') return BV.pow(a, b);
          break;
        case '/':
          throw new LangError('«/» com incógnitas: use div (e mod para o resto)');
      }
    }
    if (ARITH[op]) return lift((x, y) => exact(op, toNumber(x), toNumber(y), ARITH[op](toNumber(x), toNumber(y))), a, b);
    return lift((x, y) => COMPARE[op](toNumber(x), toNumber(y)), a, b);
  }

  // W ⊨ φ: avalia φ com o universo e as constantes do mundo W. Num mundo conhecido
  // devolve o veredito (com testemunha de ∃ ou contraexemplo de ∀); num mundo
  // desconhecido, a fórmula.
  inWorld(w, rhs, scope) {
    const s = new Scope(scope);
    s.define('universo', universeOf(w));
    s.define('universe', universeOf(w));
    for (const o of w.objects) s.define(o.name, o);
    if (!isSymbolic(w) && rhs.type === 'Quant') {
      const r = this.withWitness(rhs, s);
      if (r) return r;
    }
    const f = Q.asFormula(this.eval(rhs, s), '⊨');
    return f === true || f === false ? new Verdict('world', f) : f;
  }

  withWitness(node, scope, kind = 'world') {
    const isAll = node.q === '∀';
    // ∀x ∀y φ: a testemunha (ou o contraexemplo) dá valores a x e a y
    let binders = node.binders, body = node.body;
    while (body.type === 'Quant' && body.q === node.q) { binders = binders.concat(body.binders); body = body.body; }
    const names = binders.flatMap((g) => g.patterns.flatMap((p) => p.names));
    let witness = null, symbolic = false;
    this.bindGroups(binders, 0, scope, true, (s, guard) => {
      if (witness || symbolic) return;
      const v = toLogic(this.eval(body, s), body);
      if (v instanceof Node || guard !== true) { symbolic = true; return; }
      if (v === !isAll) witness = names.map((n) => [n, show(s.lookup(n))]);
    });
    if (symbolic) return null;
    return new Verdict(kind, isAll ? !witness : !!witness, null,
      { witness, witnessTitle: isAll ? 'contraexemplo' : 'testemunha' });
  }

  apply(fn, args, node) {
    if (fn instanceof Closure) {
      if (args.length !== fn.params.length) {
        throw new LangError(`${fn.name} espera ${fn.params.length} argumento(s), recebeu ${args.length}`, at(node));
      }
      const prim = args.every((a) => typeof a === 'number' || typeof a === 'string' || typeof a === 'boolean');
      const memoKey = prim ? `${this.generation ?? 0}|${args.map((a) => typeof a + ':' + a).join(',')}` : null;
      if (memoKey !== null && fn.memo.has(memoKey)) return fn.memo.get(memoKey);
      const clause = fn.clauses.find((c) => c.params.every((p, i) => typeof p === 'string' || args[i] === p.value));
      if (!clause) {
        const shown = args.map((a) => show(a)).join(', ');
        throw new LangError(`${fn.name}(${shown}) não está definida: nenhum dos casos se aplica` +
          (fn.complete ? '' : ` (falta o caso geral, como ${fn.name}(n) ≔ …)`), at(node));
      }
      const s = new Scope(fn.scope);
      clause.params.forEach((p, i) => { if (typeof p === 'string') s.define(p, args[i]); });
      this.depth = (this.depth ?? 0) + 1;
      try {
        if (this.depth > 5000) throw new LangError(`recursão profunda demais em ${fn.name} (falta um caso base?)`, at(node));
        const v = this.eval(clause.body, s);
        if (memoKey !== null && fn.memo.size < 100000) fn.memo.set(memoKey, v);
        return v;
      } finally { this.depth--; }
    }
    if (fn instanceof Builtin) return fn.fn(args, node);
    if (fn instanceof FuncTable) return applyTable(fn, args);
    // um conjunto de pares usado como função: f(a) = o único b com (a, b) ∈ f
    if (args.length === 1 && fn instanceof FSet && !isSymbolic(args[0])) {
      const r = lookupPairs(fn, args[0]);
      if (r !== undefined) return r;
    }
    // um conjunto usado como predicado: R(a, b) ⟺ (a, b) ∈ R
    if (isRelationLike(fn)) return member(args.length === 1 ? args[0] : new Tuple(args), fn);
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

  // Percorre os grupos "padrões ∈ conjunto", chamando k(escopo, guarda).
  bindGroups(groups, i, scope, guard, k) {
    if (i === groups.length) { k(scope, guard); return; }
    const g = groups[i];
    let domain;
    if (g.set === null) {
      domain = scope.lookup('universo');
      if (domain === undefined) {
        throw new LangError('quantificador sem domínio: escreva ∀ x ∈ A, defina universo ≔ …, ou avalie num mundo (W ⊨ φ)');
      }
    } else domain = this.eval(g.set, scope);
    const elems = guardedElements(domain, g.set);
    const loop = (j, s, gd) => {
      if (j === g.patterns.length) { this.bindGroups(groups, i + 1, s, gd, k); return; }
      for (const [e, l] of elems) {
        const gd2 = mkAnd([gd, l]);
        if (gd2 === false) continue;
        const s2 = new Scope(s);
        this.bind(s2, g.patterns[j], e, g.set);
        loop(j + 1, s2, gd2);
      }
    };
    loop(0, scope, guard);
  }

  // Pares [valor, guarda] de uma compreensão.
  comprehension(node, scope) {
    const out = [];
    const step = (i, s, guard) => {
      if (i === node.clauses.length) { out.push([this.eval(node.head, s), guard]); return; }
      const c = node.clauses[i];
      if (c.kind === 'gen') {
        this.bindGroups([c], 0, s, guard, (s2, g2) => step(i + 1, s2, g2));
        return;
      }
      const g2 = mkAnd([guard, toLogic(this.eval(c.cond, s), c.cond)]);
      if (g2 !== false) step(i + 1, s, g2);
    };
    step(0, scope, true);
    return out;
  }
}
