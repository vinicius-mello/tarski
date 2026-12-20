// Exportação de um problema do Tarski para SMT-LIB2 ou z3py.
//
// As incógnitas viram declarações do z3 sempre que possível:
//   p : 𝔹                 → Bool
//   x : A (A ⊆ ℤ)         → Int, com a restrição x ∈ A
//   f : A → B (ℤ → ℤ)     → função Int… → Int, com f(a) ∈ B
//   S : 𝒫(U), mundos, …   → uma Bool por átomo ("2 ∈ S"), com as restrições do Tarski
// As fórmulas usam a expressão de origem (x + y, x mod 3, …) quando o avaliador a
// registrou; senão, o circuito lógico. Subfórmulas compartilhadas viram definições.
import { LangError } from '../lang/errors.js';
import { Node } from '../logic/circuit.js';
import { Tuple, show } from '../runtime/values.js';
import { termOf } from './terms.js';

const MAX_OUTPUT = 4_000_000;

const isIntValue = (v) => Number.isSafeInteger(v);
const isIntArg = (v) => isIntValue(v) || (v instanceof Tuple && v.items.every(isIntValue));
const argList = (v) => (v instanceof Tuple ? v.items : [v]);

// ---------- representação intermediária ----------
// { k: 'num', v } | { k: 'bool', v } | { k: 'sym', s } | { k: 'call', s, args } |
// { k: 'app', op, args } | { k: 'ref', name }

class Exporter {
  constructor() {
    this.decls = new Map();     // nome → { kind: 'bool' | 'int' | 'fun', arity }
    this.asserts = [];          // restrições de domínio (IR)
    this.defs = [];             // [nome, IR] de subfórmulas compartilhadas
    this.memo = new Map();      // id do nó → IR
    this.refs = new Map();      // id do nó → número de usos
    this.unknowns = new Map();  // incógnita → modo
    this.atomNames = new Map(); // id do nó-variável → nome da Bool
    this.usedNames = new Set();
    this.comments = [];
  }

  // nome válido e único para uma incógnita ou átomo
  name(base) {
    let s = base.normalize('NFD').replace(/[̀-ͯ]/g, '').replace(/[^A-Za-z0-9_]/g, '_').replace(/^(?=\d)/, '_') || 'v';
    if (/^_+$/.test(s)) s = 'v' + s;
    let n = s, i = 2;
    while (this.usedNames.has(n)) n = `${s}_${i++}`;
    this.usedNames.add(n);
    return n;
  }

  // modo de exportação de uma incógnita
  mode(u) {
    if (this.unknowns.has(u)) return this.unknowns.get(u);
    let m;
    if (u.kind === 'bool') m = { kind: 'bool', sym: this.name(u.name) };
    else if (u.kind === 'enum' && u.domain.values().every(isIntValue)) m = { kind: 'int', sym: this.name(u.name), domain: u.domain.values() };
    else if (u.kind === 'int' || u.kind === 'aux') m = { kind: 'int', sym: this.name(u.kind === 'aux' ? 'aux' : u.name), lo: u.value.lo, hi: u.value.hi };
    else if (u.kind === 'func' && u.dom.values().every(isIntArg) && u.cod.values().every((v) => isIntValue(v) || typeof v === 'boolean')) {
      const boolCod = u.cod.values().every((v) => typeof v === 'boolean');
      const intCod = u.cod.values().every(isIntValue);
      if (boolCod || intCod) {
        m = { kind: 'fun', sym: this.name(u.name), arity: argList(u.dom.values()[0]).length, cod: boolCod ? 'bool' : 'int', domain: u.cod.values() };
      } else m = { kind: 'atoms' };
    } else m = { kind: 'atoms' };
    this.unknowns.set(u, m);
    this.declare(u, m);
    return m;
  }

  declare(u, m) {
    if (m.kind === 'bool') this.decls.set(m.sym, { kind: 'bool' });
    if (m.kind === 'int') {
      this.decls.set(m.sym, { kind: 'int' });
      const x = { k: 'sym', s: m.sym };
      this.asserts.push(m.domain ? domainOf(x, m.domain) : range(x, m.lo, m.hi));
      if (u.kind === 'aux') this.comments.push(`${m.sym}: quociente ou resto auxiliar de div/mod`);
    }
    if (m.kind === 'fun') {
      this.decls.set(m.sym, { kind: 'fun', arity: m.arity, cod: m.cod });
      if (m.cod === 'int') {
        for (const d of u.dom.values()) {
          const call = { k: 'call', s: m.sym, args: argList(d).map((v) => ({ k: 'num', v })) };
          this.asserts.push(domainOf(call, m.domain));
        }
      }
    }
    if (m.kind === 'atoms') {
      // uma Bool por átomo; exatamente um em cada grupo
      for (const g of u.groups) this.asserts.push({ k: 'app', op: 'exactly-one', args: g.map((n) => this.atom(n)) });
    }
    if (u.constraint !== undefined && (m.kind === 'atoms' || u.kind === 'aux')) {
      this.asserts.push(this.formula(u.constraint));
    }
  }

  // termo de uma incógnita (ou de uma entrada de função)
  unkTerm(u, arg) {
    const m = this.mode(u);
    if (m.kind === 'bool' || m.kind === 'int') return { k: 'sym', s: m.sym };
    if (m.kind === 'fun') return { k: 'call', s: m.sym, args: argList(arg).map((v) => ({ k: 'num', v })) };
    return null;
  }

  atom(n) {
    let name = this.atomNames.get(n.id);
    if (!name) {
      const u = n.info.owner;
      name = this.name(n.info.elem !== undefined ? `${u.name}_${show(n.info.elem)}` : n.info.label);
      this.atomNames.set(n.id, name);
      this.decls.set(name, { kind: 'bool', label: n.info.label });
    }
    return { k: 'sym', s: name };
  }

  // um nó-variável do circuito
  variable(n) {
    const u = n.info.owner;
    const m = this.mode(u);
    if (m.kind === 'atoms') return this.atom(n);
    const base = this.unkTerm(u, n.info.arg);
    if (m.kind === 'bool' || (m.kind === 'fun' && m.cod === 'bool')) return base;
    if (n.info.bit !== undefined) {
      // bit i do complemento de dois de x, na largura w
      const w = n.info.width, i = n.info.bit;
      const u2 = { k: 'app', op: 'mod', args: [base, { k: 'num', v: 2 ** w }] };
      const sh = i === 0 ? u2 : { k: 'app', op: 'div', args: [u2, { k: 'num', v: 2 ** i }] };
      return { k: 'app', op: '=', args: [{ k: 'app', op: 'mod', args: [sh, { k: 'num', v: 2 }] }, { k: 'num', v: 1 }] };
    }
    return { k: 'app', op: '=', args: [base, { k: 'num', v: n.info.value }] };
  }

  // termo de origem → IR (null se usa algo que não se exporta em alto nível)
  term(t) {
    switch (t.k) {
      case 'num': return t;
      case 'bool': return t;
      case 'unk': return this.unkTerm(t.u, t.arg);
      case 'node': return this.build(t.n);
      case 'app': {
        const args = t.args.map((a) => this.term(a));
        if (args.some((a) => a === null)) return null;
        if (t.op === 'divides') {
          // a ∣ b  ⇔  (a = 0 ∧ b = 0) ∨ (a ≠ 0 ∧ b mod a = 0)
          const [a, b] = args;
          const zero = { k: 'num', v: 0 };
          if (a.k === 'num' && a.v !== 0) return { k: 'app', op: '=', args: [{ k: 'app', op: 'mod', args: [b, a] }, zero] };
          return {
            k: 'app', op: 'or', args: [
              { k: 'app', op: 'and', args: [{ k: 'app', op: '=', args: [a, zero] }, { k: 'app', op: '=', args: [b, zero] }] },
              { k: 'app', op: 'and', args: [{ k: 'app', op: 'not', args: [{ k: 'app', op: '=', args: [a, zero] }] }, { k: 'app', op: '=', args: [{ k: 'app', op: 'mod', args: [b, a] }, zero] }] },
            ],
          };
        }
        return { k: 'app', op: t.op, args };
      }
    }
    return null;
  }

  // circuito → IR, contando usos para compartilhar
  count(v) {
    if (!(v instanceof Node)) return;
    const c = (this.refs.get(v.id) ?? 0) + 1;
    this.refs.set(v.id, c);
    if (c > 1) return;
    const t = termOf(v);
    if (t && this.termOk(t)) { this.countTerm(t); return; }
    for (const a of v.args) this.count(a);
  }

  countTerm(t) {
    if (t.k === 'node') this.count(t.n);
    else if (t.k === 'app') t.args.forEach((a) => this.countTerm(a));
  }

  termOk(t) {
    if (t.k === 'node') return true;
    if (t.k === 'unk') return this.mode(t.u).kind !== 'atoms';
    if (t.k === 'app') return t.args.every((a) => this.termOk(a));
    return true;
  }

  formula(v) {
    if (v === true || v === false) return { k: 'bool', v };
    this.count(v);
    return this.build(v);
  }

  build(v) {
    if (v === true || v === false) return { k: 'bool', v };
    if (this.memo.has(v.id)) return this.memo.get(v.id);
    let ir = null;
    const t = termOf(v);
    if (t && this.termOk(t)) ir = this.term(t);
    if (!ir) {
      if (v.op === 'var') ir = this.variable(v);
      else {
        const op = { not: 'not', and: 'and', or: 'or', imp: '=>', iff: '=', xor: 'xor' }[v.op];
        const args = v.args.map((a) => this.build(a));
        const flat = (op === 'and' || op === 'or') ? args.flatMap((a) => (a.k === 'app' && a.op === op ? a.args : [a])) : args;
        ir = { k: 'app', op, args: flat };
      }
    }
    if ((this.refs.get(v.id) ?? 0) > 1 && v.op !== 'var' && ir.k === 'app') {
      const name = this.name(`t${this.defs.length + 1}`);
      this.defs.push([name, ir]);
      ir = { k: 'ref', name };
    }
    this.memo.set(v.id, ir);
    return ir;
  }
}

function range(x, lo, hi) {
  return { k: 'app', op: 'and', args: [{ k: 'app', op: '<=', args: [{ k: 'num', v: lo }, x] }, { k: 'app', op: '<=', args: [x, { k: 'num', v: hi }] }] };
}

function domainOf(x, values) {
  const sorted = [...values].sort((a, b) => a - b);
  const contiguous = sorted.every((v, i) => i === 0 || v === sorted[i - 1] + 1);
  if (contiguous) return range(x, sorted[0], sorted[sorted.length - 1]);
  return { k: 'app', op: 'or', args: sorted.map((v) => ({ k: 'app', op: '=', args: [x, { k: 'num', v }] })) };
}

// ---------- SMT-LIB2 ----------
const SMT_OP = { neg: '-', abs: 'abs', ite: 'ite' };

function smt(ir) {
  switch (ir.k) {
    case 'num': return ir.v < 0 ? `(- ${-ir.v})` : String(ir.v);
    case 'bool': return ir.v ? 'true' : 'false';
    case 'sym': return ir.s;
    case 'ref': return ir.name;
    case 'call': return `(${ir.s} ${ir.args.map(smt).join(' ')})`;
    case 'app': {
      if (ir.op === 'exactly-one') {
        const a = ir.args.map(smt);
        return `((_ pbeq 1 ${a.map(() => '1').join(' ')}) ${a.join(' ')})`;
      }
      if ((ir.op === 'and' || ir.op === 'or') && ir.args.length === 0) return ir.op === 'and' ? 'true' : 'false';
      if ((ir.op === 'and' || ir.op === 'or') && ir.args.length === 1) return smt(ir.args[0]);
      return `(${SMT_OP[ir.op] ?? ir.op} ${ir.args.map(smt).join(' ')})`;
    }
  }
  throw new Error('IR desconhecida');
}

function toSMT(ex, main, header) {
  const out = [...header.map((l) => `; ${l}`), '(set-option :produce-models true)'];
  for (const c of ex.comments) out.push(`; ${c}`);
  for (const [name, d] of ex.decls) {
    if (d.label) out.push(`; ${name}: «${d.label}»`);
    if (d.kind === 'bool') out.push(`(declare-const ${name} Bool)`);
    else if (d.kind === 'int') out.push(`(declare-const ${name} Int)`);
    else out.push(`(declare-fun ${name} (${Array(d.arity).fill('Int').join(' ')}) ${d.cod === 'bool' ? 'Bool' : 'Int'})`);
  }
  for (const [name, ir] of ex.defs) out.push(`(define-fun ${name} () Bool ${smt(ir)})`);
  for (const a of ex.asserts) out.push(`(assert ${smt(a)})`);
  out.push(`(assert ${smt(main)})`, '(check-sat)', '(get-model)');
  return out.join('\n');
}


// ---------- z3py ----------
// precedência do Python: comparações < + − < * / % < − unário
const PREC = { '<': 1, '<=': 1, '>': 1, '>=': 1, '=': 1, '+': 2, '-': 2, '*': 3, div: 3, mod: 3, neg: 4 };
const PYOP = { '=': '==', div: '/', mod: '%' };

function py(ir, ctx = 0) {
  switch (ir.k) {
    case 'num': return String(ir.v);
    case 'bool': return ir.v ? 'True' : 'False';
    case 'sym': return ir.s;
    case 'ref': return ir.name;
    case 'call': return `${ir.s}(${ir.args.map((x) => py(x)).join(', ')})`;
    case 'app': {
      const a = ir.args;
      switch (ir.op) {
        case 'and': return a.length === 0 ? 'True' : a.length === 1 ? py(a[0], ctx) : `And(${a.map((x) => py(x)).join(', ')})`;
        case 'or': return a.length === 0 ? 'False' : a.length === 1 ? py(a[0], ctx) : `Or(${a.map((x) => py(x)).join(', ')})`;
        case 'not': return `Not(${py(a[0])})`;
        case '=>': return `Implies(${py(a[0])}, ${py(a[1])})`;
        case 'xor': return `Xor(${py(a[0])}, ${py(a[1])})`;
        case 'exactly-one': return `PbEq([${a.map((x) => `(${py(x)}, 1)`).join(', ')}], 1)`;
        case 'abs': return `Abs(${py(a[0])})`;
        case 'ite': return `If(${a.map((x) => py(x)).join(', ')})`;
      }
      const p = PREC[ir.op];
      let s;
      if (ir.op === 'neg') s = `-${py(a[0], p)}`;
      else if (p === 1) s = `${py(a[0], p + 1)} ${PYOP[ir.op] ?? ir.op} ${py(a[1], p + 1)}`;
      else s = a.map((x, i) => py(x, i === 0 ? p : p + 1)).join(` ${PYOP[ir.op] ?? ir.op} `);
      return p < ctx ? `(${s})` : s;
    }
  }
  throw new Error('IR desconhecida');
}

function toPy(ex, main, header) {
  const out = [...header.map((l) => `# ${l}`), 'from z3 import *', ''];
  for (const c of ex.comments) out.push(`# ${c}`);
  for (const [name, d] of ex.decls) {
    const label = d.label ? `  # «${d.label}»` : '';
    if (d.kind === 'bool') out.push(`${name} = Bool(${JSON.stringify(d.label ?? name)})${label}`);
    else if (d.kind === 'int') out.push(`${name} = Int('${name}')`);
    else out.push(`${name} = Function('${name}', ${Array(d.arity).fill('IntSort()').join(', ')}, ${d.cod === 'bool' ? 'BoolSort()' : 'IntSort()'})`);
  }
  if (ex.defs.length) out.push('', '# subfórmulas usadas mais de uma vez');
  for (const [name, ir] of ex.defs) out.push(`${name} = ${py(ir)}`);
  out.push('', 's = Solver()');
  for (const a of ex.asserts) out.push(`s.add(${py(a)})`);
  out.push(`s.add(${py(main)})`, '', 'r = s.check()', 'print(r)', 'if r == sat:', '    print(s.model())');
  return out.join('\n');
}

export function exportFormula(f, lang, source) {
  const ex = new Exporter();
  const main = ex.formula(f);
  const header = [`gerado pelo Tarski${source ? ` a partir de: ${source.replace(/\s+/g, ' ')}` : ''}`,
    'satisfatível (sat) ⇔ a fórmula tem modelo; para validade, exporte a negação'];
  const text = lang === 'smt' ? toSMT(ex, main, header) : toPy(ex, main, header);
  if (text.length > MAX_OUTPUT) throw new LangError('a exportação ficou grande demais (mais de 4 MB)');
  return text;
}

export { show };
