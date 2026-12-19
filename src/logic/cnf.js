// Tradução de fórmulas (circuit.js) para cláusulas, pela codificação de Tseitin.
// As fórmulas afirmadas no topo são desmontadas sem variáveis auxiliares sempre
// que possível: ∧ vira várias cláusulas, ∨ vira uma cláusula, ¬(a ∧ b) vira (¬a ∨ ¬b)…
import { Solver } from './sat.js';

export class Encoder {
  constructor() {
    this.solver = new Solver();
    this.varOf = new Map(); // id do nó → variável DIMACS
  }

  // Variável DIMACS de uma variável da fórmula (cria se preciso).
  atom(node) {
    let v = this.varOf.get(node.id);
    if (v === undefined) { v = this.solver.newVar(); this.varOf.set(node.id, v); }
    return v;
  }

  // Literal DIMACS equivalente ao nó (com definição de Tseitin para nós compostos).
  lit(node) {
    if (node === true || node === false) {
      // constante: uma variável fixada
      if (this.constVar === undefined) {
        this.constVar = this.solver.newVar();
        this.solver.addClause([this.constVar]);
      }
      return node ? this.constVar : -this.constVar;
    }
    if (node.op === 'not') return -this.lit(node.args[0]);
    if (node.op === 'var') return this.atom(node);
    let v = this.varOf.get(node.id);
    if (v !== undefined) return v;
    const a = node.args.map((x) => this.lit(x));
    v = this.solver.newVar();
    this.varOf.set(node.id, v);
    const add = (c) => this.solver.addClause(c);
    switch (node.op) {
      case 'and':
        for (const x of a) add([-v, x]);
        add([v, ...a.map((x) => -x)]);
        break;
      case 'or':
        for (const x of a) add([v, -x]);
        add([-v, ...a]);
        break;
      case 'imp': // v ↔ (¬a ∨ b)
        add([-v, -a[0], a[1]]); add([v, a[0]]); add([v, -a[1]]);
        break;
      case 'iff':
        add([-v, -a[0], a[1]]); add([-v, a[0], -a[1]]);
        add([v, a[0], a[1]]); add([v, -a[0], -a[1]]);
        break;
      case 'xor':
        add([-v, a[0], a[1]]); add([-v, -a[0], -a[1]]);
        add([v, -a[0], a[1]]); add([v, a[0], -a[1]]);
        break;
      default: throw new Error(`operador desconhecido ${node.op}`);
    }
    return v;
  }

  // Afirma que a fórmula é verdadeira (pos = true) ou falsa (pos = false).
  assert(node, pos = true) {
    if (node === true || node === false) {
      if (node !== pos) this.solver.addClause([]); // contradição: deixa o resolvedor inconsistente
      return;
    }
    switch (node.op) {
      case 'not': return this.assert(node.args[0], !pos);
      case 'and':
        if (pos) { for (const a of node.args) this.assert(a, true); return; }
        this.solver.addClause(node.args.map((a) => -this.lit(a)));
        return;
      case 'or':
        if (!pos) { for (const a of node.args) this.assert(a, false); return; }
        this.solver.addClause(node.args.map((a) => this.lit(a)));
        return;
      case 'imp':
        if (!pos) { this.assert(node.args[0], true); this.assert(node.args[1], false); return; }
        this.solver.addClause([-this.lit(node.args[0]), this.lit(node.args[1])]);
        return;
      default: {
        const l = this.lit(node);
        this.solver.addClause([pos ? l : -l]);
      }
    }
  }

  // Exatamente um dos nós-variável é verdadeiro.
  exactlyOne(nodes) {
    const vs = nodes.map((n) => this.atom(n));
    this.solver.addClause(vs);
    for (let i = 0; i < vs.length; i++) {
      for (let j = i + 1; j < vs.length; j++) this.solver.addClause([-vs[i], -vs[j]]);
    }
  }
}
