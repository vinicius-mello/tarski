// Fórmulas proposicionais simbólicas como um grafo acíclico com compartilhamento
// (hash-consing). A estrutura que o usuário escreveu é preservada: p ∧ ¬¬p continua
// sendo p ∧ ¬¬p, para que a tabela-verdade mostre cada subfórmula. Só há
// simplificação quando um dos lados é uma constante (true/false do JavaScript).
//
// Um valor lógico é `true`, `false` ou um Node.
//   op: 'var' | 'not' | 'and' | 'or' | 'imp' | 'iff' | 'xor'

export class Node {
  constructor(id, op, args, info) {
    this.id = id;
    this.op = op;
    this.args = args;
    this.info = info; // só em 'var': { label, owner, ... }
  }
}

let nextId = 1;
const table = new Map();

function make(op, args) {
  const key = op + ':' + args.map((a) => a.id).join(',');
  let n = table.get(key);
  if (!n) {
    n = new Node(nextId++, op, args, null);
    table.set(key, n);
  }
  return n;
}

// Variáveis nunca são compartilhadas: cada chamada cria uma nova.
export function mkVar(info) {
  return new Node(nextId++, 'var', [], info);
}

export const isNode = (v) => v instanceof Node;
export const isLogical = (v) => v === true || v === false || v instanceof Node;

export function mkNot(a) {
  if (a === true) return false;
  if (a === false) return true;
  return make('not', [a]);
}

export function mkAnd(list) {
  const args = [];
  for (const a of list) {
    if (a === false) return false;
    if (a === true) continue;
    args.push(a);
  }
  if (args.length === 0) return true;
  if (args.length === 1) return args[0];
  return make('and', args);
}

export function mkOr(list) {
  const args = [];
  for (const a of list) {
    if (a === true) return true;
    if (a === false) continue;
    args.push(a);
  }
  if (args.length === 0) return false;
  if (args.length === 1) return args[0];
  return make('or', args);
}

export function mkImp(a, b) {
  if (a === false || b === true) return true;
  if (a === true) return b;
  if (b === false) return mkNot(a);
  return make('imp', [a, b]);
}

export function mkIff(a, b) {
  if (a === true) return b;
  if (b === true) return a;
  if (a === false) return mkNot(b);
  if (b === false) return mkNot(a);
  return make('iff', [a, b]);
}

export function mkXor(a, b) {
  if (a === false) return b;
  if (b === false) return a;
  if (a === true) return mkNot(b);
  if (b === true) return mkNot(a);
  return make('xor', [a, b]);
}

// Variáveis ('var') que aparecem em v, na ordem de criação.
export function support(v) {
  const vars = new Map();
  if (!(v instanceof Node)) return [];
  const seen = new Set();
  const stack = [v];
  while (stack.length) {
    const n = stack.pop();
    if (seen.has(n.id)) continue;
    seen.add(n.id);
    if (n.op === 'var') vars.set(n.id, n);
    else for (const a of n.args) stack.push(a);
  }
  return [...vars.values()].sort((a, b) => a.id - b.id);
}

// Subfórmulas (exceto variáveis) em pós-ordem, sem repetição.
export function subformulas(v) {
  const out = [];
  const seen = new Set();
  const visit = (n) => {
    if (!(n instanceof Node) || seen.has(n.id)) return;
    seen.add(n.id);
    for (const a of n.args) visit(a);
    if (n.op !== 'var') out.push(n);
  };
  visit(v);
  return out;
}

// Avalia v numa valoração: assign(varNode) → boolean.
export function evaluate(v, assign, memo = new Map()) {
  if (v === true || v === false) return v;
  if (memo.has(v.id)) return memo.get(v.id);
  let r;
  const ev = (a) => evaluate(a, assign, memo);
  switch (v.op) {
    case 'var': r = assign(v); break;
    case 'not': r = !ev(v.args[0]); break;
    case 'and': r = v.args.every(ev); break;
    case 'or': r = v.args.some(ev); break;
    case 'imp': r = !ev(v.args[0]) || ev(v.args[1]); break;
    case 'iff': r = ev(v.args[0]) === ev(v.args[1]); break;
    case 'xor': r = ev(v.args[0]) !== ev(v.args[1]); break;
    default: throw new Error(`operador desconhecido ${v.op}`);
  }
  memo.set(v.id, r);
  return r;
}

// ---------- impressão ----------
// Estilo dos livros: conectivos binários aninhados sempre levam parênteses,
// exceto sequências do mesmo ∧ ou ∨ (p ∧ q ∧ r). A negação dispensa parênteses
// sobre átomos e outras negações.
const SYM = { and: ' ∧ ', or: ' ∨ ', imp: ' → ', iff: ' ↔ ', xor: ' ⊕ ' };

export function formatFormula(v) {
  if (v === true) return '⊤';
  if (v === false) return '⊥';
  const go = (n, parentOp) => {
    if (n.op === 'var') {
      const s = n.info.label;
      return n.info.compound && parentOp ? `(${s})` : s;
    }
    if (n.op === 'not') return '¬' + go(n.args[0], 'not');
    const s = n.args.map((a) => go(a, n.op)).join(SYM[n.op]);
    const flat = n.op === parentOp && (n.op === 'and' || n.op === 'or');
    return parentOp && !flat ? `(${s})` : s;
  };
  return go(v, null);
}
