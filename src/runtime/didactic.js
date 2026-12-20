// Modos didáticos: formas normais passo a passo, árvore do DPLL e fecho iterado.
import { LangError } from '../lang/errors.js';
import { Node } from '../logic/circuit.js';
import { Derivation, Table, Diagram, FSet, show } from './values.js';
import { composeRel, setOp } from './sets.js';

// ---------- árvores de fórmula ----------
// { t: 'var', name, compound } | { t: 'const', v } | { t: 'not', a } |
// { t: 'and' | 'or', args } | { t: 'imp' | 'iff' | 'xor', a, b }
function toTree(v) {
  if (v === true || v === false) return { t: 'const', v };
  if (!(v instanceof Node)) throw new LangError(`esperava uma fórmula, não ${show(v)}`);
  switch (v.op) {
    case 'var': return { t: 'var', name: v.info.label, compound: !!v.info.compound };
    case 'not': return { t: 'not', a: toTree(v.args[0]) };
    case 'and': case 'or': return nary(v.op, v.args.map(toTree));
    default: return { t: v.op, a: toTree(v.args[0]), b: toTree(v.args[1]) };
  }
}

const SYM = { and: ' ∧ ', or: ' ∨ ', imp: ' → ', iff: ' ↔ ', xor: ' ⊕ ' };

export function fmt(t, parent = null) {
  switch (t.t) {
    case 'const': return t.v ? '⊤' : '⊥';
    case 'var': return t.compound && parent ? `(${t.name})` : t.name;
    case 'not': return '¬' + fmt(t.a, 'not');
    default: {
      const parts = t.args ? t.args : [t.a, t.b];
      const s = parts.map((x) => fmt(x, t.t)).join(SYM[t.t]);
      const flat = t.t === parent && (t.t === 'and' || t.t === 'or');
      return parent && !flat ? `(${s})` : s;
    }
  }
}

const size = (t) => (t.args ? 1 + t.args.reduce((s, x) => s + size(x), 0)
  : t.a ? 1 + size(t.a) + (t.b ? size(t.b) : 0) : 1);
const key = (t) => fmt(t);
const isLit = (t) => t.t === 'var' || (t.t === 'not' && t.a.t === 'var');
const not = (a) => ({ t: 'not', a });
const nary = (op, args) => {
  const flat = [];
  for (const x of args) if (x.t === op) flat.push(...x.args); else flat.push(x);
  return flat.length === 1 ? flat[0] : { t: op, args: flat };
};

// Reescreve de cima para baixo; `rule` devolve a nova subárvore (e não se desce nela)
// ou null (e desce-se nos filhos).
function rewrite(t, rule, laws) {
  const r = rule(t, laws);
  if (r) return r;
  if (t.args) return nary(t.t, t.args.map((x) => rewrite(x, rule, laws)));
  if (t.t === 'not') return not(rewrite(t.a, rule, laws));
  if (t.a) return { t: t.t, a: rewrite(t.a, rule, laws), b: rewrite(t.b, rule, laws) };
  return t;
}

const RULES = {
  iff: (t, laws) => {
    if (t.t === 'iff') { laws.add('φ ↔ ψ ≡ (φ → ψ) ∧ (ψ → φ)'); return { t: 'and', args: [{ t: 'imp', a: t.a, b: t.b }, { t: 'imp', a: t.b, b: t.a }] }; }
    if (t.t === 'xor') { laws.add('φ ⊕ ψ ≡ (φ ∧ ¬ψ) ∨ (¬φ ∧ ψ)'); return { t: 'or', args: [{ t: 'and', args: [t.a, not(t.b)] }, { t: 'and', args: [not(t.a), t.b] }] }; }
    return null;
  },
  imp: (t, laws) => {
    if (t.t === 'imp') { laws.add('φ → ψ ≡ ¬φ ∨ ψ'); return nary('or', [not(t.a), t.b]); }
    return null;
  },
  neg: (t, laws) => {
    if (t.t !== 'not') return null;
    const a = t.a;
    if (a.t === 'not') { laws.add('dupla negação'); return a.a; }
    if (a.t === 'and') { laws.add('De Morgan'); return nary('or', a.args.map(not)); }
    if (a.t === 'or') { laws.add('De Morgan'); return nary('and', a.args.map(not)); }
    if (a.t === 'const') { laws.add('¬⊤ ≡ ⊥, ¬⊥ ≡ ⊤'); return { t: 'const', v: !a.v }; }
    return null;
  },
};

function distribute(outer, inner) {
  return (t, laws) => {
    if (t.t !== outer) return null;
    const i = t.args.findIndex((x) => x.t === inner);
    if (i < 0) return null;
    laws.add(outer === 'or' ? 'distributividade de ∨ sobre ∧' : 'distributividade de ∧ sobre ∨');
    const before = t.args.slice(0, i), after = t.args.slice(i + 1);
    return nary(inner, t.args[i].args.map((b) => nary(outer, [...before, b, ...after])));
  };
}

// Simplificações de uma forma normal, em etapas: constantes, idempotência,
// complementares e absorção. A forma é vista como grupos (cláusulas) de literais.
function groupsOf(t, outer, inner) {
  return (t.t === outer ? t.args : [t]).map((g) => (g.t === inner ? g.args : [g]));
}
const fromGroups = (gs, outer, inner) => nary(outer, gs.map((g) => nary(inner, g)));

function tidyStages(outer, inner) {
  const unit = outer === 'and'; // ⊤ é neutro de ∧ (FNC); ⊥ de ∨ (FND)
  const T = (v) => ({ t: 'const', v });
  const wrap = (fn) => (t, laws) => {
    if (t.t === 'const') return t;
    const gs = fn(groupsOf(t, outer, inner), laws);
    if (gs === null) return t;
    if (gs.length === 0) return T(unit);
    if (gs.some((g) => g.length === 0)) return T(!unit);
    return fromGroups(gs, outer, inner);
  };
  return [
    wrap((gs, laws) => gs.flatMap((g) => {
      if (g.some((x) => x.t === 'const' && x.v === !unit)) { laws.add(unit ? 'φ ∨ ⊤ ≡ ⊤' : 'φ ∧ ⊥ ≡ ⊥'); return []; }
      if (g.some((x) => x.t === 'const')) { laws.add(unit ? 'φ ∨ ⊥ ≡ φ' : 'φ ∧ ⊤ ≡ φ'); return [g.filter((x) => x.t !== 'const')]; }
      return [g];
    })),
    wrap((gs, laws) => gs.map((g) => {
      const m = new Map(g.map((x) => [key(x), x]));
      if (m.size < g.length) laws.add(unit ? 'idempotência: φ ∨ φ ≡ φ' : 'idempotência: φ ∧ φ ≡ φ');
      return [...m.values()];
    })),
    wrap((gs, laws) => gs.filter((g) => {
      const ks = new Set(g.map(key));
      const comp = g.some((x) => x.t === 'not' && ks.has(key(x.a)));
      if (comp) laws.add(unit ? 'φ ∨ ¬φ ≡ ⊤ e ψ ∧ ⊤ ≡ ψ' : 'φ ∧ ¬φ ≡ ⊥ e ψ ∨ ⊥ ≡ ψ');
      return !comp;
    })),
    wrap((gs, laws) => {
      const ks = gs.map((g) => new Set(g.map(key)));
      return gs.filter((g, i) => {
        const j = ks.findIndex((k, j2) => j2 !== i && [...k].every((x) => ks[i].has(x)) && (k.size < ks[i].size || j2 < i));
        if (j >= 0) laws.add(ks[j].size < ks[i].size ? (unit ? 'absorção: φ ∧ (φ ∨ ψ) ≡ φ' : 'absorção: φ ∨ (φ ∧ ψ) ≡ φ') : 'idempotência');
        return j < 0;
      });
    }),
  ];
}

const MAX_SIZE = 600;

export function normalFormSteps(f, kind) {
  let t = toTree(f);
  const [outer, inner] = kind === 'fnc' ? ['and', 'or'] : ['or', 'and'];
  const steps = [{ expr: fmt(t), law: '' }];
  const step = (fn) => {
    for (;;) {
      const laws = new Set();
      const n = fn(t, laws);
      if (laws.size === 0 || key(n) === key(t)) return;
      if (size(n) > MAX_SIZE) {
        throw new LangError('a fórmula ficou grande demais para mostrar passo a passo; tente fnc/fnd');
      }
      t = n;
      steps.push({ expr: fmt(t), law: [...laws].join('; ') });
    }
  };
  step((x, laws) => rewrite(x, RULES.iff, laws));
  step((x, laws) => rewrite(x, RULES.imp, laws));
  step((x, laws) => rewrite(x, RULES.neg, laws));
  step((x, laws) => rewrite(x, distribute(inner, outer), laws));
  for (const stage of tidyStages(outer, inner)) step(stage);
  const title = kind === 'fnc' ? 'forma normal conjuntiva' : 'forma normal disjuntiva';
  return { derivation: new Derivation(steps, title), tree: t };
}

// ---------- DPLL ----------
function clausesOf(t) {
  if (t.t === 'const') return t.v ? [] : [[]];
  const groups = t.t === 'and' ? t.args : [t];
  return groups.map((g) => (g.t === 'or' ? g.args : [g]).map((l) => {
    if (l.t === 'var') return [l.name, true];
    if (l.t === 'not' && l.a.t === 'var') return [l.a.name, false];
    throw new Error('cláusula inesperada');
  }));
}

const litText = ([n, v]) => (v ? n : `¬${n}`);
const clauseText = (c) => (c.length === 0 ? '□' : c.length === 1 ? litText(c[0]) : `(${c.map(litText).join(' ∨ ')})`);
const VF = (b) => (b ? 'V' : 'F');

export function dpll(f) {
  const { tree } = normalFormSteps(f, 'fnc');
  const clauses = clausesOf(tree);
  const order = [];
  for (const c of clauses) for (const [n] of c) if (!order.includes(n)) order.push(n);
  let count = 0;
  const solve = (assign, decision) => {
    if (++count > 300) throw new LangError('a árvore do DPLL passou de 300 nós; use uma fórmula menor');
    const node = { decision, units: [], children: [], status: null, conflict: null };
    assign = new Map(assign);
    if (decision) assign.set(decision[0], decision[1]);
    for (;;) {
      let unit = null, conflict = -1, open = 0;
      for (let i = 0; i < clauses.length && conflict < 0; i++) {
        const c = clauses[i];
        if (c.some(([n, v]) => assign.get(n) === v)) continue;
        const free = c.filter(([n]) => !assign.has(n));
        if (free.length === 0) conflict = i;
        else { open++; if (free.length === 1 && !unit) unit = [free[0], i]; }
      }
      if (conflict >= 0) { node.status = 'conflict'; node.conflict = conflict; return node; }
      if (open === 0) { node.status = 'sat'; node.model = new Map(assign); return node; }
      if (!unit) break;
      const [[n, v], i] = unit;
      assign.set(n, v);
      node.units.push([n, v, i]);
    }
    // decide a primeira variável (na ordem de aparição) que está numa cláusula aberta
    const open = clauses.filter((c) => !c.some(([m, v]) => assign.get(m) === v));
    const x = order.find((n) => !assign.has(n) && open.some((c) => c.some(([m]) => m === n)));
    for (const val of [true, false]) {
      const child = solve(assign, [x, val]);
      node.children.push(child);
      if (child.status === 'sat') { node.status = 'sat'; return node; }
    }
    node.status = 'unsat';
    return node;
  };
  const root = solve(new Map(), null);
  return { clauses, root };
}

// ---------- fecho transitivo iterado ----------
export function closureSteps(R) {
  if (!(R instanceof FSet)) throw new LangError(`fecho_passos espera uma relação conhecida, não ${show(R)}`);
  const rows = [];
  let power = R, union = R;
  rows.push(['1', show(R), show(R), show(R)]);
  for (let k = 2; k <= 64; k++) {
    power = composeRel(R, power);
    const next = setOp('∪', union, power);
    const novos = setOp('∖', next, union);
    rows.push([String(k), show(power), show(next), novos.size ? show(novos) : '— (estabilizou)']);
    if (novos.size === 0) break;
    union = next;
  }
  return new Table(['k', 'Rᵏ', 'R ∪ R² ∪ … ∪ Rᵏ', 'pares novos'], rows,
    `fecho transitivo: R⁺ = ${show(union)}`);
}

export { clauseText, litText, VF };
