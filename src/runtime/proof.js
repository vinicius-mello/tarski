// Verificador de provas em dedução natural, no estilo de Fitch.
//
//   prova("
//     p → q        premissa
//     q → r        premissa
//     | p          hip
//     | q          →E 1, 3
//     | r          →E 2, 4
//     p → r        →I 3–5
//   ")
//
// Cada linha: barras «|» (uma por nível de subprova), a fórmula e a justificativa
// (regra e linhas citadas). A numeração é automática; «n.» no início é opcional e
// conferido. Linhas só com barras e traços (|----) são ignoradas, assim como
// comentários (# …). Uma subprova começa com uma hipótese («hip»); para ∀I começa
// com «[a]» (constante nova) e, para ∃E, com «[a] φ(a)  hip».
//
// As regras são puramente sintáticas (comparam a forma das fórmulas), exceto «taut»,
// que aceita qualquer consequência tautológica das linhas citadas e é conferida pelo
// resolvedor SAT: é a ponte entre a sintaxe e a semântica.
import { parse } from '../lang/parser.js';
import { LangError } from '../lang/errors.js';
import { Proof } from './values.js';
import { mkVar, mkNot, mkAnd, mkOr, mkImp, mkIff, mkXor } from '../logic/circuit.js';
import { Encoder } from '../logic/cnf.js';

// ---------- regras ----------
const RULES = [
  ['premissa', ['premissa', 'premissas', 'premise']],
  ['hip', ['hip', 'hipótese', 'hipotese', 'hyp', 'suposição']],
  ['reit', ['reit', 'reiteração', 'reiteracao']],
  ['∧I'], ['∧E'], ['∨I'], ['∨E'], ['→I'], ['→E'], ['↔I'], ['↔E'],
  ['¬I'], ['¬E', ['¬E', '⊥I']], ['⊥E', ['⊥E', 'explosão', 'explosao']], ['¬¬E'],
  ['RAA', ['RAA', 'PBC', 'absurdo']],
  ['∀I'], ['∀E'], ['∃I'], ['∃E'], ['=I'], ['=E'],
  ['TND', ['TND', 'LEM']], ['MT'],
  ['taut', ['taut', 'tautologia', 'TautCon']],
];
const RULE_OF = new Map();
for (const [name, aliases = [name]] of RULES) {
  for (const a of aliases) {
    const ascii = a.replace(/→/g, '->').replace(/↔/g, '<->').replace(/∧/g, '&').replace(/¬/g, '~');
    for (const v of new Set([a, ascii])) {
      RULE_OF.set(v.toLowerCase(), name);
    }
  }
}
// regras que fecham subprovas citam intervalos i–j
const RULE_NAMES = [...RULE_OF.keys()].sort((a, b) => b.length - a.length)
  .map((r) => r.replace(/[.*+?^${}()|[\]\\]/g, '\\$&'));
const JUST_RE = new RegExp(`(?:^|\\s)(${RULE_NAMES.join('|')})((?:\\s*[0-9]+(?:\\s*[–—-]\\s*[0-9]+)?\\s*,?)*)\\s*$`, 'iu');

// ---------- termos canônicos ----------
// Fórmulas viram árvores simples, comparáveis por chave:
//   {t:'id', n} {t:'bool', v} {t:'not', a} {t:'and'|'or'|'imp'|'iff'|'xor', a, b}
//   {t:'eq', a, b} {t:'app', f, args} {t:'all'|'ex', x, a}
const BIN = { '∧': 'and', '∨': 'or', '→': 'imp', '↔': 'iff', '⊕': 'xor' };
const SYM = { and: '∧', or: '∨', imp: '→', iff: '↔', xor: '⊕' };

function canon(node) {
  switch (node.type) {
    case 'Ident': return { t: 'id', n: node.name };
    case 'Bool': return { t: 'bool', v: node.value };
    case 'Num': return { t: 'id', n: String(node.value) };
    case 'Unary':
      if (node.op === '¬') return { t: 'not', a: canon(node.arg) };
      return { t: 'app', f: node.op, args: [canon(node.arg)] };
    case 'Binary': {
      if (BIN[node.op]) return { t: BIN[node.op], a: canon(node.left), b: canon(node.right) };
      if (node.op === '=') return { t: 'eq', a: canon(node.left), b: canon(node.right) };
      if (node.op === '≠') return { t: 'not', a: { t: 'eq', a: canon(node.left), b: canon(node.right) } };
      return { t: 'app', f: node.op, args: [canon(node.left), canon(node.right)] };
    }
    case 'Call':
      if (node.fn.type !== 'Ident') throw new LangError('na prova, aplique só predicados e funções com nome');
      return { t: 'app', f: node.fn.name, args: node.args.map(canon) };
    case 'Quant': {
      if (node.q !== '∀' && node.q !== '∃') throw new LangError(`quantificador ${node.q} não é aceito em provas`);
      const names = [];
      for (const g of node.binders) {
        if (g.set !== null) throw new LangError('na prova, use quantificadores sem domínio: ∀x φ, não ∀ x ∈ A : φ');
        for (const p of g.patterns) {
          if (p.tuple) throw new LangError('na prova, quantifique uma variável por vez');
          names.push(...p.names);
        }
      }
      let body = canon(node.body);
      for (const x of names.reverse()) body = { t: node.q === '∀' ? 'all' : 'ex', x, a: body };
      return body;
    }
    default:
      throw new LangError('expressão não aceita numa prova (use conectivos, predicados, = e quantificadores)');
  }
}

const keyOf = (f) => JSON.stringify(f);
const same = (f, g) => keyOf(f) === keyOf(g);

// Escreve uma fórmula; os termos compostos de um conectivo binário vão entre parênteses.
function fmt(f, inner = false) {
  switch (f.t) {
    case 'id': return f.n;
    case 'bool': return f.v ? '⊤' : '⊥';
    case 'not': return f.a.t === 'eq' ? `${fmt(f.a.a, true)} ≠ ${fmt(f.a.b, true)}` : '¬' + fmt(f.a, true);
    case 'eq': return `${fmt(f.a, true)} = ${fmt(f.b, true)}`;
    case 'app':
      if (/^[A-Za-zÀ-ÿα-ω_]/u.test(f.f)) return `${f.f}(${f.args.map((x) => fmt(x)).join(', ')})`;
      return f.args.length === 1 ? f.f + fmt(f.args[0], true) : `${fmt(f.args[0], true)} ${f.f} ${fmt(f.args[1], true)}`;
    case 'all': case 'ex': return `${f.t === 'all' ? '∀' : '∃'}${f.x} ${fmt(f.a, true)}`;
    default: {
      const s = `${fmt(f.a, true)} ${SYM[f.t]} ${fmt(f.b, true)}`;
      return inner ? `(${s})` : s;
    }
  }
}

const flat = (f, t) => (f.t === t ? [...flat(f.a, t), ...flat(f.b, t)] : [f]);

// Nomes livres (constantes) de uma fórmula.
function freeNames(f, bound = new Set(), out = new Set()) {
  switch (f.t) {
    case 'id': if (!bound.has(f.n)) out.add(f.n); break;
    case 'bool': break;
    case 'not': freeNames(f.a, bound, out); break;
    case 'app': f.args.forEach((x) => freeNames(x, bound, out)); break;
    case 'all': case 'ex': freeNames(f.a, new Set([...bound, f.x]), out); break;
    default: freeNames(f.a, bound, out); freeNames(f.b, bound, out);
  }
  return out;
}

function subst(f, x, t) {
  switch (f.t) {
    case 'id': return f.n === x ? t : f;
    case 'bool': return f;
    case 'not': return { t: 'not', a: subst(f.a, x, t) };
    case 'app': return { t: 'app', f: f.f, args: f.args.map((y) => subst(y, x, t)) };
    case 'all': case 'ex': return f.x === x ? f : { t: f.t, x: f.x, a: subst(f.a, x, t) };
    default: return { t: f.t, a: subst(f.a, x, t), b: subst(f.b, x, t) };
  }
}

// Procura t com subst(phi, x, t) = psi. Devolve {ok, t} (t null se x não ocorre livre).
function instance(phi, psi, x) {
  let found = null;
  const walk = (a, b, bound) => {
    if (a.t === 'id' && a.n === x && !bound.has(x)) {
      for (const n of freeNames(b)) if (bound.has(n)) return false; // captura
      if (found === null) { found = b; return true; }
      return same(found, b);
    }
    if (a.t !== b.t) return false;
    switch (a.t) {
      case 'id': return a.n === b.n;
      case 'bool': return a.v === b.v;
      case 'not': return walk(a.a, b.a, bound);
      case 'app': return a.f === b.f && a.args.length === b.args.length && a.args.every((y, i) => walk(y, b.args[i], bound));
      case 'all': case 'ex': return a.x === b.x && walk(a.a, b.a, new Set([...bound, a.x]));
      default: return walk(a.a, b.a, bound) && walk(a.b, b.b, bound);
    }
  };
  return walk(phi, psi, new Set()) ? { ok: true, t: found } : { ok: false };
}

// psi é phi com algumas ocorrências (livres) de s trocadas por t?
function replaces(phi, psi, s, t) {
  if (same(phi, psi)) return true;
  if (same(phi, s) && same(psi, t)) return true;
  if (phi.t !== psi.t) return false;
  switch (phi.t) {
    case 'id': case 'bool': return false;
    case 'not': return replaces(phi.a, psi.a, s, t);
    case 'app': return phi.f === psi.f && phi.args.length === psi.args.length
      && phi.args.every((y, i) => replaces(y, psi.args[i], s, t));
    case 'all': case 'ex': return phi.x === psi.x && replaces(phi.a, psi.a, s, t);
    default: return replaces(phi.a, psi.a, s, t) && replaces(phi.b, psi.b, s, t);
  }
}

// Consequência tautológica: os átomos são as subfórmulas que não começam por conectivo.
function tautCheck(premises, concl) {
  const atoms = new Map();
  const toCirc = (f) => {
    switch (f.t) {
      case 'bool': return f.v;
      case 'not': return mkNot(toCirc(f.a));
      case 'and': return mkAnd([toCirc(f.a), toCirc(f.b)]);
      case 'or': return mkOr([toCirc(f.a), toCirc(f.b)]);
      case 'imp': return mkImp(toCirc(f.a), toCirc(f.b));
      case 'iff': return mkIff(toCirc(f.a), toCirc(f.b));
      case 'xor': return mkXor(toCirc(f.a), toCirc(f.b));
      default: {
        const k = keyOf(f);
        if (!atoms.has(k)) atoms.set(k, { f, node: mkVar({ label: fmt(f) }) });
        return atoms.get(k).node;
      }
    }
  };
  const goal = mkAnd([...premises.map(toCirc), mkNot(toCirc(concl))]);
  if (goal === false) return null;
  const enc = new Encoder();
  for (const a of atoms.values()) enc.atom(a.node);
  enc.assert(goal, true);
  if (!enc.solver.solve()) return null;
  return [...atoms.values()].map((a) => `${fmt(a.f)} = ${enc.solver.value(enc.atom(a.node)) ? 'V' : 'F'}`);
}

// ---------- leitura ----------
function parseFormula(text) {
  const stmts = parse(text);
  if (stmts.length !== 1 || stmts[0].type !== 'Query') throw new LangError(`«${text}» não é uma fórmula`);
  return canon(stmts[0].expr);
}

function readLines(src) {
  const out = [];
  for (const raw of src.split('\n')) {
    let s = raw.replace(/#.*$/, '').trimEnd();
    if (!s.trim()) continue;
    if (/^\s*[|│├└─\-—_=+]*\s*$/.test(s) && /[-─—_=]/.test(s)) continue; // linha separadora
    const line = { raw: raw.trim(), num: null };
    const numM = /^\s*([0-9]+)\s*[.:)]\s*/.exec(s);
    if (numM) { line.num = Number(numM[1]); s = s.slice(numM[0].length); }
    const barM = /^[\s|│]*/.exec(s)[0];
    line.depth = [...barM].filter((c) => c === '|' || c === '│').length;
    s = s.slice(barM.length).trim();
    const boxM = /^\[\s*([A-Za-zÀ-ÿα-ω_][\w']*)\s*\]\s*/u.exec(s);
    if (boxM) { line.boxed = boxM[1]; s = s.slice(boxM[0].length); }
    const j = JUST_RE.exec(s);
    if (j) {
      line.rule = RULE_OF.get(j[1].toLowerCase());
      line.ruleText = j[1];
      line.refs = parseRefs(j[2]);
      s = s.slice(0, j.index).trim();
    } else {
      line.rule = line.boxed && !s ? 'hip' : null;
      line.refs = [];
    }
    line.text = s;
    out.push(line);
  }
  return out;
}

function parseRefs(s) {
  return s.split(/[,\s]+/).filter((x) => x && !/^[–—-]$/.test(x)).length === 0 ? []
    : [...s.matchAll(/([0-9]+)(?:\s*[–—-]\s*([0-9]+))?/g)].map((m) =>
      (m[2] ? { from: Number(m[1]), to: Number(m[2]) } : { line: Number(m[1]) }));
}

// ---------- verificação ----------
export function checkProof(src) {
  const lines = readLines(src);
  if (lines.length === 0) throw new LangError('a prova está vazia');
  const root = { depth: 0, parent: null, start: 1, end: null, hyp: null, boxed: null };
  const blocks = [root];
  let cur = root, seenBody = false;

  lines.forEach((ln, i) => {
    ln.n = i + 1;
    ln.errors = [];
    if (ln.num !== null && ln.num !== ln.n) ln.errors.push(`a linha deveria ter o número ${ln.n}`);
    try {
      ln.f = ln.text ? parseFormula(ln.text) : null;
    } catch (e) {
      ln.f = null;
      ln.errors.push(e instanceof LangError ? e.message : String(e));
    }
    if (!ln.text && !ln.boxed) ln.errors.push('falta a fórmula');
    if (!ln.rule) ln.errors.push('falta a justificativa (regra e linhas citadas)');
    if (ln.boxed && ln.text && ln.rule !== 'hip') ln.errors.push(`a linha com [${ln.boxed}] é uma hipótese: justifique com hip`);

    const opens = ln.rule === 'hip' || ln.boxed;
    // fecha subprovas
    while (cur.depth > ln.depth) { cur.end = ln.n - 1; cur = cur.parent; }
    if (ln.depth > cur.depth + 1) ln.errors.push('subprova aberta sem hipótese no nível anterior');
    if (opens && ln.depth === 0) ln.errors.push('hipótese fora de subprova: no nível de fora, use premissa');
    if (opens && ln.depth > 0) {
      if (ln.depth === cur.depth && cur !== root) { cur.end = ln.n - 1; cur = cur.parent; } // subprova irmã
      if (ln.depth === cur.depth + 1) {
        const b = { depth: ln.depth, parent: cur, start: ln.n, end: null, hyp: ln, boxed: ln.boxed ?? null };
        blocks.push(b);
        cur = b;
      }
    } else if (ln.depth > cur.depth) {
      ln.errors.push('uma subprova começa com uma hipótese (hip) ou com [a]');
    }
    if (ln.rule === 'premissa') {
      if (ln.depth > 0) ln.errors.push('premissas ficam no nível de fora; numa subprova, use hip');
      else if (seenBody) ln.errors.push('as premissas vêm antes das outras linhas');
    } else seenBody = true;
    ln.block = cur;
  });
  while (cur !== root) { cur.end = lines.length; cur = cur.parent; }
  root.end = lines.length;

  const isAncestor = (a, b) => { for (let x = b; x; x = x.parent) if (x === a) return true; return false; };
  const blockAt = (n) => blocks.find((b) => b !== root && b.start === n);

  lines.forEach((ln) => { if (ln.errors.length === 0 && ln.rule) checkLine(ln); });

  function checkLine(ln) {
    const err = (m) => { ln.errors.push(m); return false; };
    const single = [], ranges = [];
    for (const r of ln.refs) {
      if (r.line !== undefined) {
        const k = r.line;
        if (k < 1 || k >= ln.n) return err(`a linha ${k} não vem antes desta`);
        const c = lines[k - 1];
        if (!isAncestor(c.block, ln.block)) return err(`a linha ${k} está numa subprova já fechada e não pode ser citada aqui`);
        if (!c.f) return err(`a linha ${k} não tem fórmula para citar`);
        single.push(c);
      } else {
        const b = blockAt(r.from);
        if (!b || b.end !== r.to) return err(`${r.from}–${r.to} não é uma subprova (ela deve ir da hipótese à última linha)`);
        if (b.end >= ln.n) return err(`a subprova ${r.from}–${r.to} ainda não terminou`);
        if (!isAncestor(b.parent, ln.block)) return err(`a subprova ${r.from}–${r.to} não está acessível aqui`);
        const last = lines[b.end - 1];
        if (last.block !== b) return err(`a subprova ${r.from}–${r.to} termina numa subprova interna`);
        ranges.push({ b, hyp: b.hyp, last, label: `${r.from}–${r.to}` });
      }
    }
    const need = (ns, nr) => {
      if (single.length !== ns || ranges.length !== nr) {
        const parts = [];
        if (ns) parts.push(ns === 1 ? 'uma linha' : `${ns} linhas`);
        if (nr) parts.push(nr === 1 ? 'uma subprova (i–j)' : `${nr} subprovas (i–j)`);
        return err(`${ln.ruleText} cita ${parts.join(' e ') || 'nenhuma linha'}`);
      }
      return true;
    };
    const C = ln.f;
    const F = single.map((c) => c.f);
    const show = fmt;
    switch (ln.rule) {
      case 'premissa': case 'hip': return need(0, 0);
      case 'reit':
        if (!need(1, 0)) return false;
        return same(F[0], C) || err('a reiteração repete a fórmula citada');
      case '∧I': {
        if (single.length < 2 || ranges.length) return err('∧I cita as linhas dos termos da conjunção');
        if (C.t !== 'and') return err('∧I conclui uma conjunção');
        const ok = (single.length === 2 && ((same(C.a, F[0]) && same(C.b, F[1])) || (same(C.a, F[1]) && same(C.b, F[0]))))
          || keyOf(flat(C, 'and')) === keyOf(F.flatMap((f) => flat(f, 'and')));
        return ok || err(`a conjunção deveria ser formada pelas fórmulas citadas`);
      }
      case '∧E': {
        if (!need(1, 0)) return false;
        if (F[0].t !== 'and') return err('∧E parte de uma conjunção');
        const parts = [F[0].a, F[0].b, ...flat(F[0], 'and')];
        return parts.some((p) => same(p, C)) || err(`${show(C)} não é um termo de ${show(F[0])}`);
      }
      case '∨I': {
        if (!need(1, 0)) return false;
        if (C.t !== 'or') return err('∨I conclui uma disjunção');
        const parts = [C.a, C.b, ...flat(C, 'or')];
        return parts.some((p) => same(p, F[0])) || err(`${show(F[0])} não é um termo de ${show(C)}`);
      }
      case '∨E': {
        if (single.length !== 1 || ranges.length < 2) return err('∨E cita a disjunção e uma subprova para cada termo');
        const D = F[0];
        if (D.t !== 'or') return err(`a linha ${single[0].n} não é uma disjunção`);
        const cases = ranges.length === 2 ? [D.a, D.b] : flat(D, 'or');
        if (cases.length !== ranges.length) return err('é preciso uma subprova para cada termo da disjunção');
        const hyps = ranges.map((r) => r.hyp.f);
        const used = new Set();
        for (const c of cases) {
          const i = hyps.findIndex((h, j) => !used.has(j) && h && same(h, c));
          if (i < 0) return err(`falta a subprova que começa com ${show(c)}`);
          used.add(i);
        }
        for (const r of ranges) if (!same(r.last.f ?? {}, C)) return err(`a subprova ${r.label} deveria terminar em ${show(C)}`);
        return true;
      }
      case '→I': {
        if (!need(0, 1)) return false;
        const r = ranges[0];
        if (C.t !== 'imp') return err('→I conclui um condicional');
        if (!r.hyp.f || !same(r.hyp.f, C.a)) return err(`a hipótese da subprova deveria ser ${show(C.a)}`);
        return same(r.last.f, C.b) || err(`a subprova deveria terminar em ${show(C.b)}`);
      }
      case '→E': {
        if (!need(2, 0)) return false;
        for (const [a, b] of [[F[0], F[1]], [F[1], F[0]]]) {
          if (a.t === 'imp' && same(a.a, b)) return same(a.b, C) || err(`de ${show(a)} e ${show(b)} se conclui ${show(a.b)}`);
        }
        for (const [a, b] of [[F[0], F[1]], [F[1], F[0]]]) {
          if (a.t === 'imp') return err(`${show(b)} não é o antecedente de ${show(a)}`);
        }
        return err('→E cita um condicional φ → ψ e o seu antecedente φ');
      }
      case '↔I': {
        if (!need(0, 2)) return false;
        if (C.t !== 'iff') return err('↔I conclui um bicondicional');
        const [r, s] = ranges;
        const dir = (x, a, b) => x.hyp.f && same(x.hyp.f, a) && same(x.last.f, b);
        return (dir(r, C.a, C.b) && dir(s, C.b, C.a)) || (dir(s, C.a, C.b) && dir(r, C.b, C.a))
          || err(`↔I precisa de uma subprova de ${show(C.a)} até ${show(C.b)} e outra de ${show(C.b)} até ${show(C.a)}`);
      }
      case '↔E': {
        if (!need(2, 0)) return false;
        for (const [a, b] of [[F[0], F[1]], [F[1], F[0]]]) {
          if (a.t !== 'iff') continue;
          if (same(a.a, b)) return same(a.b, C) || err(`de ${show(a)} e ${show(b)} se conclui ${show(a.b)}`);
          if (same(a.b, b)) return same(a.a, C) || err(`de ${show(a)} e ${show(b)} se conclui ${show(a.a)}`);
        }
        return err('↔E cita um bicondicional e um dos seus lados');
      }
      case '¬I': {
        if (!need(0, 1)) return false;
        const r = ranges[0];
        if (C.t !== 'not') return err('¬I conclui uma negação');
        if (!r.hyp.f || !same(r.hyp.f, C.a)) return err(`a hipótese da subprova deveria ser ${show(C.a)}`);
        return (r.last.f.t === 'bool' && !r.last.f.v) || err('a subprova de ¬I deveria terminar em ⊥');
      }
      case '¬E': {
        if (!need(2, 0)) return false;
        const ok = (F[0].t === 'not' && same(F[0].a, F[1])) || (F[1].t === 'not' && same(F[1].a, F[0]));
        if (!ok) return err('¬E cita uma fórmula e a sua negação');
        return (C.t === 'bool' && !C.v) || err('¬E conclui ⊥');
      }
      case '⊥E':
        if (!need(1, 0)) return false;
        return (F[0].t === 'bool' && !F[0].v) || err('⊥E parte de ⊥');
      case '¬¬E':
        if (!need(1, 0)) return false;
        return (F[0].t === 'not' && F[0].a.t === 'not' && same(F[0].a.a, C)) || err(`¬¬E tira duas negações: de ¬¬${show(C, true)} conclui ${show(C)}`);
      case 'RAA': {
        if (!need(0, 1)) return false;
        const r = ranges[0];
        if (!r.hyp.f || !same(r.hyp.f, { t: 'not', a: C })) return err(`a hipótese da subprova deveria ser ¬${show(C, true)}`);
        return (r.last.f.t === 'bool' && !r.last.f.v) || err('a subprova de RAA deveria terminar em ⊥');
      }
      case 'TND':
        if (!need(0, 0)) return false;
        return (C.t === 'or' && ((C.b.t === 'not' && same(C.b.a, C.a)) || (C.a.t === 'not' && same(C.a.a, C.b))))
          || err('o terceiro excluído é φ ∨ ¬φ');
      case 'MT': {
        if (!need(2, 0)) return false;
        for (const [a, b] of [[F[0], F[1]], [F[1], F[0]]]) {
          if (a.t === 'imp' && b.t === 'not' && same(a.b, b.a)) {
            return same(C, { t: 'not', a: a.a }) || err(`de ${show(a)} e ${show(b)} se conclui ¬${show(a.a, true)}`);
          }
        }
        return err('MT cita φ → ψ e ¬ψ');
      }
      case '=I':
        if (!need(0, 0)) return false;
        return (C.t === 'eq' && same(C.a, C.b)) || err('=I conclui t = t');
      case '=E': {
        if (!need(2, 0)) return false;
        for (const [e, phi] of [[F[0], F[1]], [F[1], F[0]]]) {
          if (e.t !== 'eq') continue;
          if (replaces(phi, C, e.a, e.b) || replaces(phi, C, e.b, e.a)) return true;
        }
        return err('=E troca, numa fórmula citada, ocorrências de um termo por outro igual a ele (a = b citado)');
      }
      case '∀E': {
        if (!need(1, 0)) return false;
        if (F[0].t !== 'all') return err('∀E parte de uma fórmula ∀x φ');
        return instance(F[0].a, C, F[0].x).ok || err(`${show(C)} não é uma instância de ${show(F[0])}`);
      }
      case '∃I': {
        if (!need(1, 0)) return false;
        if (C.t !== 'ex') return err('∃I conclui uma fórmula ∃x φ');
        return instance(C.a, F[0], C.x).ok || err(`${show(F[0])} não é uma instância de ${show(C)}`);
      }
      case '∀I': {
        if (!need(0, 1)) return false;
        const r = ranges[0];
        if (C.t !== 'all') return err('∀I conclui uma fórmula ∀x φ');
        const a = r.b.boxed;
        if (!a || r.hyp.f) return err('a subprova de ∀I começa com [a], uma constante nova, sem hipótese');
        if (!fresh(a, r.b.start)) return err(`a constante ${a} já aparece antes da subprova; escolha uma nova`);
        if (freeNames(C).has(a)) return err(`a constante ${a} não pode aparecer na conclusão`);
        return same(subst(C.a, C.x, { t: 'id', n: a }), r.last.f)
          || err(`a subprova deveria terminar em ${show(subst(C.a, C.x, { t: 'id', n: a }))}`);
      }
      case '∃E': {
        if (!need(1, 1)) return false;
        const E = F[0], r = ranges[0];
        if (E.t !== 'ex') return err(`a linha ${single[0].n} não é uma fórmula ∃x φ`);
        const a = r.b.boxed;
        if (!a || !r.hyp.f) return err('a subprova de ∃E começa com [a] φ(a), com uma constante nova');
        if (!fresh(a, r.b.start)) return err(`a constante ${a} já aparece antes da subprova; escolha uma nova`);
        const inst = subst(E.a, E.x, { t: 'id', n: a });
        if (!same(r.hyp.f, inst)) return err(`a hipótese da subprova deveria ser ${show(inst)}`);
        if (freeNames(C).has(a)) return err(`a constante ${a} não pode aparecer na conclusão`);
        return same(r.last.f, C) || err(`a subprova deveria terminar em ${show(C)}`);
      }
      case 'taut': {
        if (ranges.length) return err('taut cita linhas, não subprovas');
        const cx = tautCheck(F, C);
        if (cx === null) return true;
        return err(`não é consequência tautológica${F.length ? ' das linhas citadas' : ''}: com ${cx.join(', ')}`
          + `${F.length ? ', as linhas citadas são V' : ''} e a fórmula é F`);
      }
    }
    return err(`regra desconhecida ${ln.ruleText}`);
  }

  // a constante não aparece em nenhuma linha antes da subprova
  function fresh(a, start) {
    return lines.slice(0, start - 1).every((l) => !l.f || !freeNames(l.f).has(a)) &&
      lines.slice(0, start - 1).every((l) => l.boxed !== a);
  }

  // ---------- resultado ----------
  const last = lines[lines.length - 1];
  const errors = lines.filter((l) => l.errors.length).length;
  const global = [];
  if (last.depth !== 0) global.push('a prova termina dentro de uma subprova');
  const premises = lines.filter((l) => l.rule === 'premissa' && l.f);
  const ok = errors === 0 && global.length === 0;
  const view = lines.map((l, i) => ({
    n: l.n,
    depth: l.depth,
    text: (l.boxed ? `[${l.boxed}]${l.text ? ' ' : ''}` : '') + l.text,
    rule: l.rule ? ruleLabel(l) : '',
    hyp: l.rule === 'hip' || !!l.boxed,
    // hipótese que abre uma subprova logo depois de outra do mesmo nível (∨E, ↔I)
    sibling: (l.rule === 'hip' || !!l.boxed) && i > 0 && lines[i - 1].depth >= l.depth && l.depth > 0,
    // linha que encerra o bloco de premissas
    premEnd: l.rule === 'premissa' && lines[i + 1]?.rule !== 'premissa',
    errors: l.errors,
  }));
  const sequent = `${premises.map((l) => l.text).join(', ')}${premises.length ? ' ' : ''}⊢ ${last.text}`;
  const summary = ok
    ? `prova correta: ${sequent}`
    : `a prova tem erros${errors ? ` em ${errors} linha${errors > 1 ? 's' : ''}` : ''}${global.length ? ` (${global.join('; ')})` : ''}`;
  return new Proof(view, ok, summary, textOf(view, summary));
}

function ruleLabel(l) {
  const refs = l.refs.map((r) => (r.line !== undefined ? String(r.line) : `${r.from}–${r.to}`)).join(', ');
  if (l.boxed && !l.text) return '';
  const name = l.rule;
  return refs ? `${name} ${refs}` : name;
}

function textOf(view, summary) {
  const w = String(view.length).length;
  const body = view.map((l) => '│ '.repeat(l.depth + 1) + l.text);
  const width = Math.max(...body.map((s) => [...s].length)) + 3;
  const out = [];
  view.forEach((l, i) => {
    if (l.sibling) out.push(`${' '.repeat(w)} ${'│ '.repeat(l.depth)}`);
    const pad = ' '.repeat(width - [...body[i]].length);
    out.push(`${String(l.n).padStart(w)} ${body[i]}${pad}${l.rule}${l.errors.length ? '   ✗ ' + l.errors.join('; ') : ''}`);
    if (l.hyp || l.premEnd) {
      out.push(`${' '.repeat(w)} ${'│ '.repeat(l.depth)}├${'─'.repeat(Math.max(4, [...l.text].length))}`);
    }
  });
  out.push((summary.startsWith('prova correta') ? '✓ ' : '✗ ') + summary);
  return out.join('\n');
}
