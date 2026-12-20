// Parser de Pratt: tokens → árvore sintática.
//
// Programa: instruções separadas por quebras de linha (ou ';').
//   A, B : 𝔹                 declaração de incógnitas
//   f : A → B                 incógnita função
//   x ≔ expr                  definição
//   f(x, y) ≔ expr            definição de função
//   expr                      consulta (o valor é exibido)
//
// Nós: { type, span, ... }
import { LangError } from './errors.js';
import { lex } from './lexer.js';

// Poder de ligação à esquerda dos operadores infixos.
const INFIX = {
  '⊨': 10, '≡': 10,
  '↔': 20,
  '→': 30,
  '∨': 40, '⊕': 40,
  '∧': 50,
  '=': 60, '≠': 60, '<': 60, '>': 60, '≤': 60, '≥': 60,
  '∈': 60, '∉': 60, '⊆': 60, '⊂': 60, '⊇': 60, '⊃': 60, '∣': 60,
  '..': 65, '..<': 65,
  '+': 70, '-': 70, '∪': 70, '∖': 70, '△': 70,
  '·': 80, '/': 80, 'mod': 80, 'div': 80, '∩': 80, '×': 80, '∘': 80,
  '^': 90,
};
const RIGHT_ASSOC = new Set(['→', '^']);
const NON_ASSOC = new Set(['⊨', '≡', '=', '≠', '<', '>', '≤', '≥', '∈', '∉', '⊆', '⊂', '⊇', '⊃', '∣', '..', '..<']);
const POSTFIX_BP = 100;
const NOT_BP = 55;       // ¬ liga mais fraco que as comparações e mais forte que ∧
const NEG_BP = 85;       // menos unário
const QUANT_BODY_BP = 10; // o corpo de ∀/∃ vai até ≡ ou ⊨
const CONGR_BP = 60;     // a ≡ b (mod n) liga como uma comparação
const CONGR_STOP = new Set(['nl', ',', ':', '∧', '∨', '→', '↔', '⊕', '≡', '⊨', '=', '<', '>', '≤', '≥', '≠']);
const SET_BP = 60;       // o conjunto depois de ∈ num quantificador ou compreensão

export function parse(src) {
  const toks = lex(src);
  let pos = 0;

  const peek = (k = 0) => toks[Math.min(pos + k, toks.length - 1)];
  const at = (type, k = 0) => peek(k).type === type;
  const next = () => toks[pos++];
  const span = (a, b) => ({ start: a.start ?? a.span?.start, end: b.end ?? b.span?.end });
  const fail = (msg, tok = peek()) => { throw new LangError(msg, { start: tok.start, end: tok.end }, 'syntax'); };
  const describe = (t) => (t.type === 'eof' ? 'fim do texto' : t.type === 'nl' ? 'fim da linha' : `«${t.value}»`);
  const expect = (type, what = `«${type}»`) => {
    if (!at(type)) fail(`esperava ${what}, encontrei ${describe(peek())}`);
    return next();
  };

  // ---------- instruções ----------
  function program() {
    const stmts = [];
    while (!at('eof')) {
      if (at('nl')) { next(); continue; }
      stmts.push(statement());
      if (!at('eof')) expect('nl', 'fim da linha');
    }
    return stmts;
  }

  function statement() {
    const first = peek();
    // declaração: a, b, c : tipo
    if (at('ident')) {
      let k = 1;
      while (at(',', k) && at('ident', k + 1)) k += 2;
      if (at(':', k)) {
        const names = [];
        for (;;) { names.push(next().value); if (at(',')) next(); else break; }
        expect(':');
        const type = typeExpr();
        return { type: 'Decl', names, of: type, span: span(first, type) };
      }
    }
    // definição: x ≔ e   |   f(a, b) ≔ e
    if (at('ident') && at('≔', 1)) {
      const name = next().value; next();
      const body = expr(0);
      return { type: 'Def', name, params: null, body, span: span(first, body) };
    }
    if (at('ident') && at('(', 1)) {
      let k = 2;
      const params = [];
      let ok = true;
      if (!at(')', k)) {
        for (;;) {
          // um parâmetro é um nome ou, numa definição por casos, um número: fib(0) ≔ 0
          if (at('num', k)) { params.push({ value: peek(k).value }); k++; }
          else if (at('ident', k)) { params.push(peek(k).value); k++; }
          else { ok = false; break; }
          if (at(',', k)) { k++; continue; }
          break;
        }
      }
      if (ok && at(')', k) && at('≔', k + 1)) {
        const name = next().value;
        pos += k + 1; // pula ( params ) e ≔
        const body = expr(0);
        return { type: 'Def', name, params, body, span: span(first, body) };
      }
    }
    const e = expr(0);
    return { type: 'Query', expr: e, source: src.slice(first.start, e.span.end), span: e.span };
  }

  // tipo de uma incógnita: conjunto finito, ou A → B
  function typeExpr() {
    const dom = expr(INFIX['→']);
    if (at('→')) {
      next();
      const cod = expr(INFIX['→']);
      return { type: 'Arrow', dom, cod, span: span(dom, cod) };
    }
    return dom;
  }

  // ---------- expressões ----------
  function expr(minBp) {
    let left = prefix();
    for (;;) {
      const t = peek();
      if (t.type === '(' && at('mod', 1)) break; // o «(mod n)» de uma congruência
      if ((t.type === '(' || t.type === '[') && POSTFIX_BP > minBp) {
        left = postfix(left);
        continue;
      }
      if ((t.type === '⁺' || t.type === 'ᶜ') && POSTFIX_BP > minBp) {
        next();
        left = { type: 'Unary', op: t.type, arg: left, span: span(left, t) };
        continue;
      }
      if (t.type === 'sup' && POSTFIX_BP > minBp) {
        next();
        left = { type: 'Binary', op: '^', left, right: { type: 'Num', value: t.value, span: t }, span: span(left, t) };
        continue;
      }
      if (t.type === '≡' && isCongruence()) {
        if (CONGR_BP <= minBp) break;
        next();
        const right = expr(CONGR_BP);
        expect('('); expect('mod');
        const mod = expr(0);
        const end = expect(')');
        left = { type: 'Congr', left, right, mod, span: span(left, end) };
        if (INFIX[peek().type] === CONGR_BP) fail(`a congruência não pode ser encadeada com ${describe(peek())}; use parênteses ou ∧`);
        continue;
      }
      const bp = INFIX[t.type];
      if (bp === undefined || bp <= minBp) break;
      next();
      const right = expr(RIGHT_ASSOC.has(t.type) ? bp - 1 : bp);
      if (t.type === '×') {
        const items = left.type === 'Product' && !left.paren ? [...left.items, right] : [left, right];
        left = { type: 'Product', items, span: span(left, right) };
      } else if (t.type === '..' || t.type === '..<') {
        left = { type: 'Range', lo: left, hi: right, exclusive: t.type === '..<', span: span(left, right) };
      } else {
        left = { type: 'Binary', op: t.type, left, right, span: span(left, right) };
      }
      if (NON_ASSOC.has(t.type) && INFIX[peek().type] === bp) {
        fail(`o operador ${describe(peek())} não pode ser encadeado com «${t.type}»; use parênteses ou ∧`);
      }
    }
    return left;
  }

  // Depois de «≡», há um «(mod …)» antes do fim da expressão? Então é congruência.
  function isCongruence() {
    let depth = 0;
    for (let k = 1; ; k++) {
      const ty = peek(k).type;
      if (ty === 'eof') return false;
      if (depth === 0) {
        if (ty === '(' && peek(k + 1).type === 'mod') return true;
        if (CONGR_STOP.has(ty)) return false;
      }
      if (ty === '(' || ty === '[' || ty === '{') depth++;
      else if (ty === ')' || ty === ']' || ty === '}') { if (depth === 0) return false; depth--; }
    }
  }

  function postfix(fn) {
    const open = next();
    const close = open.type === '(' ? ')' : ']';
    const args = [];
    if (!at(close)) {
      for (;;) { args.push(expr(0)); if (at(',')) next(); else break; }
    }
    const end = expect(close);
    return { type: open.type === '(' ? 'Call' : 'Index', fn, args, span: span(fn, end) };
  }

  function prefix() {
    const t = peek();
    switch (t.type) {
      case 'num': next(); return { type: 'Num', value: t.value, span: t };
      case 'str': next(); return { type: 'Str', value: t.value, span: t };
      case 'ident': next(); return { type: 'Ident', name: t.value, span: t };
      case '⊤': next(); return { type: 'Bool', value: true, span: t };
      case '⊥': next(); return { type: 'Bool', value: false, span: t };
      case '¬': {
        next();
        const arg = expr(NOT_BP);
        return { type: 'Unary', op: '¬', arg, span: span(t, arg) };
      }
      case '-': {
        next();
        const arg = expr(NEG_BP);
        return { type: 'Unary', op: '-', arg, span: span(t, arg) };
      }
      case '(': {
        next();
        if (at(')')) fail('parênteses vazios');
        const items = [expr(0)];
        let trailing = false;
        while (at(',')) {
          next();
          if (at(')')) { trailing = true; break; }
          items.push(expr(0));
        }
        const end = expect(')');
        if (items.length === 1 && !trailing) {
          const inner = items[0];
          return { ...inner, paren: true, span: span(t, end) };
        }
        return { type: 'Tuple', items, span: span(t, end) };
      }
      case '{': return setOrComprehension();
      case '|': {
        next();
        const arg = expr(0);
        const end = expect('|', '«|» de fechamento');
        return { type: 'Card', arg, span: span(t, end) };
      }
      case '∀': case '∃': {
        next();
        // sem domínio (percorre o universo): ∀x φ  (liga forte, como ¬)  ou  ∀x, y : φ
        if (scanPatternsThenIn(0) < 0) {
          const names = [expect('ident', 'uma variável').value];
          while (at(',') && at('ident', 1)) { next(); names.push(next().value); }
          let bp = NOT_BP;
          if (at(':') || at('.')) { next(); bp = QUANT_BODY_BP; }
          const body = expr(bp);
          const binders = [{ patterns: names.map((n) => ({ names: [n], tuple: false })), set: null }];
          return { type: 'Quant', q: t.type, binders, body, span: span(t, body) };
        }
        const binders = binderGroups();
        if (!at(':') && !at('.')) fail(`esperava «:» depois das variáveis de ${t.type}`);
        next();
        const body = expr(QUANT_BODY_BP);
        return { type: 'Quant', q: t.type, binders, body, span: span(t, body) };
      }
      case '⋀': case '⋁': case 'Σ': case '∏': case '⋃': case '⋂': {
        next();
        if (t.type === '⋃' || t.type === '⋂') {
          // ⋃ D: a união dos elementos da família D, isto é, ⋃{X | X ∈ D}
          const fam = at('{') ? setOrComprehension(false) : expr(POSTFIX_BP - 1);
          if (fam.type === 'Comp') return { type: 'BigOp', op: t.type, arg: { ...fam, list: true }, span: span(t, fam) };
          const X = { type: 'Ident', name: '·X', span: fam.span };
          const comp = { type: 'Comp', head: X, clauses: [{ kind: 'gen', patterns: [{ names: ['·X'], tuple: false }], set: fam }], list: true, span: fam.span };
          return { type: 'BigOp', op: t.type, arg: comp, span: span(t, fam) };
        }
        if (!at('{')) fail(`esperava «{» depois de ${t.type}`);
        const comp = setOrComprehension(true);
        return { type: 'BigOp', op: t.type, arg: comp, span: span(t, comp) };
      }
      default:
        fail(`esperava uma expressão, encontrei ${describe(t)}`);
    }
  }

  // padrão de ligação: x  ou  (x, y)
  function pattern() {
    if (at('ident')) { const t = next(); return { names: [t.value], tuple: false }; }
    if (at('(')) {
      next();
      const names = [expect('ident', 'um nome').value];
      while (at(',')) { next(); names.push(expect('ident', 'um nome').value); }
      expect(')');
      return { names, tuple: true };
    }
    fail('esperava um nome de variável');
  }

  // Se a partir de k houver "padrão, padrão, … ∈", devolve o número de tokens até o ∈.
  function scanPatternsThenIn(k = 0) {
    for (;;) {
      if (at('ident', k)) k++;
      else if (at('(', k)) {
        k++;
        if (!at('ident', k)) return -1;
        k++;
        while (at(',', k) && at('ident', k + 1)) k += 2;
        if (!at(')', k)) return -1;
        k++;
      } else return -1;
      if (at('∈', k)) return k;
      if (at(',', k)) { k++; continue; }
      return -1;
    }
  }

  // x, y ∈ A, (a, b) ∈ R, …
  function binderGroups() {
    const groups = [];
    for (;;) {
      const pats = [pattern()];
      while (at(',')) { next(); pats.push(pattern()); }
      expect('∈', '«∈» (o domínio da variável)');
      const set = expr(SET_BP);
      groups.push({ patterns: pats, set });
      if (at(',') && scanPatternsThenIn(1) > 0) { next(); continue; }
      break;
    }
    return groups;
  }

  function setOrComprehension(asList = false) {
    const open = expect('{');
    if (at('}')) {
      const end = next();
      if (asList) fail('esperava uma compreensão { … | … }', end);
      return { type: 'SetLit', items: [], span: span(open, end) };
    }
    const head = expr(0);
    if (at('|')) {
      next();
      const clauses = [];
      const bound = new Set();
      // forma de especificação: { x ∈ A | φ }
      let result = head;
      if (head.type === 'Binary' && head.op === '∈' && !head.paren && patternOf(head.left)) {
        const pat = patternOf(head.left);
        clauses.push({ kind: 'gen', patterns: [pat], set: head.right });
        pat.names.forEach((n) => bound.add(n));
        result = head.left;
      }
      for (;;) {
        const k = scanPatternsThenIn(0);
        let isGen = false;
        if (k > 0) {
          // é gerador se os nomes ainda não foram ligados nesta compreensão
          const saved = pos;
          const pats = [pattern()];
          while (at(',')) { next(); pats.push(pattern()); }
          if (pats.some((p) => p.names.some((n) => bound.has(n)))) pos = saved;
          else {
            isGen = true;
            expect('∈');
            const set = expr(SET_BP);
            pats.forEach((p) => p.names.forEach((n) => bound.add(n)));
            clauses.push({ kind: 'gen', patterns: pats, set });
          }
        }
        if (!isGen) clauses.push({ kind: 'filter', cond: expr(0) });
        if (at(',')) { next(); continue; }
        break;
      }
      const end = expect('}');
      if (!clauses.some((c) => c.kind === 'gen')) {
        fail('uma compreensão precisa dizer de onde vêm os elementos: escreva {x ∈ A | …}. ' +
          'Formar {x | …} sem um conjunto de origem leva ao paradoxo de Russell', { start: open.start, end: end.end });
      }
      return { type: 'Comp', head: result, clauses, list: asList, span: span(open, end) };
    }
    if (asList) fail('esperava «|» (uma compreensão { … | … })');
    const items = [head];
    while (at(',')) { next(); items.push(expr(0)); }
    const end = expect('}');
    return { type: 'SetLit', items, span: span(open, end) };
  }

  function patternOf(node) {
    if (node.type === 'Ident') return { names: [node.name], tuple: false };
    if (node.type === 'Tuple' && node.items.every((i) => i.type === 'Ident')) {
      return { names: node.items.map((i) => i.name), tuple: true };
    }
    return null;
  }

  return program();
}
