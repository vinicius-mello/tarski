// Lexer: texto → tokens. Normaliza as grafias ASCII e \latex para o operador Unicode
// canônico, de modo que o parser só veja uma forma de cada símbolo.
//
// Token: { type, value, start, end }
//   type: 'num' | 'ident' | 'str' | 'sup' | 'nl' | 'eof' | <símbolo do operador>
import { LangError } from './errors.js';
import { LATEX, SUPERSCRIPT_DIGITS, SUBSCRIPT_DIGITS } from './symbols.js';

// Palavras que viram operadores.
const WORD_OPERATORS = {
  and: '∧', or: '∨', not: '¬', xor: '⊕', implies: '→', iff: '↔',
  in: '∈', forall: '∀', exists: '∃', mod: 'mod', div: 'div',
};
// Palavras que viram identificadores canônicos.
const WORD_IDENTS = { Bool: '𝔹' };

// Operadores ASCII de vários caracteres (o mais longo primeiro).
const ASCII_OPERATORS = [
  ['<->', '↔'], ['<=>', '≡'], ['..<', '..<'], [':=', '≔'], ['->', '→'], ['=>', '→'],
  ['|=', '⊨'], ['!=', '≠'], ['/=', '≠'], ['<=', '≤'], ['>=', '≥'], ['&&', '∧'], ['||', '∨'],
  ['/\\', '∧'], ['\\/', '∨'], ['..', '..'],
];

const SINGLE = {
  '+': '+', '-': '-', '−': '-', '*': '·', '·': '·', '⋅': '·', '/': '/', '^': '^',
  '(': '(', ')': ')', '[': '[', ']': ']', '{': '{', '}': '}', ',': ',', ';': ';',
  '|': '|', '∣': '∣', '=': '=', '<': '<', '>': '>', ':': ':', '.': '.',
  '≔': '≔', '¬': '¬', '~': '¬', '!': '¬', '∧': '∧', '∨': '∨', '→': '→', '⇒': '→',
  '↔': '↔', '⇔': '↔', '⊕': '⊕', '⊻': '⊕', '⊤': '⊤', '⊥': '⊥', '∀': '∀', '∃': '∃',
  '⋀': '⋀', '⋁': '⋁', '≡': '≡', '⊨': '⊨', '∈': '∈', '∉': '∉', '∪': '∪', '∩': '∩',
  '∖': '∖', '\\': '∖', '△': '△', '×': '×', '⊆': '⊆', '⊂': '⊂', '⊇': '⊇', '⊃': '⊃',
  '≠': '≠', '≤': '≤', '≥': '≥', 'Σ': 'Σ', '∑': 'Σ', '∏': '∏', '↦': '↦',
  '∘': '∘', '⁺': '⁺', 'ᶜ': 'ᶜ', '⋃': '⋃', '⋂': '⋂',
};

const SYMBOL_IDENTS = new Set(['∅']);
const OPENERS = new Set(['(', '[', '{']);
const CLOSERS = new Set([')', ']', '}']);

const isIdentStart = (c) => c !== 'Σ' && c !== '∏' && c !== 'ᶜ' && /[\p{L}_]/u.test(c);
const isIdentPart = (c) =>
  c !== 'Σ' && c !== '∏' && c !== 'ᶜ' && (/[\p{L}\p{N}_'′]/u.test(c) || SUBSCRIPT_DIGITS.includes(c)) &&
  !SUPERSCRIPT_DIGITS.includes(c);
const isSuper = (c) => SUPERSCRIPT_DIGITS.includes(c) || c === '⁻';

// Depois destes tokens uma quebra de linha não encerra a instrução…
const CONTINUE_AFTER = new Set([
  '≔', ',', ':', '∣', '¬', '∧', '∨', '→', '↔', '⊕', '≡', '⊨', '∈', '∉', '∪', '∩', '∖',
  '△', '×', '⊆', '⊂', '⊇', '⊃', '=', '≠', '<', '>', '≤', '≥', '+', '-', '·', '/', '^', 'mod',
  'div', '..', '..<', '∀', '∃', '⋀', '⋁', 'Σ', '∏', '.', '↦', '∘', '⋃', '⋂',
]);
// …e estes, no começo de uma linha, continuam a anterior.
const CONTINUE_BEFORE = new Set([
  '∧', '∨', '→', '↔', '⊕', '≡', '⊨', '∈', '∉', '∪', '∩', '∖', '△', '×', '⊆', '⊂', '⊇', '⊃',
  '=', '≠', '<', '>', '≤', '≥', '+', '·', '/', '^', 'mod', 'div', '..', '..<', ',', '≔', '∣', '∘',
]);

export function lex(src) {
  const raw = [];
  let i = 0;
  let depth = 0;
  const push = (type, value, start, end) => raw.push({ type, value, start, end, depth });
  const charAt = (j) => {
    const cp = src.codePointAt(j);
    return cp === undefined ? '' : String.fromCodePoint(cp);
  };

  while (i < src.length) {
    const c = charAt(i);
    if (c === '\n') { push('nl', '\n', i, i + 1); i++; continue; }
    if (/\s/u.test(c)) { i += c.length; continue; }
    if (c === '#') { while (i < src.length && src[i] !== '\n') i++; continue; }

    // números
    if (/[0-9]/.test(c)) {
      let j = i;
      while (j < src.length && /[0-9]/.test(src[j])) j++;
      push('num', Number(src.slice(i, j)), i, j);
      i = j; continue;
    }

    // cadeias de caracteres
    if (c === '"') {
      let j = i + 1, s = '';
      while (j < src.length && src[j] !== '"') s += src[j++];
      if (j >= src.length) throw new LangError('cadeia de caracteres sem fim', { start: i, end: j }, 'syntax');
      push('str', s, i, j + 1);
      i = j + 1; continue;
    }

    // \latex
    if (c === '\\' && /[A-Za-z_]/.test(src[i + 1] ?? '')) {
      let j = i + 1;
      while (j < src.length && /[A-Za-z]/.test(src[j])) j++;
      const name = src.slice(i + 1, j);
      const sym = LATEX.get(name);
      if (sym === undefined) throw new LangError(`símbolo desconhecido \\${name}`, { start: i, end: j }, 'syntax');
      if (SINGLE[sym]) {
        const op = SINGLE[sym];
        if (OPENERS.has(op)) depth++;
        push(op, op, i, j);
      } else if (isIdentStart(sym) || SYMBOL_IDENTS.has(sym)) {
        // letra grega etc.: pode continuar como identificador
        let k = j, name2 = sym;
        while (k < src.length && isIdentPart(charAt(k))) { name2 += charAt(k); k += charAt(k).length; }
        push('ident', name2, i, k);
        j = k;
      } else {
        push(sym, sym, i, j);
      }
      i = j; continue;
    }

    // sobrescritos: x², f⁻¹
    if (isSuper(c)) {
      let j = i, sign = 1, digits = '';
      while (j < src.length && isSuper(src[j])) {
        if (src[j] === '⁻') sign = -sign; else digits += SUPERSCRIPT_DIGITS.indexOf(src[j]);
        j++;
      }
      if (!digits) throw new LangError('expoente sobrescrito sem dígitos', { start: i, end: j }, 'syntax');
      push('sup', sign * Number(digits), i, j);
      i = j; continue;
    }

    // identificadores e palavras
    if (isIdentStart(c) || SYMBOL_IDENTS.has(c)) {
      let j = i + c.length;
      if (!SYMBOL_IDENTS.has(c)) while (j < src.length && isIdentPart(charAt(j))) j += charAt(j).length;
      const word = src.slice(i, j);
      if (WORD_OPERATORS[word]) push(WORD_OPERATORS[word], WORD_OPERATORS[word], i, j);
      else push('ident', WORD_IDENTS[word] ?? word, i, j);
      i = j; continue;
    }

    // operadores ASCII de vários caracteres
    const multi = ASCII_OPERATORS.find(([a]) => src.startsWith(a, i));
    if (multi) { push(multi[1], multi[1], i, i + multi[0].length); i += multi[0].length; continue; }

    const op = SINGLE[c];
    if (op) {
      if (OPENERS.has(op)) depth++;
      if (CLOSERS.has(op)) depth = Math.max(0, depth - 1);
      push(op, op, i, i + c.length);
      i += c.length; continue;
    }
    throw new LangError(`caractere inesperado «${c}»`, { start: i, end: i + c.length }, 'syntax');
  }

  // Quebras de linha: só encerram instruções fora de parênteses e quando a linha
  // não termina (nem a próxima começa) com um operador.
  const out = [];
  for (let k = 0; k < raw.length; k++) {
    const t = raw[k];
    if (t.type === ';') { t.type = 'nl'; }
    if (t.type !== 'nl') { out.push(t); continue; }
    const prev = out[out.length - 1];
    let n = k + 1;
    while (n < raw.length && raw[n].type === 'nl') n++;
    const next = raw[n];
    if (!prev || prev.type === 'nl') continue;
    if (t.depth > 0) continue;
    if (CONTINUE_AFTER.has(prev.type)) continue;
    if (next && CONTINUE_BEFORE.has(next.type)) continue;
    out.push(t);
  }
  const end = src.length;
  out.push({ type: 'eof', value: null, start: end, end });
  return out;
}
