// Expressões de origem dos valores simbólicos, para exportar em alto nível.
//
// O avaliador calcula com circuitos; ao lado, guarda aqui como cada valor simbólico
// foi obtido (x + y, x mod 3, x < y, …). A exportação usa essa expressão quando a
// conhece e, caso contrário, o próprio circuito.
//
// Termos: { k: 'num', v } | { k: 'bool', v } | { k: 'unk', u, arg? } | { k: 'app', op, args }
// op ∈ + - * div mod abs neg < <= > >= = not and or => xor ite divides

const TERMS = new WeakMap();

export function setTerm(v, t) {
  if (t && v !== null && typeof v === 'object') TERMS.set(v, t);
  return v;
}

export function termOf(v) {
  if (typeof v === 'number') return Number.isSafeInteger(v) ? { k: 'num', v } : null;
  if (typeof v === 'boolean') return { k: 'bool', v };
  if (v !== null && typeof v === 'object') return TERMS.get(v) ?? null;
  return null;
}

export const app = (op, ...args) => (args.every(Boolean) ? { k: 'app', op, args } : null);

// Anota o resultado de uma operação aritmética ou comparação.
const OPS = { '+': '+', '-': '-', '·': '*', div: 'div', mod: 'mod', '<': '<', '>': '>', '≤': '<=', '≥': '>=', '∣': 'divides' };

export function annotate(res, op, a, b) {
  if (res === null || typeof res !== 'object') return res;
  const name = OPS[op];
  if (name) return setTerm(res, app(name, termOf(a), termOf(b)));
  if (op === '^' && Number.isInteger(b) && b >= 1 && b <= 8) {
    let t = termOf(a);
    for (let i = 1; i < b && t; i++) t = app('*', t, termOf(a));
    return setTerm(res, t);
  }
  return res;
}
