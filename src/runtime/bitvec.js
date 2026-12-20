// Inteiros desconhecidos em binário (complemento de dois) e sua aritmética em circuitos.
//
// Cada SymInt guarda limites lo..hi dos valores possíveis; a largura de cada
// resultado sai desses limites, de modo que a aritmética nunca transborda:
// as operações são feitas módulo 2^w com w suficiente para o resultado exato.
//
// div e mod criam incógnitas auxiliares (escondidas) q e r ligadas por
//   a = b·q + r,  0 ≤ r < |b|      (divisão euclidiana: o resto nunca é negativo)
// e, com divisor desconhecido que vale 0, q = r = 0.
import { LangError } from '../lang/errors.js';
import { Node, mkVar, mkNot, mkAnd, mkOr, mkIff, mkXor, evaluate } from '../logic/circuit.js';
import { SymInt, SymEnum, show } from './values.js';

const MAX_WIDTH = 48;
const MAX_ENTRIES = 4096;

export function widthFor(lo, hi) {
  let w = 1;
  while (!(-(2 ** (w - 1)) <= lo && hi <= 2 ** (w - 1) - 1)) w++;
  if (w > MAX_WIDTH) throw new LangError(`números grandes demais para incógnitas (limite de ${MAX_WIDTH} bits)`);
  return w;
}

function constant(c) {
  if (!Number.isSafeInteger(c)) throw new LangError(`esperava um inteiro, não ${show(c)}`);
  const w = widthFor(c, c);
  const u = BigInt.asUintN(w, BigInt(c));
  const bits = [];
  for (let i = 0; i < w; i++) bits.push(((u >> BigInt(i)) & 1n) === 1n);
  return new SymInt(bits, c, c);
}

const isNum = (v) => typeof v === 'number' || typeof v === 'boolean';
const asNum = (v) => (typeof v === 'boolean' ? (v ? 1 : 0) : v);

// Converte para SymInt: número, valor lógico (convenção de Iverson), enumeração de números.
export function toSymInt(v) {
  if (v instanceof SymInt) return v;
  if (isNum(v)) return constant(asNum(v));
  if (v instanceof Node) return new SymInt([v, false], 0, 1);
  if (v instanceof SymEnum) {
    const entries = v.entries.map(([x, l]) => {
      if (!isNum(x)) throw new LangError(`esperava um número, não ${show(x)}`);
      return [asNum(x), l];
    });
    const lo = Math.min(...entries.map(([x]) => x)), hi = Math.max(...entries.map(([x]) => x));
    const w = widthFor(lo, hi);
    const bits = [];
    for (let i = 0; i < w; i++) {
      bits.push(mkOr(entries.filter(([x]) => (BigInt.asUintN(w, BigInt(x)) >> BigInt(i)) & 1n).map(([, l]) => l)));
    }
    return new SymInt(bits, lo, hi);
  }
  throw new LangError(`esperava um número, não ${show(v)}`);
}

export const isIntLike = (v) => v instanceof SymInt;

// bits de x ajustados à largura w (truncar é correto em aritmética módulo 2^w)
function fit(x, w) {
  const b = x.bits;
  if (b.length >= w) return b.slice(0, w);
  return [...b, ...Array(w - b.length).fill(b[b.length - 1])];
}

const make = (bits, lo, hi) => (lo === hi ? lo : new SymInt(bits, lo, hi));

function addBits(a, b, carry) {
  const out = [];
  for (let i = 0; i < a.length; i++) {
    const t = mkXor(a[i], b[i]);
    out.push(mkXor(t, carry));
    carry = mkOr([mkAnd([a[i], b[i]]), mkAnd([carry, t])]);
  }
  return out;
}

export function add(x, y) {
  x = toSymInt(x); y = toSymInt(y);
  const lo = x.lo + y.lo, hi = x.hi + y.hi, w = widthFor(lo, hi);
  return make(addBits(fit(x, w), fit(y, w), false), lo, hi);
}

export function sub(x, y) {
  x = toSymInt(x); y = toSymInt(y);
  const lo = x.lo - y.hi, hi = x.hi - y.lo, w = widthFor(lo, hi);
  return make(addBits(fit(x, w), fit(y, w).map(mkNot), true), lo, hi);
}

export const neg = (x) => sub(0, x);

export function mul(x, y) {
  x = toSymInt(x); y = toSymInt(y);
  const c = [x.lo * y.lo, x.lo * y.hi, x.hi * y.lo, x.hi * y.hi];
  const lo = Math.min(...c), hi = Math.max(...c), w = widthFor(lo, hi);
  if (lo === hi) return lo;
  const a = fit(x, w), b = fit(y, w);
  let acc = Array(w).fill(false);
  for (let i = 0; i < w; i++) {
    if (b[i] === false) continue;
    const row = [];
    for (let j = 0; j < w; j++) row.push(j < i ? false : mkAnd([b[i], a[j - i]]));
    acc = addBits(acc, row, false);
  }
  return make(acc, lo, hi);
}

export function pow(x, k) {
  if (!Number.isInteger(k) || k < 0) throw new LangError('expoente negativo ou não inteiro');
  let r = 1;
  for (let i = 0; i < k; i++) r = mul(r, x);
  return r;
}

// se c então x senão y
export function ite(c, x, y) {
  if (c === true) return x;
  if (c === false) return y;
  x = toSymInt(x); y = toSymInt(y);
  const lo = Math.min(x.lo, y.lo), hi = Math.max(x.hi, y.hi), w = widthFor(lo, hi);
  const a = fit(x, w), b = fit(y, w);
  return make(a.map((ai, i) => mkOr([mkAnd([c, ai]), mkAnd([mkNot(c), b[i]])])), lo, hi);
}

export function abs(x) {
  x = toSymInt(x);
  if (x.lo >= 0) return make(x.bits, x.lo, x.hi);
  if (x.hi <= 0) return neg(x);
  return ite(lt(x, 0), neg(x), x);
}

// ---------- comparações ----------
export function lt(x, y) {
  x = toSymInt(x); y = toSymInt(y);
  if (x.hi < y.lo) return true;
  if (x.lo >= y.hi) return false;
  const d = sub(x, y);
  return d.bits[d.bits.length - 1]; // sinal de x − y
}

export const le = (x, y) => mkNot(lt(y, x));

export function eq(x, y) {
  x = toSymInt(x); y = toSymInt(y);
  if (x.hi < y.lo || y.hi < x.lo) return false;
  const w = Math.max(x.bits.length, y.bits.length);
  const a = fit(x, w), b = fit(y, w);
  return mkAnd(a.map((ai, i) => mkIff(ai, b[i])));
}

// Pares [valor, literal], para operações que só sabem lidar com valores concretos.
export function entries(x) {
  const n = x.hi - x.lo + 1;
  if (n > MAX_ENTRIES) {
    throw new LangError(`esta operação precisaria testar ${n} valores de um inteiro desconhecido; o limite é ${MAX_ENTRIES}`);
  }
  const out = [];
  for (let v = x.lo; v <= x.hi; v++) {
    const l = eq(x, v);
    if (l !== false) out.push([v, l]);
  }
  return out;
}

export function decode(x, assign) {
  let u = 0n;
  x.bits.forEach((b, i) => { if (b === true || (b instanceof Node && evaluate(b, assign))) u |= 1n << BigInt(i); });
  return Number(BigInt.asIntN(x.bits.length, u));
}

// ---------- incógnitas ----------
// Incógnita inteira lo..hi em binário (as declaradas pelo usuário e as auxiliares).
export function intUnknown(label, lo, hi, owner, arg = undefined) {
  const w = widthFor(lo, hi);
  const vars = [];
  for (let i = 0; i < w; i++) {
    vars.push(mkVar({ label: `${label}[bit ${i}]`, owner, compound: true, arg, bit: i, width: w, lo, hi }));
  }
  // a restrição usa os limites que os bits representam, não os declarados
  const raw = new SymInt(vars, -(2 ** (w - 1)), 2 ** (w - 1) - 1);
  const constraint = mkAnd([le(lo, raw), le(raw, hi)]);
  const x = new SymInt(vars, lo, hi);
  return { value: x, vars, constraint, decode: (assign) => decode(x, assign) };
}

// Incógnita escondida: não aparece nos modelos nem conta como modelo distinto.
function hidden(ctx, label, lo, hi) {
  const u = { name: label, index: ctx.unknowns.length, kind: 'aux', hidden: true, vars: [], groups: [] };
  const p = intUnknown(label, lo, hi, u);
  Object.assign(u, { vars: p.vars, constraint: p.constraint, decode: p.decode, value: p.value });
  ctx.unknowns.push(u);
  return u;
}

const floorDiv = (a, b) => Math.floor(a / b);
const ceilDiv = (a, b) => Math.ceil(a / b);

// [quociente, resto] da divisão euclidiana de a por b, com a ou b desconhecidos.
export function divmod(ctx, a, b) {
  a = toSymInt(a);
  const memo = ctx.divmemo ?? (ctx.divmemo = new Map());
  if (!(b instanceof SymInt) && !(b instanceof SymEnum) && !(b instanceof Node)) {
    const m = asNum(b);
    if (m === 0) throw new LangError('divisão por zero');
    const M = Math.abs(m);
    const ends = [a.lo - (M - 1), a.hi].map((v) => v / m);
    const qlo = floorDiv(Math.min(...ends), 1), qhi = ceilDiv(Math.max(...ends), 1);
    const k = `${a.bits.map((x) => (x instanceof Node ? x.id : x)).join(',')}|${m}`;
    if (memo.has(k)) return memo.get(k);
    const q = hidden(ctx, `(… div ${m})`, qlo, qhi);
    const r = hidden(ctx, `(… mod ${m})`, 0, M - 1);
    const link = eq(a, add(mul(m, q.value), r.value));
    q.constraint = mkAnd([q.constraint, link]);
    r.constraint = mkAnd([r.constraint, link]);
    const res = [simplify(q.value), simplify(r.value)];
    memo.set(k, res);
    return res;
  }
  b = toSymInt(b);
  const A = Math.max(Math.abs(a.lo), Math.abs(a.hi)), B = Math.max(Math.abs(b.lo), Math.abs(b.hi));
  const q = hidden(ctx, '(… div …)', -(A + 1), A + 1);
  const r = hidden(ctx, '(… mod …)', 0, Math.max(0, B - 1));
  const zero = eq(b, 0);
  const link = mkAnd([
    mkOr([zero, mkAnd([eq(a, add(mul(b, q.value), r.value)), lt(r.value, abs(b))])]),
    mkOr([mkNot(zero), mkAnd([eq(q.value, 0), eq(r.value, 0)])]),
  ]);
  q.constraint = mkAnd([q.constraint, link]);
  r.constraint = mkAnd([r.constraint, link]);
  return [q.value, r.value];
}

const simplify = (x) => (x.lo === x.hi ? x.lo : x);

// a ∣ b
export function divides(ctx, a, b) {
  if (isNum(a)) return asNum(a) === 0 ? eq(b, 0) : eq(divmod(ctx, b, a)[1], 0);
  const [, r] = divmod(ctx, b, a);
  const zero = eq(a, 0);
  if (zero === true) return eq(b, 0);
  return mkAnd([mkOr([mkNot(zero), eq(b, 0)]), mkOr([zero, eq(r, 0)])]);
}
