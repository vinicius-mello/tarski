// Teoria dos números elementar com valores concretos.
import { LangError } from '../lang/errors.js';
import { FSet, Seq, Tuple, Table, show } from './values.js';

const MAX_N = 10_000_000;

function int(name, v) {
  if (!Number.isSafeInteger(v)) throw new LangError(`${name} espera inteiros, não ${show(v)}`);
  return v;
}

const mod = (a, n) => ((a % n) + n) % n;

export function gcd(a, b) {
  a = Math.abs(a); b = Math.abs(b);
  while (b) [a, b] = [b, a % b];
  return a;
}

// Bézout: [d, x, y] com a·x + b·y = d = mdc(a, b)
export function bezout(a, b) {
  let [r0, r1, x0, x1, y0, y1] = [a, b, 1, 0, 0, 1];
  while (r1 !== 0) {
    const q = Math.floor(r0 / r1);
    [r0, r1] = [r1, r0 - q * r1];
    [x0, x1] = [x1, x0 - q * x1];
    [y0, y1] = [y1, y0 - q * y1];
  }
  if (r0 < 0) [r0, x0, y0] = [-r0, -x0, -y0];
  return [r0, x0, y0];
}

export function isPrime(n) {
  if (n < 2) return false;
  if (n % 2 === 0) return n === 2;
  for (let d = 3; d * d <= n; d += 2) if (n % d === 0) return false;
  return true;
}

export function factor(n) {
  const out = [];
  for (let p = 2; p * p <= n; p += p === 2 ? 1 : 2) {
    let e = 0;
    while (n % p === 0) { n /= p; e++; }
    if (e) out.push([p, e]);
  }
  if (n > 1) out.push([n, 1]);
  return out;
}

const SUP = '⁰¹²³⁴⁵⁶⁷⁸⁹';
const sup = (e) => String(e).split('').map((d) => SUP[d]).join('');

export function powmod(a, e, n) {
  let r = 1n, b = BigInt(mod(a, n)), k = BigInt(e);
  const N = BigInt(n);
  while (k > 0n) {
    if (k & 1n) r = (r * b) % N;
    b = (b * b) % N;
    k >>= 1n;
  }
  return Number(r);
}

export function installNumberBuiltins(def, arity) {
  const ints = (name, a) => a.map((v) => int(name, v));
  const positive = (name, n) => {
    int(name, n);
    if (n < 1) throw new LangError(`${name} espera um inteiro positivo, não ${n}`);
    if (n > MAX_N) throw new LangError(`${name}: ${n} é grande demais (limite ${MAX_N})`);
    return n;
  };

  def(['mdc', 'gcd'], (a) => {
    if (a.length < 1) throw new LangError('mdc espera ao menos um argumento');
    return ints('mdc', a).reduce(gcd);
  });
  def(['mmc', 'lcm'], (a) => {
    if (a.length < 1) throw new LangError('mmc espera ao menos um argumento');
    return ints('mmc', a).reduce((x, y) => (x === 0 || y === 0 ? 0 : Math.abs(x / gcd(x, y) * y)));
  });
  def(['bézout', 'bezout'], (a) => {
    arity('bézout', a, 2);
    const [d, x, y] = bezout(...ints('bézout', a));
    return new Tuple([d, x, y]);
  });
  // os passos do algoritmo de Euclides: a = b·q + r
  def(['euclides', 'euclid'], (a) => {
    arity('euclides', a, 2);
    let [x, y] = ints('euclides', a).map(Math.abs);
    if (y === 0) throw new LangError('euclides(a, b) espera b ≠ 0');
    const [a0, b0] = [x, y];
    const rows = [];
    while (y !== 0) {
      const q = Math.floor(x / y), r = x % y;
      rows.push([String(x), String(y), String(q), String(r)]);
      [x, y] = [y, r];
    }
    return new Table(['a', 'b', 'q', 'r'], rows, `a = b·q + r em cada linha; mdc(${a0}, ${b0}) = ${x}`);
  });
  // algoritmo estendido: rᵢ = sᵢ·a + tᵢ·b em cada linha
  def(['euclides_estendido', 'extended_euclid'], (a) => {
    arity('euclides_estendido', a, 2);
    const [A, B] = ints('euclides_estendido', a);
    let [r0, r1, s0, s1, t0, t1] = [A, B, 1, 0, 0, 1];
    const fmt = (v) => show(v);
    const rows = [['0', fmt(r0), '', fmt(s0), fmt(t0)], ['1', fmt(r1), '', fmt(s1), fmt(t1)]];
    let i = 1;
    while (r1 !== 0) {
      const q = Math.floor(r0 / r1);
      [r0, r1] = [r1, r0 - q * r1];
      [s0, s1] = [s1, s0 - q * s1];
      [t0, t1] = [t1, t0 - q * t1];
      rows[rows.length - 1][2] = fmt(q);
      rows.push([String(++i), fmt(r1), '', fmt(s1), fmt(t1)]);
    }
    return new Table(['i', 'rᵢ', 'qᵢ', 'sᵢ', 'tᵢ'], rows,
      `rᵢ = sᵢ·${A} + tᵢ·${B} em cada linha; mdc = ${show(r0)} = ${show(s0)}·${A} ${t0 < 0 ? '−' : '+'} ${Math.abs(t0)}·${B}`);
  });
  def(['primo', 'prime', 'é_primo'], (a) => {
    arity('primo', a, 1);
    return isPrime(int('primo', a[0]));
  });
  // primos(n): primos até n, pelo crivo de Eratóstenes; primos(A): os primos de A
  def(['primos', 'primes'], (a) => {
    arity('primos', a, 1);
    if (a[0] instanceof FSet) return FSet.from(a[0].values().filter((v) => Number.isInteger(v) && isPrime(v)));
    const n = positive('primos', a[0]);
    const composite = new Uint8Array(n + 1);
    const out = [];
    for (let i = 2; i <= n; i++) {
      if (composite[i]) continue;
      out.push(i);
      for (let j = i * i; j <= n; j += i) composite[j] = 1;
    }
    return FSet.from(out);
  });
  def(['divisores', 'divisors'], (a) => {
    arity('divisores', a, 1);
    const n = positive('divisores', Math.abs(int('divisores', a[0])) || NaN);
    const out = [];
    for (let d = 1; d * d <= n; d++) if (n % d === 0) out.push(d, n / d);
    return FSet.from(out);
  });
  // fatoração: lista de pares (p, e); fatoração_texto dá "2³ · 3² · 5"
  def(['fatoração', 'fatoracao', 'fatores', 'factor', 'factorize'], (a) => {
    arity('fatoração', a, 1);
    return new Seq(factor(positive('fatoração', a[0])).map(([p, e]) => new Tuple([p, e])));
  });
  def(['fatoração_texto', 'fatoracao_texto', 'factor_text'], (a) => {
    arity('fatoração_texto', a, 1);
    const n = positive('fatoração_texto', a[0]);
    if (n === 1) return '1';
    return factor(n).map(([p, e]) => (e === 1 ? `${p}` : `${p}${sup(e)}`)).join(' · ');
  });
  def(['φ', 'phi', 'euler', 'totiente', 'totient'], (a) => {
    arity('φ', a, 1);
    return factor(positive('φ', a[0])).reduce((acc, [p, e]) => acc * (p - 1) * p ** (e - 1), 1);
  });
  // potência modular: a^e mod n, sem estourar (útil para Fermat e Euler)
  def(['potmod', 'powmod'], (a) => {
    arity('potmod', a, 3);
    const [b, e, n] = ints('potmod', a);
    if (e < 0) throw new LangError('potmod: expoente negativo');
    if (n < 1) throw new LangError('potmod: o módulo deve ser positivo');
    return powmod(b, e, n);
  });
  // inverso de a módulo n (existe se e só se mdc(a, n) = 1)
  def(['inverso', 'inverse', 'inv'], (a) => {
    arity('inverso', a, 2);
    const [x, n] = ints('inverso', a);
    if (n < 1) throw new LangError('inverso: o módulo deve ser positivo');
    const [d, s] = bezout(mod(x, n), n);
    if (d !== 1) throw new LangError(`${x} não tem inverso módulo ${n}: mdc(${x}, ${n}) = ${d}`);
    return mod(s, n);
  });
  // ℤₙ = {0, 1, …, n − 1}
  def(['Z', 'ℤ'], (a) => {
    arity('ℤ', a, 1);
    const n = positive('ℤ', a[0]);
    return FSet.from(Array.from({ length: n }, (_, i) => i));
  });
}
