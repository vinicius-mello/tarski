import { test } from 'node:test';
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { texts, errorOf } from './helpers.js';
import { Interpreter } from '../src/index.js';

const one = (src) => { const t = texts(src); return t[t.length - 1]; };

test('funções de teoria dos números', () => {
  assert.equal(one('mdc(252, 198)'), '18');
  assert.equal(one('mdc(12, 18, 27)'), '3');
  assert.equal(one('mmc(4, 6, 10)'), '60');
  assert.equal(one('bézout(252, 198)'), '(18, 4, −5)');
  assert.match(one('euclides(252, 198)'), /36  │ 18  │ 2 │ 0\na = b·q \+ r em cada linha; mdc\(252, 198\) = 18$/);
  assert.match(one('euclides_estendido(252, 198)'), /mdc = 18 = 4·252 − 5·198$/);
  assert.equal(one('primos(30)'), '{2, 3, 5, 7, 11, 13, 17, 19, 23, 29}');
  assert.equal(one('primos({1, 4, 7, 9, 11})'), '{7, 11}');
  assert.equal(one('primo(561)'), 'F');
  assert.equal(one('fatoração_texto(360)'), '"2³ · 3² · 5"');
  assert.equal(one('fatoração(12)'), '[(2, 2), (3, 1)]');
  assert.equal(one('φ(36)'), '12');
  assert.equal(one('potmod(2, 560, 561)'), '1');
  assert.equal(one('inverso(7, 26)'), '15');
  assert.match(errorOf('inverso(6, 26)'), /não tem inverso módulo 26: mdc\(6, 26\) = 2/);
  assert.equal(one('divisores(28)'), '{1, 2, 4, 7, 14, 28}');
  assert.equal(one('ℤ(4)'), '{0, 1, 2, 3}');
});

test('divisão euclidiana concreta: a = b·(a div b) + a mod b, 0 ≤ a mod b < |b|', () => {
  for (const [a, b] of [[7, 2], [-7, 2], [7, -2], [-7, -2], [0, 5], [12, 4]]) {
    const q = Number(one(`${a} div (${b})`).replace('−', '-'));
    const r = Number(one(`${a} mod (${b})`).replace('−', '-'));
    assert.equal(b * q + r, a, `${a}, ${b}`);
    assert.ok(r >= 0 && r < Math.abs(b), `${a}, ${b}`);
  }
});

test('congruências', () => {
  assert.equal(one('17 ≡ 2 (mod 5)'), 'V');
  assert.equal(one('17 ≡ 3 (mod 5)'), 'F');
  assert.equal(one('-1 ≡ 4 (mod 5) ∧ 10 ≡ 0 (mod 5)'), 'V');
  assert.equal(one('x : 0..104\nmodelos(x ≡ 2 (mod 3) ∧ x ≡ 3 (mod 5) ∧ x ≡ 2 (mod 7))'), '1. x = 23');
  // ≡ continua sendo equivalência de fórmulas
  assert.equal(one('p, q : 𝔹\n(p → q) ≡ (¬q → ¬p)'), 'equivalentes');
});

test('equações diofantinas e divisão com incógnitas', () => {
  const XY = 'x, y : -50..50\n';
  assert.equal(one(XY + 'sat(6·x + 9·y = 7)'), 'insatisfatível');
  assert.equal(one(XY + '|modelos(252·x + 198·y = 18)|'), '7');
  assert.equal(one('a, q, r : -1000..1000\n|modelos(a = 17 ∧ a = 5·q + r ∧ 0 ≤ r ∧ r < 5)|'), '1');
  assert.equal(one('n : 1..1000\nmodelos(n mod 7 = 3 ∧ n mod 11 = 5 ∧ n div 13 = 20)'), '1. n = 269');
  assert.equal(one('w : -20..200\nmodelos(w · w = 144)'), '1. w = −12\n2. w = 12');
  assert.equal(one('a, b : -30..30\nválida(b ≠ 0 → a = b · (a div b) + a mod b ∧ 0 ≤ a mod b ∧ a mod b < |b|)'), 'válida');
  assert.equal(one('z : 0..500\nválida(z mod 6 = 0 ↔ (2 ∣ z ∧ 3 ∣ z))'), 'válida');
  assert.match(one('z : 0..500\nválida(z mod 4 = 0 ↔ (2 ∣ z))'), /^não é válida — contraexemplo: z = /);
  assert.equal(one('c : 1..100\nmodelos(Σ {d | d ∈ 1..100, d ∣ c} = 2 · c)'), '1. c = 6\n2. c = 28');
});

test('limites das incógnitas binárias são respeitados', () => {
  assert.equal(one('x : -50..50\n|modelos(x · x ≥ 0)|'), '101');
  assert.equal(one('x : 10..200\nsat(x < 10)'), 'insatisfatível');
  assert.equal(one('x : 10..200\nsat(x > 200)'), 'insatisfatível');
});

test('aritmética binária confere com a concreta (valores aleatórios)', () => {
  let seed = 12345;
  const rand = (lo, hi) => { seed = (seed * 1103515245 + 12345) % 2 ** 31; return lo + (seed % (hi - lo + 1)); };
  const ops = ['+', '-', '·', 'div', 'mod'];
  const it = new Interpreter();
  it.run('x : -300..300\ny : -70..70\nz : -30000..30000');
  for (let k = 0; k < 120; k++) {
    const op = ops[k % ops.length];
    const a = rand(-300, 300);
    let b = rand(-70, 70);
    if ((op === 'div' || op === 'mod') && b === 0) b = 7;
    const expected = it.run(`(${a}) ${op} (${b})`).outputs[0].text;
    const got = it.run(`m ≔ modelo(x = ${a} ∧ y = ${b} ∧ z = x ${op} y)\nm[z]`);
    assert.equal(got.error, null);
    assert.equal(got.outputs[0].text, expected, `${a} ${op} ${b}`);
  }
  for (let k = 0; k < 60; k++) {
    const a = rand(-300, 300), b = rand(-70, 70);
    for (const op of ['<', '≤', '∣']) {
      const expected = it.run(`(${a}) ${op} (${b})`).outputs[0].text;
      const got = it.run(`sat(x = ${a} ∧ y = ${b} ∧ x ${op} y)`).outputs[0].text;
      assert.equal(got === 'insatisfatível' ? 'F' : 'V', expected, `${a} ${op} ${b}`);
    }
  }
});

test('o exemplo de teoria dos números roda', () => {
  const t = texts(readFileSync(new URL('../exemplos/numeros.tarski', import.meta.url), 'utf8'));
  assert.ok(t.length > 10);
});
