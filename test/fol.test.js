import { test } from 'node:test';
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { texts, errorOf } from './helpers.js';

const one = (src) => { const t = texts(src); return t[t.length - 1]; };
const W = `W ≔ mundo("a: quadrado azul (1, 5); b: triângulo cinza (3, 4); c: círculo rosa (5, 5); d: quadrado cinza (2, 2); e: triângulo rosa (4, 1)")\n`;

test('os exercícios do Mundo de Tarski de lpo.tex', () => {
  const cases = [
    ['∀x (Quad(x) → (Azul(x) ∨ Cinza(x)))', true],
    ['∃x (Tri(x) ∧ Rosa(x) ∧ ∃y AcimaDe(y, x))', true],
    ['∀x (Circ(x) → ∀y (Quad(y) → EsquerdaDe(y, x)))', true],
    ['∃x ∃y (x ≠ y ∧ Azul(x) ∧ Azul(y))', false],
    ['∀x (Tri(x) → ∃y (Quad(y) ∧ AcimaDe(y, x)))', true],
    ['∃x ∀y (Azul(y) → EsquerdaDe(x, y))', false],
    ['∀x ∃y (x ≠ y ∧ (AcimaDe(x, y) ∨ AcimaDe(y, x)))', true],
    ['∀x (Rosa(x) → ∃y (Cinza(y) ∧ EsquerdaDe(y, x)))', true],
    ['¬∃x (Circ(x) ∧ ∀y (Tri(y) → AcimaDe(y, x)))', true],
    ['∀x ∀y ((AcimaDe(x, y) ∧ AcimaDe(y, x)) → x = y)', true],
    ['∃x (Quad(x) ∧ ∀y (x ≠ y → ¬EsquerdaDe(y, x)))', true],
  ];
  for (const [phi, expected] of cases) {
    assert.match(one(W + `W ⊨ ${phi}`), new RegExp(`^${expected ? 'verdadeira' : 'falsa'}`), phi);
  }
});

test('testemunhas e contraexemplos', () => {
  assert.equal(one(W + 'W ⊨ ∃x (Tri(x) ∧ Rosa(x))'), 'verdadeira — testemunha: x = e');
  assert.equal(one(W + 'W ⊨ ∀x (Quad(x) → Azul(x))'), 'falsa — contraexemplo: x = d');
  assert.equal(one(W + 'W ⊨ ∀x ∀y (x = y ∨ ¬MesmaLinha(x, y))'), 'falsa — contraexemplo: x = a, y = c');
  assert.equal(one(W + 'W ⊨ Quad(a) ∧ Azul(a)'), 'verdadeira');
});

test('predicados e atributos', () => {
  assert.equal(one(W + 'W ⊨ AcimaDe(a, d) ∧ EsquerdaDe(a, c) ∧ ¬EsquerdaDe(c, a)'), 'verdadeira');
  assert.equal(one(W + 'W ⊨ MesmaLinha(a, c) ∧ MesmaForma(a, d) ∧ MesmaCor(b, d)'), 'verdadeira');
  assert.equal(one('V ≔ mundo(3, "a: quad azul (1, 1); b: tri azul (2, 2); c: circ azul (3, 3)")\nV ⊨ Entre(a, b, c)'), 'verdadeira');
  assert.equal(one('V ≔ mundo(3, "a: quad azul (1, 1); b: tri azul (2, 2); c: circ azul (3, 3)")\nV ⊨ Entre(b, a, c)'), 'falsa');
  assert.equal(one('V ≔ mundo(3, "a: quad azul (1, 1); b: tri azul (1, 2)")\nV ⊨ Adjacente(a, b)'), 'verdadeira');
  assert.equal(one(W + '{forma(o) | o ∈ objetos(W)}'), '{"circ", "quad", "tri"}');
  assert.equal(one(W + '|{o ∈ objetos(W) | Quad(o)}|'), '2');
});

test('mundos: erros de descrição', () => {
  assert.match(errorOf('mundo("a: losango azul (1, 1)")'), /forma desconhecida/);
  assert.match(errorOf('mundo("a: quad azul (1, 1); b: tri cinza (1, 1)")'), /mesma casa/);
  assert.match(errorOf('mundo(3, "a: quad azul (4, 1)")'), /fora do tabuleiro/);
  assert.match(errorOf('∀x Quad(x)'), /quantificador sem domínio/);
  assert.match(errorOf('universo ≔ 1..3\n∀x x > 0 ∧ x < 5'), /só alcança a fórmula logo à frente/);
});

test('mundos desconhecidos', () => {
  const N = 'N : mundos(3, 3)\n';
  assert.equal(one(N + 'válida(N ⊨ ¬∀x Quad(x) ↔ ∃x ¬Quad(x))'), 'válida');
  assert.equal(one(N + 'válida(N ⊨ ∀x ∀y (EsquerdaDe(x, y) → ¬EsquerdaDe(y, x)))'), 'válida');
  assert.equal(one(N + 'sat(N ⊨ ∀x ∃y (MesmaLinha(x, y) ∧ x ≠ y) ∧ ¬∃y ∀x MesmaLinha(x, y))'), 'insatisfatível');
  assert.equal(one('N : mundos(3, 4)\nsat(N ⊨ ∀x ∃y (MesmaLinha(x, y) ∧ x ≠ y) ∧ ¬∃y ∀x MesmaLinha(x, y))').startsWith('satisfatível'), true);
  // o mundo construído satisfaz mesmo as sentenças
  assert.equal(one('M : mundos(4, 3)\nφ ≔ M ⊨ ∀x (Tri(x) → ∃y (Quad(y) ∧ AcimaDe(y, x))) ∧ ∃x Tri(x)\nm ≔ modelo(φ)\nm[M] ⊨ ∀x (Tri(x) → ∃y (Quad(y) ∧ AcimaDe(y, x))) ∧ ∃x Tri(x)'), 'verdadeira');
  // casas distintas: 4 objetos num tabuleiro 2 × 2 ocupam todas as casas
  assert.equal(one('M : mundos(2, 4)\nválida(M ⊨ ∀x ∃y (x ≠ y ∧ MesmaLinha(x, y)))'), 'válida');
  // contagem: posições de 2 objetos num tabuleiro 2 × 2, ignorando forma e cor = 4 · 3
  assert.equal(one('M : mundos(2, 2)\n|modelos(M ⊨ Quad(a) ∧ Azul(a) ∧ Quad(b) ∧ Azul(b))|'), '12');
});

test('estruturas abstratas com universo', () => {
  const U = 'universo ≔ 1..3\nP, Q : 𝒫(universo)\nR : 𝒫(universo × universo)\n';
  assert.equal(one(U + 'válida((∀x : P(x) ∧ Q(x)) ↔ (∀x P(x)) ∧ (∀x Q(x)))'), 'válida');
  assert.match(one(U + 'válida((∃x : P(x) ∧ Q(x)) ↔ (∃x P(x)) ∧ (∃x Q(x)))'), /^não é válida/);
  assert.equal(one(U + 'válida((∃y ∀x R(x, y)) → ∀x ∃y R(x, y))'), 'válida');
  assert.match(one(U + 'válida((∀x ∃y R(x, y)) → ∃y ∀x R(x, y))'), /^não é válida — contraexemplo: R = /);
});

test('os exemplos rodam', () => {
  for (const name of ['mundo', 'lpo']) {
    const t = texts(readFileSync(new URL(`../exemplos/${name}.tarski`, import.meta.url), 'utf8'));
    assert.ok(t.length > 5, name);
  }
});
