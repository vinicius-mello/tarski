import { test } from 'node:test';
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { texts, errorOf } from './helpers.js';

const one = (src) => { const t = texts(src); return t[t.length - 1]; };
const P = 'p, q, r : 𝔹\n';

test('satisfatibilidade e validade', () => {
  assert.equal(one(P + 'sat(p ∧ ¬p)'), 'insatisfatível');
  assert.equal(one(P + 'sat(p ∧ ¬q)'), 'satisfatível: p = V, q = F');
  assert.equal(one(P + 'válida(p ∨ ¬p)'), 'válida');
  assert.equal(one(P + 'válida(p → q)'), 'não é válida — contraexemplo: p = V, q = F');
  assert.equal(one(P + 'sat({p, q, ¬r})'), 'satisfatível: p = V, q = V, r = F');
  assert.equal(one('sat(⊤)'), 'satisfatível: (nenhuma incógnita)');
  assert.equal(one('válida(1 < 2)'), 'válida');
});

test('equivalência e consequência', () => {
  assert.equal(one(P + 'p → q ≡ ¬q → ¬p'), 'equivalentes');
  assert.equal(one(P + 'p ∧ (q ∨ r) ≡ (p ∧ q) ∨ (p ∧ r)'), 'equivalentes');
  assert.match(one(P + 'p → q ≡ q → p'), /^não são equivalentes — contraexemplo: p = F, q = V/);
  assert.equal(one(P + '{p ∨ q, ¬p} ⊨ q'), 'é consequência lógica');
  assert.match(one(P + '{p → q, ¬p} ⊨ ¬q'), /^não é consequência lógica/);
  assert.equal(one(P + '∀ x ∈ {p, q} : válida(x ∨ ¬x)'), 'verdadeira');
});

test('tabela-verdade', () => {
  assert.equal(one(P + 'tabela(p ∧ q)'), [
    'p  q  │ p ∧ q',
    '──────┼──────',
    'V  V  │   V  ',
    'V  F  │   F  ',
    'F  V  │   F  ',
    'F  F  │   F  ',
  ].join('\n'));
  assert.match(errorOf('x : 1..3\ntabela(x = 1)'), /só aceita incógnitas lógicas/);
});

test('formas normais canônicas', () => {
  assert.equal(one(P + 'fnd(p ⊕ q)'), '(p ∧ ¬q) ∨ (¬p ∧ q)');
  assert.equal(one(P + 'fnc(p ↔ q)'), '(¬p ∨ q) ∧ (p ∨ ¬q)');
  assert.equal(one(P + 'φ ≔ (p → q) ∧ (q → r)\nfnd(φ) ≡ φ'), 'equivalentes');
  assert.equal(one(P + 'φ ≔ (p → q) ∧ (q → r)\nfnc(φ) ≡ φ'), 'equivalentes');
  assert.equal(one(P + 'fnd(p ∧ ¬p)'), 'F');
});

test('modelos e contagem', () => {
  assert.equal(one(P + '|modelos(p ∨ q ∨ r)|'), '7');
  assert.equal(one(P + '|modelos(p ∨ ¬p)|'), '2');
  assert.equal(one(P + '|modelos(p ∧ ¬p)|'), '0');
  assert.match(errorOf(P + 'modelos(p ∨ q ∨ r, 3)'), /mais de 3 modelos/);
  assert.equal(one(P + 'm ≔ modelo(p ∧ ¬q)\nm[p ∨ q]'), 'V');
});

test('incógnitas em conjuntos finitos', () => {
  assert.equal(one('x : 0..9\nsat(x · x = 49)'), 'satisfatível: x = 7');
  assert.equal(one('x, y : 1..6\n|modelos(x + y = 7)|'), '6');
  assert.equal(one('x, y : 1..6\n|modelos(x < y)|'), '15');
  assert.equal(one('x : 1..10\n|modelos(x ∈ {2, 4, 6, 20})|'), '3');
  assert.equal(one('x : 1..10\nm ≔ modelo(x² = 64)\nm[x + 1]'), '9');
  // soma de valores lógicos (convenção de Iverson): exatamente dois verdadeiros
  assert.equal(one(P + '|modelos(Σ{v | v ∈ [p, q, r]} = 2)|'.replace('[p, q, r]', '{p, q, r}')), '3');
});

test('funções desconhecidas', () => {
  const F = 'A ≔ 1..3\nB ≔ 1..4\nf : A → B\n';
  const inj = 'injetiva ≔ ∀ a, b ∈ A : a ≠ b → f(a) ≠ f(b)\n';
  assert.equal(one(F + inj + '|modelos(injetiva)|'), '24'); // 4 · 3 · 2
  assert.equal(one(F + 'sobre ≔ ∀ b ∈ B : ∃ a ∈ A : f(a) = b\nsat(sobre)'), 'insatisfatível');
  assert.equal(one('f : 1..3 → 1..3\n|modelos(∀ a ∈ 1..3 : f(f(a)) = a)|'), '4'); // involuções
  assert.equal(one('f : 1..2 → 𝔹\n|modelos(f(1) ∨ f(2))|'), '3');
  assert.match(errorOf('f : 1..2 → 1..2\nf(5)'), /não está no domínio/);
});

test('exemplos de ~/code/z3', () => {
  const run = (name) => texts(readFileSync(new URL(`../exemplos/${name}.tarski`, import.meta.url), 'utf8'));
  const cantores = run('cantores');
  assert.match(cantores[0], /^satisfatível: A = F, B = ., C = V, D = F, E = ., F = V, G = F/);
  assert.equal(cantores[1], '6');
  assert.equal(cantores[2], 'é consequência lógica');
  const lampadas = run('lampadas');
  assert.match(lampadas[0], /^satisfatível/);
  assert.equal(lampadas[1].split('\n').length, 2);
  assert.deepEqual(run('senha'), ['satisfatível: d = {1 ↦ 1, 2 ↦ 6, 3 ↦ 4}', '1']);
  const sudoku = run('sudoku');
  assert.equal(sudoku[0].split('\n')[0], '5 3 4 6 7 8 9 1 2');
  assert.equal(sudoku[1], '1');
});
