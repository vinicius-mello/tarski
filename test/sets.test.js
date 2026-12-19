import { test } from 'node:test';
import assert from 'node:assert/strict';
import { texts, errorOf } from './helpers.js';

const one = (src) => { const t = texts(src); return t[t.length - 1]; };
const U = 'U ≔ 1..4\nA, B, C : 𝒫(U)\n';

test('conjuntos desconhecidos: identidades e contraexemplos', () => {
  assert.equal(one(U + 'válida(A ∖ (B ∪ C) = (A ∖ B) ∩ (A ∖ C))'), 'válida');
  assert.equal(one(U + 'válida(A ∪ (B ∩ C) = (A ∪ B) ∩ (A ∪ C))'), 'válida');
  assert.equal(one(U + 'válida(A △ B = (A ∖ B) ∪ (B ∖ A))'), 'válida');
  assert.equal(one(U + 'válida(A ⊆ B ↔ A ∩ B = A)'), 'válida');
  const r = one(U + 'válida(A ∖ (B ∖ C) = (A ∖ B) ∖ C)');
  assert.match(r, /^não é válida — contraexemplo: A = \{.*\}, B = .*, C = /);
  // o contraexemplo é genuíno
  assert.equal(one(U + 'm ≔ modelo(A ∖ (B ∖ C) ≠ (A ∖ B) ∖ C)\nm[A ∖ (B ∖ C) = (A ∖ B) ∖ C]'), 'F');
});

test('conjuntos desconhecidos: contagem e cardinalidade', () => {
  assert.equal(one('S : 𝒫(1..5)\n|modelos(S = S)|'), '32');
  assert.equal(one('S : 𝒫(1..5)\n|modelos(|S| = 2)|'), '10');            // C(5, 2)
  assert.equal(one('S : 𝒫(1..6)\n|modelos(2 ∈ S ∧ 3 ∉ S)|'), '16');
  assert.equal(one('S, T : 𝒫(1..3)\n|modelos(S ⊆ T)|'), '27');              // 3ⁿ
  assert.equal(one('S : 𝒫(1..6)\nsat(Σ{x | x ∈ S} = 15 ∧ |S| = 3)'), 'satisfatível: S = {4, 5, 6}');
  assert.equal(one('S : 𝒫(1..4)\nm ≔ modelo(S = {x ∈ 1..4 | x mod 2 = 0})\nm[S]'), '{2, 4}');
  assert.equal(one('S : 𝒫(1..4)\n|modelos(∀ x ∈ S : x > 2)|'), '4');
  assert.equal(one('S : 𝒫(1..4)\n|modelos(∃ x ∈ S : x > 2)|'), '12');
  assert.equal(one('S : 𝒫(1..3)\n|modelos(S ∈ 𝒫({1, 2}))|'), '4');
  assert.equal(one('|𝒫(1..30)|'), '1073741824');
});

test('relações conhecidas', () => {
  const R = 'A ≔ 1..3\nR ≔ {(1, 2), (2, 3)}\n';
  assert.equal(one(R + 'R⁻¹'), '{(2, 1), (3, 2)}');
  assert.equal(one(R + 'R ∘ R'), '{(1, 3)}');
  assert.equal(one(R + 'R^2'), '{(1, 3)}');
  assert.equal(one(R + 'R^3'), '∅');
  assert.equal(one(R + 'R⁺'), '{(1, 2), (1, 3), (2, 3)}');
  assert.equal(one(R + 'R(1, 2)'), 'V');
  assert.equal(one(R + 'dom(R)'), '{1, 2}');
  assert.equal(one(R + 'img(R)'), '{2, 3}');
  assert.equal(one(R + 'transitiva(R)'), 'F');
  assert.equal(one(R + 'transitiva(R⁺)'), 'V');
  assert.equal(one(R + 'fecho_simétrico(R)'), '{(1, 2), (2, 1), (2, 3), (3, 2)}');
  // S ∘ R: primeiro R, depois S
  assert.equal(one('R ≔ {(1, 2)}\nS ≔ {(2, 3)}\nS ∘ R'), '{(1, 3)}');
  assert.equal(one('R ≔ {(1, 2)}\nS ≔ {(2, 3)}\nR ∘ S'), '∅');
  const D = 'A ≔ 1..12\nD ≔ {(a, b) | a, b ∈ A, a ∣ b}\n';
  assert.equal(one(D + 'ordem(D, A)'), 'V');
  assert.equal(one(D + 'ordem_total(D, A)'), 'F');
  const E = 'A ≔ 0..9\nE ≔ {(a, b) | a, b ∈ A, a mod 3 = b mod 3}\n';
  assert.equal(one(E + 'equivalência(E, A)'), 'V');
  assert.equal(one(E + 'classes(E, A)'), '{{1, 4, 7}, {2, 5, 8}, {0, 3, 6, 9}}');
  assert.equal(one(E + 'partição(classes(E, A), A)'), 'V');
});

test('relações desconhecidas', () => {
  const R = 'A ≔ 1..3\nR : 𝒫(A × A)\n';
  // a "demonstração" de que simétrica + transitiva ⟹ reflexiva falha
  assert.match(one(R + 'sat(simétrica(R) ∧ transitiva(R) ∧ ¬reflexiva(R, A))'), /^satisfatível: R = /);
  assert.equal(one(R + 'válida(simétrica(R) ∧ transitiva(R) → simétrica(R⁻¹))'), 'válida');
  assert.equal(one(R + 'válida(transitiva(R⁺))'), 'válida');
  assert.equal(one(R + 'válida(R ⊆ R⁺)'), 'válida');
  assert.equal(one(R + 'válida((R⁻¹)⁻¹ = R)'), 'válida');
  // números de Bell: relações de equivalência em conjuntos de 1 a 4 elementos
  const bell = [1, 2, 3, 4].map((n) => one(`A ≔ 1..${n}\nR : 𝒫(A × A)\n|modelos(equivalência(R, A))|`));
  assert.deepEqual(bell, ['1', '2', '5', '15']);
  // ordens parciais em 3 elementos: 19
  assert.equal(one(R + '|modelos(ordem(R, A))|'), '19');
  assert.equal(one(R + '|modelos(ordem_total(R, A))|'), '6');
  assert.equal(one(R + '|modelos(função(R, A, A))|'), '27');
});

test('funções: composição, inversa, imagem', () => {
  const F = 'f : 1..3 → 1..3\ng : 1..3 → 1..3\nA ≔ 1..3\n';
  // g ∘ f injetora ⟹ f injetora (válido) e ⟹ g injetora (inválido em geral, mas aqui A = B = C finitos!)
  assert.equal(one(F + 'válida(injetora(g ∘ f) → injetora(f))'), 'válida');
  assert.equal(one('f : 1..2 → 1..3\ng : 1..3 → 1..2\nválida(injetora(g ∘ f) → injetora(g))').startsWith('não é válida'), true);
  assert.equal(one(F + '|modelos(bijetora(f, A))|'), '6');
  assert.equal(one(F + '|modelos(f ∘ f = f)|'), '10'); // idempotentes em 3 elementos
  const h = 'h ≔ modelo(f(1) = 2 ∧ f(2) = 3 ∧ f(3) = 1)[f]\n';
  assert.equal(one('f : 1..3 → 1..3\n' + h + 'h⁻¹'), '{1 ↦ 3, 2 ↦ 1, 3 ↦ 2}');
  assert.equal(one('f : 1..3 → 1..3\n' + h + 'h^3'), '{1 ↦ 1, 2 ↦ 2, 3 ↦ 3}');
  assert.equal(one('f : 1..3 → 1..3\n' + h + 'img(h)'), '{1, 2, 3}');
  assert.equal(one(F + '|modelos(|img(f)| = 2)|'), '18');
  assert.match(errorOf('f : 1..2 → 1..2\nk ≔ modelo(f(1) = 1 ∧ f(2) = 1)[f]\nk⁻¹'), /não é injetora/);
});

test('somas sobre conjuntos desconhecidos', () => {
  assert.equal(one('S : 𝒫(1..6)\nsat(Σ{x | x ∈ S} = 20 ∧ |S| = 3)'), 'insatisfatível');
  assert.equal(one('S : 𝒫(1..6)\n|modelos(Σ{x | x ∈ S} = 10)|'), '5'); // {4,6} {1,3,6} {1,4,5} {2,3,5} {1,2,3,4}
});
