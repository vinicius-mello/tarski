import { test } from 'node:test';
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { texts, errorOf } from './helpers.js';
import { Interpreter } from '../src/index.js';

const one = (src) => { const t = texts(src); return t[t.length - 1]; };
const ABC = 'A ≔ {1, 2, 3, 4}\nB ≔ {3, 4, 5}\nC ≔ {4, 6, 7}\nU ≔ 1..9\n';

test('venn com expressão: regiões sombreadas', () => {
  assert.equal(one(ABC + 'venn(A ∖ (B ∪ C))'), 'Venn de A ∖ (B ∪ C) — regiões: A ∩ Bᶜ ∩ Cᶜ');
  // De Morgan: os dois lados sombreiam as mesmas regiões
  const l = one(ABC + 'venn(U ∖ (A ∪ B))').split(' — ')[1];
  const r = one(ABC + 'venn((U ∖ A) ∩ (U ∖ B))').split(' — ')[1];
  assert.equal(l, r);
  assert.equal(l, 'regiões: fora de A, B');
  assert.equal(one(ABC + 'venn(A ∩ B)'), 'Venn de A ∩ B — regiões: A ∩ B');
  assert.match(errorOf(ABC + 'D ≔ {9}\nvenn(A ∪ B ∪ C ∪ D)'), /o limite é 3/);
});

test('venn com elementos', () => {
  assert.equal(one(ABC + 'venn(A, B)'), 'Venn — A ∩ Bᶜ: 1, 2; Aᶜ ∩ B: 5; A ∩ B: 3, 4');
  assert.match(one(ABC + 'venn(A, B, C, U)'), /^Venn — fora: 8, 9;/);
});

test('hasse: coberturas e verificação da ordem', () => {
  assert.equal(one('hasse({(a, b) ∈ (1..6) × (1..6) | a ∣ b})'),
    'diagrama de Hasse — coberturas: 1 ⋖ 2, 1 ⋖ 3, 1 ⋖ 5, 2 ⋖ 4, 2 ⋖ 6, 3 ⋖ 6');
  assert.match(errorOf('hasse({(1, 2), (2, 1)})'), /não é uma ordem parcial/);
  assert.match(errorOf('hasse({(1, 2), (2, 3)})'), /não é transitiva — falta \(1, 3\)/);
  assert.match(errorOf('S : 𝒫({1, 2} × {1, 2})\nhasse(S)'), /ainda tem incógnitas/);
});

test('grafo e setas', () => {
  assert.equal(one('grafo({(1, 2), (2, 2)})'), 'grafo com 2 vértices e 2 arestas');
  assert.equal(one('f(x) ≔ x mod 3\nsetas(f, 1..4)'), '1 ↦ 1, 2 ↦ 2, 3 ↦ 0, 4 ↦ 1');
  assert.equal(one('g : 1..2 → 1..2\nm ≔ modelo(g(1) = 2 ∧ g(2) = 1)\nsetas(m[g])'), '1 ↦ 2, 2 ↦ 1');
  assert.match(errorOf('h(x) ≔ x\nsetas(h)'), /diga o domínio/);
});

test('o SVG é gerado e tem ids únicos', () => {
  const it = new Interpreter();
  const r = it.run(ABC + 'venn(A ∖ B)\nvenn(A ∖ B)\ngrafo({(1, 2)})');
  const svgs = r.outputs.map((o) => o.value.svg);
  assert.ok(svgs.every((s) => s.startsWith('<svg')));
  const ids = svgs.flatMap((s) => [...s.matchAll(/id="([^"]+)"/g)].map((m) => m[1]));
  assert.equal(new Set(ids).size, ids.length);
});

test('o exemplo de diagramas roda', () => {
  const t = texts(readFileSync(new URL('../exemplos/diagramas.tarski', import.meta.url), 'utf8'));
  assert.ok(t.length > 10);
});
