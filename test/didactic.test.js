import { test } from 'node:test';
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { texts, errorOf } from './helpers.js';
import { Interpreter } from '../src/index.js';

const one = (src) => { const t = texts(src); return t[t.length - 1]; };
const P = 'p, q, r : 𝔹\n';

// a última linha de uma derivação, sem o «≡» nem a lei
const last = (txt) => txt.split('\n').pop().replace(/^[≡ ] /, '').replace(/\s+\(.*\)$/, '');

test('fnc_passos: cada passo é equivalente ao anterior e o fim é uma FNC', () => {
  const it = new Interpreter();
  for (const f of ['¬(p → q) ∨ (p ↔ r)', 'p ⊕ q', '(p ∧ q) ∨ (q ∧ r) ∨ ¬p', '¬(p ↔ (q ∨ ¬r))', 'p ∨ ¬p', 'p ∧ ¬p']) {
    for (const kind of ['fnc', 'fnd']) {
      const r = it.run(P + `${kind}_passos(${f})`);
      assert.equal(r.error, null, f);
      const steps = r.outputs.at(-1).value.steps.map((s) => s.expr);
      for (const s of steps) {
        const eq = it.run(P + `(${f}) ≡ (${s})`).outputs.at(-1).text;
        assert.equal(eq, 'equivalentes', `${kind}: ${f} ⟶ ${s}`);
      }
      const end = steps.at(-1);
      // forma: na FNC, nenhum ∧ dentro de parênteses; na FND, nenhum ∨
      const inner = kind === 'fnc' ? '∧' : '∨';
      const groups = end.match(/\(([^()]*)\)/g) ?? [];
      assert.ok(groups.every((g) => !g.includes(inner)), `${kind}: ${end}`);
      assert.ok(!/[→↔⊕]|¬\(|¬¬/.test(end), `${kind}: ${end}`);
    }
  }
});

test('fnc_passos nomeia as leis', () => {
  const t = one(P + 'fnc_passos(¬(p → q))');
  assert.match(t, /φ → ψ ≡ ¬φ ∨ ψ/);
  assert.match(t, /De Morgan/);
  assert.match(t, /dupla negação/);
  assert.equal(last(t), 'p ∧ ¬q');
  assert.equal(last(one(P + 'fnc_passos(p ∨ ¬p)')), '⊤');
});

test('dpll', () => {
  const unsat = one(P + 'dpll((p ∨ q) ∧ (¬p ∨ q) ∧ (p ∨ ¬q) ∧ (¬p ∨ ¬q))');
  assert.match(unsat, /^cláusulas: C1 = \(p ∨ q\), C2 = \(¬p ∨ q\), C3 = \(p ∨ ¬q\), C4 = \(¬p ∨ ¬q\)/);
  assert.match(unsat, /p = V: q = V {2}\(C2\), ✗ C4 falsa/);
  assert.match(unsat, /insatisfatível/);
  const sat = one(P + 'dpll((p → q) ∧ (q → r) ∧ p)');
  assert.match(sat, /p = V {2}\(C3\), q = V {2}\(C1\), r = V {2}\(C2\), ✓ modelo\nsatisfatível$/);
  // o resultado do DPLL confere com sat em fórmulas variadas
  const it = new Interpreter();
  for (const f of ['p ∧ ¬p', '(p ∨ q) ∧ ¬p', '(p ↔ q) ∧ (q ↔ ¬p)', '(p ∨ q ∨ r) ∧ (¬p ∨ ¬q) ∧ (¬q ∨ ¬r) ∧ (¬p ∨ ¬r)']) {
    const d = it.run(P + `dpll(${f})`).outputs.at(-1).text;
    const s = it.run(P + `sat(${f})`).outputs.at(-1).text;
    assert.equal(d.endsWith('satisfatível') && !d.includes('insatisfatível'), s.startsWith('satisfatível'), f);
  }
});

test('fecho_passos e matriz', () => {
  const t = one('fecho_passos({(1, 2), (2, 3), (3, 4)})');
  assert.match(t, /3 │ \{\(1, 4\)\}/);
  assert.match(t, /fecho transitivo: R⁺ = \{\(1, 2\), \(1, 3\), \(1, 4\), \(2, 3\), \(2, 4\), \(3, 4\)\}$/);
  assert.equal(one('matriz({(1, 2), (2, 1)}, 1..2)'), '    1 2\n──┼────\n1 │ 0 1\n2 │ 1 0');
  assert.match(errorOf('S : 𝒫({1, 2} × {1, 2})\nfecho_passos(S)'), /ainda tem incógnitas/);
});

test('o exemplo passo a passo roda', () => {
  const t = texts(readFileSync(new URL('../exemplos/passos.tarski', import.meta.url), 'utf8'));
  assert.ok(t.length > 10);
});
