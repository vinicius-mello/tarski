import { test } from 'node:test';
import assert from 'node:assert/strict';
import { checkProof } from '../src/runtime/proof.js';
import { Interpreter } from '../src/index.js';

const ok = (src) => {
  const p = checkProof(src);
  assert.ok(p.ok, `deveria ser aceita:\n${p.text}`);
  return p;
};
const bad = (src, re) => {
  const p = checkProof(src);
  assert.ok(!p.ok, `deveria ser recusada:\n${p.text}`);
  if (re) assert.match(p.text, re);
  return p;
};

const CORRECT = {
  'silogismo hipotético': `
    p → q        premissa
    q → r        premissa
    | p          hip
    | q          →E 1, 3
    | r          →E 2, 4
    p → r        →I 3–5`,
  'silogismo disjuntivo (∨E, ¬E, ⊥E, reit)': `
    1. p ∨ q     premissa
    2. ¬p        premissa
    3. | p       hip
    4. | ⊥       ¬E 2, 3
    5. | q       ⊥E 4
    6. | q       hip
    7. | q       reit 6
    8. q         ∨E 1, 3-5, 6-7`,
  'De Morgan (RAA, ∨I, ∧I)': `
    ¬(p ∧ q)          premissa
    | ¬(¬p ∨ ¬q)      hip
    | | ¬p            hip
    | | ¬p ∨ ¬q       ∨I 3
    | | ⊥             ¬E 2, 4
    | p               RAA 3–5
    | | ¬q            hip
    | | ¬p ∨ ¬q       ∨I 7
    | | ⊥             ¬E 2, 8
    | q               RAA 7–9
    | p ∧ q           ∧I 6, 10
    | ⊥               ¬E 1, 11
    ¬p ∨ ¬q           RAA 2–12`,
  'contrapositiva (¬I, MT)': `
    p → q        premissa
    | ¬q         hip
    | ¬p         MT 1, 2
    ¬q → ¬p      →I 2–3`,
  'bicondicional (↔I, ↔E, ∧E)': `
    p ∧ q        premissa
    | p          hip
    | q          ∧E 1
    | q          hip
    | p          ∧E 1
    p ↔ q        ↔I 2–3, 4–5
    p            ∧E 1
    q            ↔E 6, 7`,
  'dupla negação e terceiro excluído': `
    ¬¬p          premissa
    p            ¬¬E 1
    q ∨ ¬q       TND`,
  'ASCII nas regras': `
    p -> q       premissa
    p            premissa
    q            ->E 1, 2
    q ∧ p        &I 3, 2`,
};

for (const [name, src] of Object.entries(CORRECT)) {
  test(`aceita: ${name}`, () => {
    const p = ok(src);
    // correção: o sequente provado vale semanticamente
    const seq = p.summary.replace('prova correta: ', '');
    const [prem, concl] = seq.split('⊢').map((s) => s.trim());
    const letters = [...new Set((src.match(/\b[pqr]\b/g) ?? []))].join(', ');
    const r = new Interpreter().run(`${letters} : 𝔹\n{${prem}} ⊨ ${concl}`);
    assert.ok(!r.error, r.error?.message);
    assert.equal(r.outputs[0].text, 'é consequência lógica', seq);
  });
}

test('quantificadores: ∀E, ∃I, ∃E, ∀I', () => {
  ok(`∀x (P(x) → Q(x))   premissa
      ∃x P(x)            premissa
      | [a] P(a)         hip
      | P(a) → Q(a)      ∀E 1
      | Q(a)             →E 3, 4
      | ∃x Q(x)          ∃I 5
      ∃x Q(x)            ∃E 2, 3–6`);
  ok(`∀x (P(x) ∧ Q(x))   premissa
      | [a]
      | P(a) ∧ Q(a)      ∀E 1
      | P(a)             ∧E 3
      ∀x P(x)            ∀I 2–4`);
  ok(`∃y ∀x R(x, y)       premissa
      | [b] ∀x R(x, b)   hip
      | | [a]
      | | R(a, b)        ∀E 2
      | | ∃y R(a, y)     ∃I 4
      | ∀x ∃y R(x, y)    ∀I 3–5
      ∀x ∃y R(x, y)      ∃E 1, 2–6`);
});

test('quantificadores: constante nova e captura', () => {
  bad(`P(a)              premissa
       | [a]
       | P(a)            reit 1
       ∀x P(x)           ∀I 2–3`, /a constante a já aparece antes/);
  bad(`∃x P(x)           premissa
       | [a] P(a)        hip
       | ∃x P(x)         ∃I 2
       | P(a)            reit 2
       P(a)              ∃E 1, 2–4`, /a constante a não pode aparecer na conclusão/);
  bad(`∀x ∃y R(x, y)     premissa
       ∃y R(y, y)        ∀E 1`, /não é uma instância/);
  bad(`∀x P(x)           premissa
       Q(a)              ∀E 1`, /não é uma instância/);
});

test('igualdade', () => {
  ok(`a = b         premissa
      P(a)          premissa
      P(b)          =E 1, 2
      b = b         =I`);
  ok(`a = b         premissa
      R(a, a)       premissa
      R(a, b)       =E 1, 2`);
  bad(`a = b        premissa
       P(c)         premissa
       P(b)         =E 1, 2`, /=E troca/);
});

test('erros de estrutura e de citação', () => {
  bad(`p → q   premissa
       | p     hip
       | q     →E 1, 2
       q       reit 3`, /subprova já fechada/);
  bad(`p → q   premissa
       q       premissa
       p       →E 1, 2`, /q não é o antecedente de p → q/);
  bad(`p       premissa
       q       hip`, /hipótese fora de subprova/);
  bad(`p       premissa
       p ∨ q   ∨I 1
       r       premissa`, /as premissas vêm antes/);
  bad(`p       premissa
       | p     hip`, /termina dentro de uma subprova/);
  bad(`1. p    premissa
       3. p    reit 1`, /deveria ter o número 2/);
  bad(`p       premissa
       q`, /falta a justificativa/);
  bad(`p → q   premissa
       | p     hip
       | q     →E 1, 2
       p → q   →I 2–2`, /não é uma subprova/);
  bad(`p ∨ q   premissa
       | p     hip
       | p ∨ q reit 1
       p ∨ q   ∨E 1, 2–3`, /∨E cita a disjunção e uma subprova para cada termo/);
});

test('taut: consequência tautológica conferida pelo SAT', () => {
  ok(`¬(p ∧ q)  premissa
      p         premissa
      ¬q        taut 1, 2`);
  ok(`∀x P(x) → ∃x Q(x)   premissa
      ¬∃x Q(x)            premissa
      ¬∀x P(x)            taut 1, 2`);
  bad(`¬(p ∧ q)  premissa
       p ∨ q     taut 1`, /não é consequência tautológica das linhas citadas: com p = F, q = F/);
});

test('prova(…) na linguagem', () => {
  const r = new Interpreter().run('prova("\n  p   premissa\n  p ∨ q   ∨I 1\n")');
  assert.ok(!r.error, r.error?.message);
  assert.match(r.outputs[0].text, /✓ prova correta: p ⊢ p ∨ q/);
});
