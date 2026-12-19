import { test } from 'node:test';
import assert from 'node:assert/strict';
import { Solver } from '../src/logic/sat.js';

// gerador pseudoaleatório determinístico
function rng(seed) {
  let s = seed >>> 0;
  return () => { s = (s * 1664525 + 1013904223) >>> 0; return s / 2 ** 32; };
}

function bruteForce(n, clauses) {
  for (let m = 0; m < 1 << n; m++) {
    if (clauses.every((c) => c.some((l) => ((m >> (Math.abs(l) - 1)) & 1) === (l > 0 ? 1 : 0)))) return true;
  }
  return false;
}

test('CDCL concorda com força bruta em 3-SAT aleatório', () => {
  const r = rng(42);
  let sat = 0, unsat = 0;
  for (let t = 0; t < 400; t++) {
    const n = 3 + Math.floor(r() * 10);
    const m = Math.floor(n * (3 + r() * 3));
    const clauses = [];
    for (let i = 0; i < m; i++) {
      const c = [];
      for (let k = 0; k < 3; k++) c.push((1 + Math.floor(r() * n)) * (r() < 0.5 ? 1 : -1));
      clauses.push(c);
    }
    const s = new Solver();
    for (let i = 0; i < n; i++) s.newVar();
    for (const c of clauses) s.addClause(c);
    const got = s.solve();
    assert.equal(got, bruteForce(n, clauses), `instância ${t}`);
    if (got) {
      sat++;
      for (const c of clauses) assert.ok(c.some((l) => s.value(Math.abs(l)) === l > 0), 'modelo não satisfaz');
    } else unsat++;
  }
  assert.ok(sat > 50 && unsat > 50, `amostra desequilibrada: ${sat} sat, ${unsat} unsat`);
});

test('princípio das gavetas: 6 pombos em 5 casas é insatisfatível', () => {
  const p = 6, h = 5;
  const s = new Solver();
  const x = (i, j) => i * h + j + 1;
  for (let k = 0; k < p * h; k++) s.newVar();
  for (let i = 0; i < p; i++) s.addClause([...Array(h).keys()].map((j) => x(i, j)));
  for (let j = 0; j < h; j++)
    for (let a = 0; a < p; a++) for (let b = a + 1; b < p; b++) s.addClause([-x(a, j), -x(b, j)]);
  assert.equal(s.solve(), false);
});

test('enumeração com cláusulas de bloqueio', () => {
  const s = new Solver();
  const a = s.newVar(), b = s.newVar(), c = s.newVar();
  s.addClause([a, b, c]);
  let count = 0;
  while (s.solve()) {
    count++;
    s.addClause([a, b, c].map((v) => (s.value(v) ? -v : v)));
  }
  assert.equal(count, 7);
});
