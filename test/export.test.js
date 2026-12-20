import { test } from 'node:test';
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { mkdtempSync, writeFileSync, rmSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { Interpreter } from '../src/index.js';

const exp = (decl, phi, fn) => {
  const r = new Interpreter().run(`${decl}\n${fn}(${phi})`);
  assert.equal(r.error, null);
  return r.outputs.at(-1).value.text;
};

test('SMT-LIB2 em alto nível', () => {
  const t = exp('x, y : -50..50', '252·x + 198·y = 18', 'smtlib');
  assert.match(t, /\(declare-const x Int\)/);
  assert.match(t, /\(assert \(and \(<= \(- 50\) x\) \(<= x 50\)\)\)/);
  assert.match(t, /\(assert \(= \(\+ \(\* 252 x\) \(\* 198 y\)\) 18\)\)/);
  assert.match(t, /\(check-sat\)\n\(get-model\)$/);
  const c = exp('n : 0..104', 'n ≡ 2 (mod 3)', 'smtlib');
  assert.match(c, /\(= \(mod \(- n 2\) 3\) 0\)/);
  const s = exp('S : 𝒫(1..3)', '|S| = 2', 'smtlib');
  assert.match(s, /\(declare-const S_1 Bool\)/);
  assert.match(s, /\(= \(\+ \(ite S_1 1 0\) \(ite S_2 1 0\) \(ite S_3 1 0\)\) 2\)/);
  const f = exp('f : 1..3 → 1..3', 'f(1) = f(2)', 'smtlib');
  assert.match(f, /\(declare-fun f \(Int\) Int\)/);
  assert.match(f, /\(= \(f 1\) \(f 2\)\)/);
});

test('z3py', () => {
  const t = exp('x, y : -50..50', '252·x + 198·y = 18', 'z3py');
  assert.match(t, /^from z3 import \*$/m);
  assert.match(t, /^x = Int\('x'\)$/m);
  assert.match(t, /^s\.add\(252 \* x \+ 198 \* y == 18\)$/m);
  const b = exp('p, q : 𝔹', '(p → q) ∧ ¬q', 'z3py');
  assert.match(b, /^s\.add\(And\(Implies\(p, q\), Not\(q\)\)\)$/m);
});

const hasZ3 = spawnSync('z3', ['-version']).status === 0;
const hasPyZ3 = spawnSync('python3', ['-c', 'import z3']).status === 0;

test('o z3 concorda com o Tarski', { skip: !(hasZ3 && hasPyZ3) && 'z3 não instalado' }, () => {
  const cases = [
    ['p, q, r : 𝔹', '(p → q) ∧ (q → r) ∧ p ∧ ¬r'],
    ['x, y : -50..50', '252·x + 198·y = 18'],
    ['x, y : -50..50', '6·x + 9·y = 7'],
    ['n : 0..104', 'n ≡ 2 (mod 3) ∧ n ≡ 3 (mod 5) ∧ n ≡ 2 (mod 7)'],
    ['a, b : -30..30', 'b ≠ 0 ∧ ¬(a = b · (a div b) + a mod b)'],
    ['R : 𝒫((1..3) × (1..3))', 'ordem(R, 1..3) ∧ ¬ordem_total(R, 1..3) ∧ |R| = 5'],
    ['f : 1..3 → 1..2', 'injetora(f)'],
    ['M : mundos(3, 3)', 'M ⊨ ∀x ∃y (x ≠ y ∧ MesmaLinha(x, y)) ∧ ∃x Tri(x)'],
    ['d : 1..3 → 0..9', 'Σ {d(i) | i ∈ 1..3} = 20 ∧ d(1) > d(2) ∧ d(2) > d(3)'],
  ];
  const dir = mkdtempSync(join(tmpdir(), 'tarski-'));
  try {
    for (const [decl, phi] of cases) {
      const r = new Interpreter().run(`${decl}\nsat(${phi})\nsmtlib(${phi})\nz3py(${phi})`);
      const [v, smt, py] = r.outputs.map((o) => o.value);
      const expect = v.ok ? 'sat' : 'unsat';
      writeFileSync(join(dir, 'a.smt2'), smt.text);
      writeFileSync(join(dir, 'a.py'), py.text);
      const a = spawnSync('z3', [join(dir, 'a.smt2')], { timeout: 30000 }).stdout.toString().split('\n')[0];
      const b = spawnSync('python3', ['-I', join(dir, 'a.py')], { timeout: 30000 }).stdout.toString().split('\n')[0];
      assert.equal(a, expect, `SMT-LIB2: ${phi}`);
      assert.equal(b, expect, `z3py: ${phi}`);
    }
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});
