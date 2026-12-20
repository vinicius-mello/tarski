import { test } from 'node:test';
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { mkdtempSync, writeFileSync, readFileSync, rmSync, existsSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { inflateRawSync } from 'node:zlib';

const script = new URL('../bin/tarski-latex.js', import.meta.url).pathname;
const run = (dir, file, ...extra) => spawnSync('node', [script, file, '--url', 'https://ex.org/t/', ...extra], { cwd: dir, encoding: 'utf8' });

const decode = (url) => inflateRawSync(Buffer.from(url.split('?p=')[1].replace(/-/g, '+').replace(/\./g, '/'), 'base64')).toString('utf8');

test('gera uma caixa por bloco, seguindo \\input, com [continua] e links', () => {
  const dir = mkdtempSync(join(tmpdir(), 'tarski-tex-'));
  try {
    writeFileSync(join(dir, 'livro.tex'), [
      '\\begin{document}',
      '% \\begin{tarski} comentado não conta',
      '\\begin{tarski}',
      '  p, q : 𝔹',
      '  (p → q) ≡ (¬q → ¬p)',
      '\\end{tarski}',
      '\\input{cap2}',
      '\\end{document}',
    ].join('\n'));
    writeFileSync(join(dir, 'cap2.tex'), [
      '\\begin{tarski}[continua]',
      'tabela(p ∧ q)',
      '\\end{tarski}',
      '\\begin{tarski}[sem link]',
      'mdc(12, 18) # 50% de chance & {chaves} _ ^ ~',
      '\\end{tarski}',
    ].join('\n'));
    const r = run(dir, 'livro.tex');
    assert.equal(r.status, 0, r.stderr);
    assert.match(r.stdout, /^3 blocos, 3 consultas/);
    const b1 = readFileSync(join(dir, 'tarski-gerado/livro-1.tex'), 'utf8');
    assert.match(b1, /\\begin\{TarskiCodigo\}\np, q : 𝔹\n\(p → q\) ≡ \(¬q → ¬p\)\n\\end\{TarskiCodigo\}/);
    assert.match(b1, /\\tarskisim\{equivalentes\}/);
    const b2 = readFileSync(join(dir, 'tarski-gerado/livro-2.tex'), 'utf8');
    assert.match(b2, /\\begin\{tabular\}\{cc\|c\}/);
    // o link do bloco [continua] traz também o código do bloco anterior
    const url = /\\tarskiqr(?:\[[^\]]*\])?\{([^}]*)\}/.exec(b2)[1];
    assert.ok(url.startsWith('https://ex.org/t/?p='));
    assert.ok(!/[#_%]/.test(url));
    assert.equal(decode(url), 'p, q : 𝔹\n(p → q) ≡ (¬q → ¬p)\n\ntabela(p ∧ q)');
    const b3 = readFileSync(join(dir, 'tarski-gerado/livro-3.tex'), 'utf8');
    assert.doesNotMatch(b3, /tarskiqr/);
    assert.match(b3, /\\begin\{tarskibox\}\{\}/);
    assert.match(b3, /\\tarskiconsulta\{mdc\(12, 18\)\}/);
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});

test('um exemplo com erro interrompe com arquivo e linha', () => {
  const dir = mkdtempSync(join(tmpdir(), 'tarski-tex-'));
  try {
    writeFileSync(join(dir, 'a.tex'), 'texto\n\\begin{tarski}\nx ≔ 1\ny ≔ x + z\n\\end{tarski}\n');
    const r = run(dir, 'a.tex');
    assert.equal(r.status, 1);
    assert.match(r.stderr, /a\.tex:4: nome desconhecido «z»/);
    assert.ok(!existsSync(join(dir, 'tarski-gerado/a-1.tex')));
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});
