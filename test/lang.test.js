import { test } from 'node:test';
import assert from 'node:assert/strict';
import { texts, errorOf } from './helpers.js';

const one = (src) => { const t = texts(src); return t[t.length - 1]; };

test('aritmética, intervalos e conjuntos', () => {
  assert.equal(one('2 + 3 · 4'), '14');
  assert.equal(one('2^10'), '1024');
  assert.equal(one('7 mod 3'), '1');
  assert.equal(one('-7 mod 3'), '2');
  assert.equal(one('-7 div 2'), '−4');
  assert.equal(one('1..5'), '{1, 2, 3, 4, 5}');
  assert.equal(one('0..<3'), '{0, 1, 2}');
  assert.equal(one('{3, 1, 2, 1}'), '{1, 2, 3}');
  assert.equal(one('{1, 2} ∪ {2, 3}'), '{1, 2, 3}');
  assert.equal(one('{1, 2} ∩ {2, 3}'), '{2}');
  assert.equal(one('{1, 2} ∖ {2, 3}'), '{1}');
  assert.equal(one('{1, 2} △ {2, 3}'), '{1, 3}');
  assert.equal(one('{1} ∖ {1}'), '∅');
  assert.equal(one('{1, 2} × {3}'), '{(1, 3), (2, 3)}');
  assert.equal(one('|𝒫({1, 2, 3})|'), '8');
  assert.equal(one('𝒫({1, 2})'), '{∅, {1}, {2}, {1, 2}}');
  assert.equal(one('{1} ⊆ {1, 2}'), 'V');
  assert.equal(one('{1, 2} ⊂ {1, 2}'), 'F');
  assert.equal(one('3 ∣ 12'), 'V');
});

test('compreensões e especificação', () => {
  assert.equal(one('{x² | x ∈ 1..5}'), '{1, 4, 9, 16, 25}');
  assert.equal(one('{x ∈ 1..10 | x mod 3 = 0}'), '{3, 6, 9}');
  assert.equal(one('{(a, b) | a, b ∈ 1..3, a < b}'), '{(1, 2), (1, 3), (2, 3)}');
  assert.equal(one('{a + b | (a, b) ∈ {(1, 2), (3, 4)}}'), '{3, 7}');
  assert.equal(one('A ≔ {1, 2}\n{x | x ∈ 1..4, x ∈ A}'), '{1, 2}');
  assert.equal(one('Σ{1 | i ∈ 1..4}'), '4');
  assert.equal(one('Σ{i | i ∈ 1..100}'), '5050');
  assert.equal(one('∏{i | i ∈ 1..5}'), '120');
});

test('quantificadores sobre conjuntos finitos', () => {
  assert.match(one('∀ x ∈ 1..10 : x < 11'), /^verdadeira/);
  assert.match(one('∃ x ∈ 1..10 : x² = 49'), /^verdadeira/);
  assert.match(one('∀ x, y ∈ 1..3 : x + y ≤ 6'), /^verdadeira/);
  assert.match(one('∀ x ∈ 1..3, y ∈ {x} : x = y'), /^verdadeira/);
  assert.match(one('∃ n ∈ 0..50 : ¬(∀ d ∈ 2..<(n² + n + 41) : ¬(d ∣ n² + n + 41))'), /^verdadeira/);
  // sentença quantificada: testemunha de ∃, contraexemplo de ∀
  assert.equal(one('∃ x ∈ 1..10 : x² = 49'), 'verdadeira — testemunha: x = 7');
  assert.equal(one('∀ n ∈ 1..20 : n = 2 ∨ n mod 2 = 1'), 'falsa — contraexemplo: n = 4');
  assert.equal(one('universo ≔ 1..5\n∀x ∃y y > x'), 'falsa — contraexemplo: x = 5');
  assert.equal(one('universo ≔ 1..5\n∀x ∀y : x + y ≤ 9'), 'falsa — contraexemplo: x = 5, y = 5');
});

test('funções definidas pelo usuário e recursão', () => {
  assert.equal(one('f(n) ≔ n · 2\nf(21)'), '42');
  assert.equal(one('fat(n) ≔ ∏{i | i ∈ 1..n}\nfat(6)'), '720');
  assert.equal(one('primo(n) ≔ n ≥ 2 ∧ ∀ d ∈ 2..<n : ¬(d ∣ n)\n{n ∈ 1..30 | primo(n)}'),
    '{2, 3, 5, 7, 11, 13, 17, 19, 23, 29}');
});

test('quebras de linha continuam expressões incompletas', () => {
  assert.deepEqual(texts('x ≔ 1 +\n  2\nx\n(x\n + 1)'), ['3', '4']);
  assert.deepEqual(texts('p : 𝔹\nválida(p\n  ∨ ¬p)'), ['válida']);
});

test('grafias ASCII e \\latex', () => {
  assert.equal(one('p, q : Bool\n(p -> q) <=> (not p or q)'), 'equivalentes');
  assert.equal(one('p, q : \\B\n\\neg (p \\land q) \\equiv \\neg p \\lor \\neg q'), 'equivalentes');
  assert.equal(one('p : Bool\n{p} |= p or p'), 'é consequência lógica');
});

test('mensagens de erro', () => {
  assert.match(errorOf('x + 1'), /nome desconhecido «x»/);
  assert.match(errorOf('1 +'), /esperava uma expressão/);
  assert.match(errorOf('1 < 2 < 3'), /não pode ser encadeado/);
  assert.match(errorOf('p : 𝔹\n[x | x ∈ 1..3, p]'.replace('[', 'Σ{').replace(']', '}') + ' + {1}'), /esperava um número/);
  assert.match(errorOf('f(x) ≔ x\nf(1, 2)'), /espera 1 argumento/);
  assert.match(errorOf('p : 𝔹\np + {1}'), /esperava um número/);
  assert.match(errorOf('x : ∅'), /vazio/);
});

test('complemento e união/interseção de uma família', () => {
  assert.equal(one('U ≔ 1..8\nC ≔ {1, 3, 4, 7}\nCᶜ'), '{2, 5, 6, 8}');
  assert.equal(one('D ≔ {{1, 2, 5}, {2, 3, 5}, {2, 4, 5, 6}}\n⋃ D'), '{1, 2, 3, 4, 5, 6}');
  assert.equal(one('D ≔ {{1, 2, 5}, {2, 3, 5}, {2, 4, 5, 6}}\n⋂ D'), '{2, 5}');
  assert.equal(one('⋃ 𝒫({1, 2}) = {1, 2}'), 'V');
  assert.equal(one('U ≔ 1..4\nX, Y : 𝒫(U)\nválida((X ∩ Y)ᶜ = Xᶜ ∪ Yᶜ)'), 'válida');
  assert.match(errorOf('A ≔ {1}\nAᶜ'), /complemento em relação ao universo/);
});

test('compreensão sem conjunto de origem (Russell)', () => {
  assert.match(errorOf('{x | x ∉ x}'), /precisa dizer de onde vêm os elementos/);
  assert.equal(one('A ≔ 𝒫({1, 2})\nR ≔ {x ∈ A | x ∉ x}\nR ∉ A'), 'V');
});

test('𝒫 aninhado e ⋃ de uma família literal', () => {
  assert.equal(one('𝒫(𝒫(∅))'), '{∅, {∅}}');
  assert.equal(one('|𝒫(𝒫(𝒫(∅)))|'), '4');
  assert.equal(one('⋂ {{1, 2}, {2, 3}, {2, 4}}'), '{2}');
  assert.equal(one('⋃{{k, 2·k} | k ∈ 1..3}'), '{1, 2, 3, 4, 6}');
});

test('funções definidas por casos (recursão)', () => {
  const fib = 'fib(0) ≔ 0\nfib(1) ≔ 1\nfib(n) ≔ fib(n - 1) + fib(n - 2)\n';
  assert.equal(one(fib + 'fib(10)'), '55');
  assert.equal(one(fib + 'fib(70)'), '190392490709135'); // memoizada
  assert.equal(one('vn(0) ≔ ∅\nvn(n) ≔ vn(n - 1) ∪ {vn(n - 1)}\nvn(2)'), '{∅, {∅}}');
  assert.equal(one('s(n, 0) ≔ n\ns(n, m) ≔ s(n, m - 1) + 1\ns(3, 4)'), '7');
  assert.match(errorOf('g(0) ≔ 1\ng(5)'), /nenhum dos casos se aplica \(falta o caso geral/);
  assert.match(errorOf('h(n) ≔ h(n - 1)\nh(3)'), /recursão profunda demais/);
  // redefinir uma função completa recomeça a definição
  assert.equal(one('f(0) ≔ 1\nf(n) ≔ 2\nf(n) ≔ 3\nf(0)'), '3');
});

test('inteiros além de 2⁵³: erro em vez de resultado errado', () => {
  assert.match(errorOf('2^60'), /passa de 2⁵³ − 1/);
  assert.equal(one('2^52 - 1 + 2^52'), '9007199254740991');
});

test('funções como conjuntos de pares; imagem e pré-imagem', () => {
  assert.equal(one('f ≔ {(1, "a"), (2, "a"), (3, "b")}\nf(3)'), '"b"');
  assert.equal(one('R ≔ {(1, 2)}\nR(1, 2)'), 'V');
  assert.throws(() => one('f ≔ {(1, 2), (1, 3)}\nf(1)'), /2 imagens/);
  assert.equal(one('h ≔ {(x, x mod 3) | x ∈ 1..6}\npreimagem(h, {0})'), '{3, 6}');
  assert.equal(one('h ≔ {(x, x mod 3) | x ∈ 1..6}\nimg(h, {1, 2, 3})'), '{0, 1, 2}');
  // função desconhecida comparada a conjunto, composta com relação, inversa relacional
  assert.equal(one('D ≔ 1..3\nu, v : D → D\n|modelos(v ∘ u = identidade(D))|'), '6');
  assert.equal(one('D ≔ 1..3\nu : D → D\nválida(bijetora(u, D) ↔ função(u⁻¹, D, D))'), 'válida');
  assert.match(one('D ≔ 1..3\nX, Y : 𝒫(D)\nw : D → 1..2\nválida(img(w, X ∩ Y) = img(w, X) ∩ img(w, Y))'), /não é válida/);
  assert.equal(one('D ≔ 1..3\nX : 𝒫(D)\nw : D → 1..2\nválida({w(x) | x ∈ X} = img(w, X))'), 'válida');
});

test('esforço do resolvedor', () => {
  const out = one('f : 1..4 → 1..3\nesforço(injetora(f))');
  assert.match(out, /injetora\(f\) │ insatisfatível/);
  assert.match(out, /conflitos/);
});

test('funções com valores em 𝒫(A): pertinência e Cantor', () => {
  assert.equal(one('A ≔ 1..3\nf : A → 𝒫(A)\nsat(sobrejetora(f, 𝒫(A)))'), 'insatisfatível');
  assert.equal(one('A ≔ 1..3\nf : A → 𝒫(A)\nválida(∀ a ∈ A : f(a) ≠ {x ∈ A | x ∉ f(x)})'), 'válida');
  assert.match(one('A ≔ 1..2\nf : A → 𝒫(A)\nmodelo(1 ∈ f(2) ∧ f(1) = ∅)'), /f = \{1 ↦ ∅, 2 ↦ \{1/);
});
