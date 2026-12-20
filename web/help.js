// Referência rápida exibida no diálogo de ajuda.
import { SYMBOLS, EXTRA_PALETTE } from '../src/lang/symbols.js';

const esc = (s) => s.replace(/[&<>]/g, (c) => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;' })[c]);
const code = (s) => `<code>${esc(s)}</code>`;
const table = (head, rows) => `<table><thead><tr>${head.map((h) => `<th>${h}</th>`).join('')}</tr></thead>
  <tbody>${rows.map((r) => `<tr>${r.map((c) => `<td>${c}</td>`).join('')}</tr>`).join('')}</tbody></table>`;

export function helpHTML() {
  const symbols = [...SYMBOLS, ...EXTRA_PALETTE].filter((s) => s.group);
  const symRows = symbols.map((s) => [
    `<span class="help-sym">${s.sym}</span>`,
    esc(s.name),
    (s.latex ?? []).map((n) => code('\\' + n)).join(' ') + ' ' + (s.ascii ?? []).map(code).join(' '),
  ]);
  return `
  <h2>Tarski — referência rápida</h2>
  <p>Toda incógnita varia num conjunto finito; o sistema reduz as perguntas a satisfatibilidade
  e responde com modelos ou contraexemplos. Cada linha que não é declaração nem definição é uma
  <em>consulta</em>, e seu resultado aparece no painel ao lado (clique nele para ir à linha).</p>

  <h3>Declarações e definições</h3>
  ${table(['Forma', 'Significado'], [
    [code('p, q, r : 𝔹'), 'incógnitas lógicas'],
    [code('x : 0..9'), 'incógnita num conjunto finito'],
    [code('f : A → B'), 'função desconhecida'],
    [code('S : 𝒫(U)') + ', ' + code('R : 𝒫(A × A)'), 'conjunto e relação desconhecidos'],
    [code('n ≔ 10') + ', ' + code('f(x, y) ≔ x + y'), 'definições'],
    [code('# comentário'), 'até o fim da linha'],
  ])}

  <h3>Consultas</h3>
  ${table(['Consulta', 'Resposta'], [
    [code('sat(φ)'), 'satisfatível? com um modelo'],
    [code('válida(φ)'), 'tautologia? senão, um contraexemplo'],
    [code('φ ≡ ψ'), 'equivalência lógica, com contraexemplo'],
    [code('{φ, ψ} ⊨ χ'), 'consequência lógica, com contraexemplo'],
    [code('modelos(φ)') + ', ' + code('|modelos(φ)|'), 'todos os modelos e sua contagem'],
    [code('m ≔ modelo(φ)') + ', ' + code('m[expr]'), 'um modelo e o valor de uma expressão nele'],
    [code('tabela(φ, ψ, …)'), 'tabela-verdade com as subfórmulas'],
    [code('fnd(φ)') + ', ' + code('fnc(φ)'), 'formas normais disjuntiva e conjuntiva'],
    [code('grade("…")') + ', ' + code('matriz(f, R, C)'), 'ler e exibir grades'],
  ])}
  <p>Os comandos também aceitam nomes em inglês: ${['valid', 'models', 'model', 'table', 'dnf', 'cnf', 'entails'].map(code).join(', ')}.</p>

  <h3>Funções e recursão</h3>
  <p>${code('f(x) ≔ x² + 1')} define uma função. Uma definição recursiva se escreve por casos, como na
  matemática; vale o primeiro caso que se aplica, e os resultados são memorizados:</p>
  <pre class="code">fib(0) ≔ 0
fib(1) ≔ 1
fib(n) ≔ fib(n − 1) + fib(n − 2)</pre>
  <p>Os inteiros são exatos até 2⁵³ − 1; além disso, o Tarski avisa em vez de arredondar.</p>

  <h3>Expressões</h3>
  ${table(['Forma', 'Significado'], [
    [code('∀ x ∈ A : φ') + ', ' + code('∃ (a, b) ∈ R : φ'), 'quantificadores sobre conjuntos finitos'],
    [code('{1, 2}') + ', ' + code('1..9') + ', ' + code('0..<8'), 'conjuntos e intervalos'],
    [code('{x² | x ∈ A, x > 1}') + ', ' + code('{x ∈ A | φ}'), 'compreensão e especificação'],
    [code('⋀{φ | i ∈ A}') + ', ' + code('Σ{…}') + ', ' + code('⋃{…}'), 'operações sobre famílias'],
    [code('|A|') + ', ' + code('𝒫(A)') + ', ' + code('A × B'), 'cardinalidade, partes, produto'],
    [code('Aᶜ') + ', ' + code('⋃ D') + ', ' + code('⋂ D'), 'complemento em relação a ' + code('U') + ' (ou ' + code('universo') + '); união e interseção de uma família'],
    [code('R⁻¹') + ', ' + code('S ∘ R') + ', ' + code('R^n') + ', ' + code('R⁺') + ', ' + code('R(a, b)'), 'relações (em S ∘ R, primeiro R)'],
    [code('g ∘ f') + ', ' + code('f⁻¹') + ', ' + code('dom(f)') + ', ' + code('img(f)'), 'funções finitas (uma função é também o conjunto dos seus pares)'],
    [code('img(f, X)') + ', ' + code('preimagem(f, Y)'), 'imagem de X e pré-imagem de Y por f'],
    [code('f ≔ {(1, "a"), (2, "b")}') + ', ' + code('f(1)'), 'um conjunto de pares usado como função'],
    [code('a div b') + ', ' + code('a mod b') + ', ' + code('a ∣ b'), 'divisão inteira, resto, divide'],
  ])}

  <h3>Lógica de primeira ordem e Mundo de Tarski</h3>
  ${table(['Forma', 'Significado'], [
    [code('W ≔ mundo("a: quadrado azul (1, 5)\nb: …")'), 'um mundo 5 × 5 (ou ' + code('mundo(4, "…")') + ')'],
    [code('W ⊨ ∀x (Quad(x) → Azul(x))'), 'verdadeira ou falsa em W, com testemunha ou contraexemplo'],
    [code('M : mundos(4, 3)'), 'mundo desconhecido 4 × 4 com objetos a, b, c'],
    [code('sat(M ⊨ {φ, ψ})'), 'constrói um mundo onde as sentenças valem'],
    [code('válida(M ⊨ φ)'), 'φ vale em todos os mundos desse tamanho?'],
    [code('∀x φ') + ', ' + code('∀x, y : φ'), 'sem domínio: percorre o universo (os objetos do mundo, ou ' + code('universo ≔ …') + ')'],
    [code('universo ≔ 1..5') + ', ' + code('∀x ∃y (y > x)'), 'numa estrutura conhecida, a sentença sai com testemunha (∃) ou contraexemplo (∀)'],
    [code('P : 𝒫(universo)') + ', ' + code('s : universo'), 'predicado e constante desconhecidos: ' + code('⊨') + ', ' + code('≡') + ', ' + code('válida') + ' percorrem todas as interpretações'],
  ])}
  <p>Em ${code('∀x φ')} o quantificador alcança só a fórmula logo à frente; para um alcance maior use
  parênteses, ${code('∀x (φ ∧ ψ)')}, ou dois-pontos, ${code('∀x : φ ∧ ψ')}.</p>
  <p>Predicados: ${['Quad', 'Tri', 'Circ', 'Azul', 'Cinza', 'Rosa', 'AcimaDe', 'AbaixoDe', 'EsquerdaDe', 'DireitaDe',
    'MesmaLinha', 'MesmaColuna', 'MesmaForma', 'MesmaCor', 'Adjacente', 'Entre(x, y, z)'].map(code).join(', ')}
  (também em inglês: Square, Triangle, LeftOf, …). ${code('Entre(x, y, z)')}: y está entre x e z.</p>

  <h3>Provas (dedução natural)</h3>
  <p>${code('prova("…")')} confere uma prova no estilo de Fitch, linha a linha. Cada linha tem barras
  ${code('|')} (uma por subprova), a fórmula e a justificativa; a numeração é automática.</p>
  <pre class="code">prova("
  p → q     premissa
  | p       hip
  | q       →E 1, 2
  p → q     →I 2–3
")</pre>
  ${table(['Regra', 'Cita', 'Uso'], [
    ['premissa, hip', '—', 'premissas (no nível de fora) e hipóteses (abrem subprova)'],
    ['∧I, ∧E, ∨I', 'linhas', 'conjunção e disjunção'],
    ['∨E', 'm, i–j, k–l', 'por casos: a disjunção e uma subprova para cada termo'],
    ['→I, →E', 'i–j; m, n', 'condicional (subprova da hipótese à conclusão; modus ponens)'],
    ['↔I, ↔E', 'i–j, k–l; m, n', 'bicondicional'],
    ['¬I, ¬E, ⊥E, ¬¬E, RAA', 'i–j; m, n; m; m; i–j', 'negação, contradição (⊥), explosão, redução ao absurdo'],
    ['∀E, ∃I', 'm', 'instanciar / generalizar existencialmente'],
    ['∀I', 'i–j', 'subprova que começa com ' + code('| [a]') + ' (constante nova)'],
    ['∃E', 'm, i–j', 'subprova que começa com ' + code('| [a] φ(a)  hip')],
    ['=I, =E', '—; m, n', 'igualdade (reflexividade e substituição)'],
    ['reit, TND, MT', 'm; —; m, n', 'reiteração, terceiro excluído, modus tollens'],
    ['taut', 'linhas', 'qualquer consequência tautológica das linhas citadas (conferida pelo SAT)'],
  ])}
  <h3>Diagramas</h3>
  ${table(['Forma', 'Desenha'], [
    [code('venn(A ∖ (B ∪ C))'), 'a região da expressão, sombreada (até 3 conjuntos; U ou universo é o universo)'],
    [code('venn(A, B, C, U)'), 'cada elemento na sua região'],
    [code('hasse(R)') + ', ' + code('hasse(R, A)'), 'diagrama de Hasse de uma ordem parcial'],
    [code('grafo(R)'), 'o grafo dirigido da relação'],
    [code('setas(f)') + ', ' + code('setas(f, A, B)') + ', ' + code('setas(R, A, B)'), 'diagrama de setas de uma função ou relação'],
  ])}
  <h3>Passo a passo</h3>
  ${table(['Forma', 'Mostra'], [
    [code('fnc_passos(φ)') + ', ' + code('fnd_passos(φ)'), 'a transformação em FNC/FND, lei a lei'],
    [code('dpll(φ)'), 'a árvore do DPLL: propagação unitária, decisões, conflitos'],
    [code('esforço(φ, ψ, …)'), 'tamanho da FNC e trabalho do resolvedor SAT (decisões, conflitos) para cada fórmula'],
    [code('fecho_passos(R)'), 'R, R², R³, … até o fecho transitivo estabilizar'],
    [code('matriz(R, A)') + ', ' + code('matriz(R, A, B)'), 'a matriz 0/1 da relação'],
    [code('euclides(a, b)') + ', ' + code('euclides_estendido(a, b)'), 'as tabelas do algoritmo de Euclides'],
  ])}
  <p>Com incógnitas, desenhe um modelo: ${code('m ≔ modelo(…)')} e depois ${code('hasse(m[R])')}.</p>

  <h3>Teoria dos números</h3>
  ${table(['Forma', 'Significado'], [
    [code('a div b') + ', ' + code('a mod b'), 'divisão euclidiana: a = b·(a div b) + a mod b, com 0 ≤ a mod b &lt; |b|'],
    [code('a ∣ b'), 'a divide b (digite \\mid ou use a paleta)'],
    [code('a ≡ b (mod n)'), 'congruência módulo n'],
    [code('x : -50..50'), 'intervalos com mais de 64 valores viram inteiros em binário, com + − · div mod'],
    [code('mdc') + ', ' + code('mmc') + ', ' + code('bézout(a, b)'), 'mdc, mmc e (d, x, y) com a·x + b·y = d'],
    [code('euclides(a, b)'), 'os passos (a, b, q, r) do algoritmo de Euclides'],
    [code('primo(n)') + ', ' + code('primos(n)') + ', ' + code('divisores(n)'), 'teste de primalidade, crivo até n, divisores'],
    [code('fatoração(n)') + ', ' + code('fatoração_texto(n)'), 'pares (p, e), ou o texto "2³ · 3² · 5"'],
    [code('φ(n)') + ', ' + code('potmod(a, e, n)') + ', ' + code('inverso(a, n)'), 'função de Euler, aᵉ mod n, inverso módulo n'],
    [code('ℤ(n)'), 'o conjunto {0, 1, …, n − 1}'],
  ])}

  <h3>Exportar para o z3</h3>
  ${table(['Forma', 'Gera'], [
    [code('smtlib(φ)'), 'um script SMT-LIB2: declarações, restrições dos domínios, (assert φ), (check-sat)'],
    [code('z3py(φ)'), 'o mesmo problema em Python com a biblioteca z3'],
  ])}
  <p>Inteiros e funções de inteiros viram Int e funções do z3; conjuntos, relações e mundos viram uma
  variável lógica por elemento. Para validade, exporte a negação (unsat = válida).</p>

  <h3>Prelúdio</h3>
  <p>Definidas na própria linguagem; valem para relações dadas e para incógnitas:
  ${['reflexiva(R, A)', 'irreflexiva(R, A)', 'simétrica(R)', 'antissimétrica(R)', 'assimétrica(R)',
    'transitiva(R)', 'equivalência(R, A)', 'ordem(R, A)', 'ordem_total(R, A)', 'ordem_estrita(R, A)',
    'identidade(A)', 'fecho_reflexivo(R, A)', 'fecho_simétrico(R)', 'fecho_transitivo(R)',
    'classe(a, R, A)', 'classes(R, A)', 'partição(P, A)', 'função(R, A, B)', 'injetora(f)',
    'sobrejetora(f, B)', 'bijetora(f, B)'].map(code).join(', ')}.</p>

  <h3>Símbolos</h3>
  <p>Digite ${code('\\nome')} (com completação) ou use a paleta. O editor troca ${code(':=')}, ${code('->')},
  ${code('<->')}, ${code('<=>')}, ${code('<=')}, ${code('>=')}, ${code('!=')} pelos símbolos ao digitar.</p>
  ${table(['', 'Nome', 'Como digitar'], symRows)}

  <h3>Atalhos</h3>
  ${table(['Tecla', 'Ação'], [
    ['<kbd>Ctrl+Enter</kbd>', 'avaliar'], ['<kbd>Ctrl+S</kbd>', 'salvar o programa'],
    ['<kbd>Ctrl+/</kbd>', 'comentar linhas'], ['<kbd>F1</kbd>', 'esta ajuda'],
  ])}`;
}
