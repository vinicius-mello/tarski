# Tarski

Sistema lógico autocontido para o livro *Matemática Discreta com o Tarski*.
JavaScript puro, sem dependências: um resolvedor SAT próprio (CDCL) e uma linguagem
com notação matemática em que **toda incógnita varia num conjunto finito**.

```
A, B, C, D, E, F, G, H : 𝔹
regras ≔ {¬H → E, D → F, D → C, D → A, G → ¬E, A → B, A → F, A → G}
sat(regras ∪ {¬G, C ∧ F})        # satisfatível: A = F, B = F, C = V, …
|modelos(regras ∪ {¬G, C ∧ F})|  # 6
```

## Uso

No navegador (editor com realce, paleta de símbolos, `\latex` com completação, resultados
ao lado de cada consulta, exemplos e links compartilháveis):

    npm run serve        # http://localhost:8000

A página usa módulos ES e um Web Worker, então precisa ser servida por HTTP (não abre
via `file://`). Não há etapa de build: a pasta pode ir como está para o GitHub Pages.

Na linha de comando:

    node bin/tarski.js exemplos/sudoku.tarski
    npm test

## A linguagem

| Forma | Significado |
|---|---|
| `p, q : 𝔹` | incógnitas lógicas |
| `x : 0..9` | incógnita num conjunto finito |
| `f : A → B` | função desconhecida |
| `S : 𝒫(U)`, `R : 𝒫(A × A)` | conjunto e relação desconhecidos |
| `x ≔ expr`, `f(x, y) ≔ expr` | definições |
| `¬ ∧ ∨ → ↔ ⊕` | conectivos |
| `∀ x ∈ A : φ`, `∃ (a, b) ∈ R : φ` | quantificadores (domínio finito) |
| `⋀{φ \| i ∈ A}`, `⋁{…}`, `Σ{…}`, `∏{…}` | operadores sobre famílias |
| `{1, 2}`, `1..9`, `0..<8`, `{x² \| x ∈ A, x > 1}`, `{x ∈ A \| φ}` | conjuntos |
| `∪ ∩ ∖ △ × ⊆ ⊂ ∈ ∉ 𝒫(A) \|A\|` | operações com conjuntos |
| `+ - · / div mod ^ ∣ = ≠ < ≤` | números (`a ∣ b`: a divide b) |
| `R⁻¹`, `S ∘ R`, `R^n`, `R⁺`, `R(a, b)` | relações (`S ∘ R`: primeiro R, depois S) |
| `g ∘ f`, `f⁻¹`, `f^n`, `dom(f)`, `img(f)` | funções finitas |
| `⋃{X \| X ∈ P}`, `⋂{…}` | união e interseção de famílias |
| `# …` | comentário |

Consultas (nomes em português e em inglês):

| Consulta | Resposta |
|---|---|
| `sat(φ)` | satisfatível? com um modelo |
| `válida(φ)` / `valid` | tautologia? senão, um contraexemplo |
| `φ ≡ ψ` | equivalência, com contraexemplo |
| `Γ ⊨ ψ` | consequência lógica, com contraexemplo |
| `modelo(φ)` / `model` | um modelo `m`; `m[expr]` avalia nele |
| `modelos(φ)` / `models`, `\|modelos(φ)\|` | todos os modelos e sua contagem |
| `tabela(φ, …)` / `table` | tabela-verdade com todas as subfórmulas |
| `fnd(φ)` / `dnf`, `fnc(φ)` / `cnf` | formas normais canônicas |
| `grade("…")`, `matriz(f, R, C)` | ler e exibir grades |

Prelúdio (`src/runtime/prelude.js`), escrito na própria linguagem e válido também para
incógnitas: `reflexiva`, `irreflexiva`, `simétrica`, `antissimétrica`, `assimétrica`,
`transitiva`, `equivalência`, `ordem`, `ordem_total`, `ordem_estrita`, `identidade`,
`fecho_reflexivo`, `fecho_simétrico`, `fecho_transitivo`, `classe`, `classes`, `partição`,
`função`, `injetora`, `sobrejetora`, `bijetora` — com grafias sem acento e em inglês.

Grafias alternativas: `:=`, `->`, `<->`, `<=>`, `|=`, `and`, `or`, `not`, `forall`, `in`,
`Bool` e nomes `\latex` (`\forall`, `\land`, `\equiv`, …).

## Estrutura

| Pasta | Conteúdo |
|---|---|
| `src/lang/` | lexer, parser (Pratt), símbolos, erros |
| `src/logic/` | fórmulas com compartilhamento, Tseitin, resolvedor CDCL |
| `src/runtime/` | valores, incógnitas e grounding, conjuntos e relações, consultas, avaliador, prelúdio |
| `web/` | interface: editor (adaptado do CSG), realce, worker, painel de resultados, ajuda |
| `web/fonts/` | JuliaMono (SIL OFL 1.1) recortada por `tools/fontes.sh` |
| `exemplos/` | cantores, lâmpadas, senha e sudoku (de `~/code/z3`), lógica proposicional, conjuntos, relações |

O plano do livro e do sistema está em `~/code/tarski/PLANO-LIVRO-SISTEMA.md`.

## Lógica de primeira ordem e Mundo de Tarski

```
W ≔ mundo("a: quadrado azul (1, 5); b: triângulo cinza (3, 4)")
W ⊨ ∀x (Quad(x) → Azul(x))          # verdadeira/falsa, com testemunha ou contraexemplo
M : mundos(4, 3)                    # mundo desconhecido 4 × 4 com objetos a, b, c
sat(M ⊨ ∃x Tri(x) ∧ ∀x (Tri(x) → ∃y AcimaDe(y, x)))
válida(M ⊨ ¬∀x Quad(x) ↔ ∃x ¬Quad(x))
```

Predicados: Quad, Tri, Circ, Azul, Cinza, Rosa, AcimaDe, AbaixoDe, EsquerdaDe, DireitaDe,
MesmaLinha, MesmaColuna, MesmaForma, MesmaCor, Adjacente, Entre (e os nomes em inglês).
Sem domínio explícito, `∀x φ` percorre os objetos do mundo ou o conjunto `universo`.

## Diagramas

```
venn(A ∖ (B ∪ C))        # região sombreada (até 3 conjuntos)
venn(A, B, C, U)         # elementos nas regiões
hasse({(a, b) ∈ (1..12) × (1..12) | a ∣ b})
grafo(R⁺)
setas(f, 1..6, 0..2)     # f(x) ≔ …, função finita ou relação
hasse(m[S], P)           # o modelo de uma incógnita
```
Na web os diagramas são desenhados em SVG; na linha de comando sai uma descrição em texto.

## Passo a passo

```
fnc_passos(¬(p → q) ∨ (p ↔ r))   # lei a lei, até a FNC (fnd_passos: FND)
dpll((p ∨ q) ∧ (¬p ∨ q) ∧ (p ∨ ¬q) ∧ (¬p ∨ ¬q))   # árvore: propagação, decisões, conflitos
fecho_passos(R)                  # R, R², … até o fecho transitivo estabilizar
matriz(R, A)                     # matriz 0/1
euclides_estendido(252, 198)     # tabela rᵢ = sᵢ·a + tᵢ·b
```

Fora dos mundos, uma consulta que é uma sentença quantificada (`∀x …`, `∃ n ∈ A : …`) numa
estrutura conhecida responde *verdadeira* ou *falsa* com a testemunha do ∃ ou o
contraexemplo do ∀: com `universo ≔ 1..5`, `∀x ∃y (y > x)` dá *falsa — contraexemplo: x = 5*.

## Provas: dedução natural

`prova("…")` confere uma prova no estilo de Fitch e marca as linhas erradas com o motivo:

```
prova("
  p → q        premissa
  q → r        premissa
  | p          hip
  | q          →E 1, 3
  | r          →E 2, 4
  p → r        →I 3–5
")
```

Barras `|` marcam as subprovas; a numeração é automática (`n.` no início é opcional e
conferido). Regras: `∧I ∧E ∨I ∨E →I →E ↔I ↔E ¬I ¬E ⊥E ¬¬E RAA ∀I ∀E ∃I ∃E =I =E`, mais
`reit`, `TND`, `MT` e `taut` (consequência tautológica das linhas citadas, conferida pelo
resolvedor SAT). Para ∀I, a subprova começa com `| [a]`; para ∃E, com `| [a] φ(a)  hip`. A
constante `a` precisa ser nova. Exemplos em `exemplos/provas.tarski`.

## Livro em LaTeX: caixas "No Tarski"

No texto do livro (compilado com LuaLaTeX):

```latex
\usepackage{tarski}          % latex/tarski.sty
...
\begin{tarski}
p, q : 𝔹
(p → q) ≡ (¬q → ¬p)
\end{tarski}
```

Antes do LaTeX, rode o gerador, que executa cada bloco e grava a caixa com o código, a
saída (tabelas, vereditos, diagramas em PDF), o link e o QR que abrem o exemplo no app:

```
node bin/tarski-latex.js livro.tex --url https://endereço-do-app/
lualatex livro.tex
```

O QR de cada caixa vai na margem externa, ao lado do topo da caixa, com tamanho
proporcional ao link. Opções do ambiente: `[continua]` (mantém as definições do bloco anterior; o link leva as
duas partes), `[sem saída]`, `[sem link]`. `\tarskiQRfalse` desliga os QR codes. Um
exemplo com erro interrompe o gerador com arquivo e linha. Exemplo completo em
`latex/exemplo.tex`. Requer `rsvg-convert` (librsvg) para os diagramas.

## Exportar para o z3

```
smtlib(252·x + 198·y = 18)    # script SMT-LIB2 (rode com: z3 arquivo.smt2)
z3py(252·x + 198·y = 18)      # o mesmo em Python (pip install z3-solver)
```
Inteiros e funções de inteiros viram `Int` e funções do z3, com a expressão original
(`(+ (* 252 x) (* 198 y))`); conjuntos, relações e mundos viram uma `Bool` por elemento.
Para validade, exporte a negação: `unsat` no z3 quer dizer válida. Os testes rodam os
scripts no z3, quando instalado, e comparam com o Tarski.

## Teoria dos números

```
x, y : -50..50                       # intervalos com mais de 64 valores: inteiros em binário
modelos(252·x + 198·y = 18)          # Bézout: todas as soluções no intervalo
n : 0..104
modelos(n ≡ 2 (mod 3) ∧ n ≡ 3 (mod 5) ∧ n ≡ 2 (mod 7))   # teorema chinês do resto
euclides(252, 198)                   # passos (a, b, q, r)
```

`div` e `mod` são a divisão euclidiana (0 ≤ a mod b < |b|), também com incógnitas.
Funções: mdc, mmc, bézout, euclides, primo, primos, divisores, fatoração, fatoração_texto,
φ, potmod, inverso, ℤ(n).

## O livro

A pasta `livro/` tem as fontes de *Matemática Discreta com o Tarski* (LuaLaTeX). O `make`
roda cada caixa "No Tarski" com `bin/tarski-latex.js`, insere a saída no texto e compila;
os links e QR codes apontam para o app publicado em
<https://vinicius-mello.github.io/tarski/>.

    cd livro && make
