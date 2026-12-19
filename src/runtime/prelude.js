// Prelúdio: definições escritas na própria linguagem do Tarski. Servem igualmente para
// relações e funções conhecidas e para incógnitas (R : 𝒫(A × A), f : A → B), e podem
// ser mostradas no livro tal como estão.
export const PRELUDE = String.raw`
# ---------- propriedades de relações ----------
reflexiva(R, A)      ≔ ∀ a ∈ A : (a, a) ∈ R
irreflexiva(R, A)    ≔ ∀ a ∈ A : (a, a) ∉ R
simétrica(R)         ≔ ∀ (a, b) ∈ R : (b, a) ∈ R
antissimétrica(R)    ≔ ∀ (a, b) ∈ R : (b, a) ∈ R → a = b
assimétrica(R)       ≔ ∀ (a, b) ∈ R : (b, a) ∉ R
transitiva(R)        ≔ ∀ (a, b), (c, d) ∈ R : b = c → (a, d) ∈ R

equivalência(R, A)   ≔ reflexiva(R, A) ∧ simétrica(R) ∧ transitiva(R)
ordem(R, A)          ≔ reflexiva(R, A) ∧ antissimétrica(R) ∧ transitiva(R)
ordem_total(R, A)    ≔ ordem(R, A) ∧ ∀ a, b ∈ A : (a, b) ∈ R ∨ (b, a) ∈ R
ordem_estrita(R, A)  ≔ irreflexiva(R, A) ∧ transitiva(R)

identidade(A)        ≔ {(a, a) | a ∈ A}
fecho_reflexivo(R, A)  ≔ R ∪ identidade(A)
fecho_simétrico(R)     ≔ R ∪ R⁻¹
fecho_transitivo(R)    ≔ R⁺
fecho_rt(R, A)         ≔ R⁺ ∪ identidade(A)

classe(a, R, A)      ≔ {b ∈ A | (a, b) ∈ R}
classes(R, A)        ≔ {classe(a, R, A) | a ∈ A}
partição(P, A)       ≔ ∅ ∉ P ∧ ⋃{X | X ∈ P} = A ∧ ∀ X, Y ∈ P : X ≠ Y → X ∩ Y = ∅

# ---------- funções ----------
função(R, A, B)      ≔ R ⊆ A × B ∧ ∀ a ∈ A : |{b ∈ B | (a, b) ∈ R}| = 1
injetora(f)          ≔ ∀ a, b ∈ dom(f) : a ≠ b → f(a) ≠ f(b)
sobrejetora(f, B)    ≔ ∀ b ∈ B : ∃ a ∈ dom(f) : f(a) = b
bijetora(f, B)       ≔ injetora(f) ∧ sobrejetora(f, B)

# ---------- outras grafias ----------
simetrica ≔ simétrica
antissimetrica ≔ antissimétrica
assimetrica ≔ assimétrica
equivalencia ≔ equivalência
fecho_simetrico ≔ fecho_simétrico
particao ≔ partição
funcao ≔ função
injetiva ≔ injetora
sobrejetiva ≔ sobrejetora
bijetiva ≔ bijetora

reflexive ≔ reflexiva
irreflexive ≔ irreflexiva
symmetric ≔ simétrica
antisymmetric ≔ antissimétrica
asymmetric ≔ assimétrica
transitive ≔ transitiva
equivalence ≔ equivalência
partial_order ≔ ordem
total_order ≔ ordem_total
strict_order ≔ ordem_estrita
identity ≔ identidade
reflexive_closure ≔ fecho_reflexivo
symmetric_closure ≔ fecho_simétrico
transitive_closure ≔ fecho_transitivo
classes_of ≔ classes
partition ≔ partição
function ≔ função
injective ≔ injetora
surjective ≔ sobrejetora
bijective ≔ bijetora
`;
