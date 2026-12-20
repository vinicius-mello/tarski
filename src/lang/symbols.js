// Fonte única dos símbolos da linguagem: grafias ASCII e \latex aceitas pelo lexer
// (e, mais adiante, pelo editor e pela página de ajuda).
//
// sym:   caractere canônico
// ascii: grafias em texto simples
// latex: nomes usáveis como \nome
export const SYMBOLS = [
  // definição
  { sym: '≔', ascii: [':='], latex: ['coloneq', 'def'], group: 'definição', name: 'definição' },
  // lógica
  { sym: '¬', ascii: ['not', '~'], latex: ['neg', 'lnot', 'not'], group: 'lógica', name: 'negação' },
  { sym: '∧', ascii: ['and', '&&', '/\\'], latex: ['land', 'wedge', 'and'], group: 'lógica', name: 'conjunção' },
  { sym: '∨', ascii: ['or', '||', '\\/'], latex: ['lor', 'vee', 'or'], group: 'lógica', name: 'disjunção' },
  { sym: '→', ascii: ['->', 'implies'], latex: ['to', 'rightarrow', 'implies'], group: 'lógica', name: 'condicional' },
  { sym: '↔', ascii: ['<->', 'iff'], latex: ['leftrightarrow', 'iff'], group: 'lógica', name: 'bicondicional' },
  { sym: '⊕', ascii: ['xor'], latex: ['oplus', 'xor'], group: 'lógica', name: 'ou exclusivo' },
  { sym: '⊤', ascii: [], latex: ['top'], group: 'lógica', name: 'verdadeiro' },
  { sym: '⊥', ascii: [], latex: ['bot'], group: 'lógica', name: 'falso' },
  { sym: '∀', ascii: ['forall'], latex: ['forall'], group: 'lógica', name: 'para todo' },
  { sym: '∃', ascii: ['exists'], latex: ['exists'], group: 'lógica', name: 'existe' },
  { sym: '⋀', ascii: [], latex: ['bigwedge'], group: 'lógica', name: 'conjunção de uma família' },
  { sym: '⋁', ascii: [], latex: ['bigvee'], group: 'lógica', name: 'disjunção de uma família' },
  { sym: '≡', ascii: ['<=>'], latex: ['equiv'], group: 'lógica', name: 'equivalência lógica (consulta); a ≡ b (mod n): congruência' },
  { sym: '⊨', ascii: ['|='], latex: ['models', 'vDash'], group: 'lógica', name: 'consequência lógica (consulta)' },
  // conjuntos
  { sym: '∈', ascii: ['in'], latex: ['in'], group: 'conjuntos', name: 'pertence / percorre' },
  { sym: '∉', ascii: [], latex: ['notin'], group: 'conjuntos', name: 'não pertence' },
  { sym: '∪', ascii: [], latex: ['cup'], group: 'conjuntos', name: 'união' },
  { sym: '∩', ascii: [], latex: ['cap'], group: 'conjuntos', name: 'interseção' },
  { sym: '∖', ascii: [], latex: ['setminus'], group: 'conjuntos', name: 'diferença' },
  { sym: '△', ascii: [], latex: ['triangle', 'symdiff'], group: 'conjuntos', name: 'diferença simétrica' },
  { sym: '×', ascii: [], latex: ['times'], group: 'conjuntos', name: 'produto cartesiano' },
  { sym: '⊆', ascii: [], latex: ['subseteq'], group: 'conjuntos', name: 'subconjunto' },
  { sym: '⊂', ascii: [], latex: ['subset'], group: 'conjuntos', name: 'subconjunto próprio' },
  { sym: '⊇', ascii: [], latex: ['supseteq'], group: 'conjuntos', name: 'superconjunto' },
  { sym: '⊃', ascii: [], latex: ['supset'], group: 'conjuntos', name: 'superconjunto próprio' },
  { sym: '∅', ascii: [], latex: ['emptyset', 'varnothing'], group: 'conjuntos', name: 'conjunto vazio' },
  { sym: 'ᶜ', ascii: [], latex: ['c', 'complement'], group: 'conjuntos', name: 'complemento (Aᶜ = U ∖ A)' },
  { sym: '⋃', ascii: [], latex: ['bigcup'], group: 'conjuntos', name: 'união de uma família' },
  { sym: '⋂', ascii: [], latex: ['bigcap'], group: 'conjuntos', name: 'interseção de uma família' },
  { sym: '∘', ascii: [], latex: ['circ'], group: 'relações', name: 'composição' },
  { sym: '⁺', ascii: [], latex: ['plus'], group: 'relações', name: 'fecho transitivo (R⁺)' },
  { sym: '𝔹', ascii: ['Bool'], latex: ['B', 'Bool'], group: 'conjuntos', name: 'valores lógicos' },
  { sym: '𝒫', ascii: [], latex: ['P', 'powerset'], group: 'conjuntos', name: 'conjunto das partes' },
  // números e comparação
  { sym: '≠', ascii: ['!=', '/='], latex: ['ne', 'neq'], group: 'números', name: 'diferente' },
  { sym: '≤', ascii: ['<='], latex: ['le', 'leq'], group: 'números', name: 'menor ou igual' },
  { sym: '≥', ascii: ['>='], latex: ['ge', 'geq'], group: 'números', name: 'maior ou igual' },
  { sym: '·', ascii: ['*'], latex: ['cdot'], group: 'números', name: 'produto' },
  { sym: 'Σ', ascii: [], latex: ['sum', 'Sigma'], group: 'números', name: 'somatório' },
  { sym: '∏', ascii: [], latex: ['prod'], group: 'números', name: 'produtório' },
];

const GREEK = {
  alpha: 'α', beta: 'β', gamma: 'γ', delta: 'δ', epsilon: 'ε', varepsilon: 'ε', zeta: 'ζ',
  eta: 'η', theta: 'θ', iota: 'ι', kappa: 'κ', lambda: 'λ', mu: 'μ', nu: 'ν', xi: 'ξ',
  rho: 'ρ', sigma: 'σ', upsilon: 'υ', phi: 'φ', varphi: 'φ', chi: 'χ', psi: 'ψ', omega: 'ω',
  Gamma: 'Γ', Delta: 'Δ', Theta: 'Θ', Lambda: 'Λ', Xi: 'Ξ', Phi: 'Φ', Psi: 'Ψ', Omega: 'Ω',
};

export const LATEX = new Map();
for (const s of SYMBOLS) for (const name of s.latex) LATEX.set(name, s.sym);
for (const [name, ch] of Object.entries(GREEK)) LATEX.set(name, ch);
LATEX.set('mid', '∣'); LATEX.set('divides', '∣'); LATEX.set('Z', 'ℤ');

// Símbolos da paleta que não estão na tabela acima.
export const EXTRA_PALETTE = [
  { sym: '⁻¹', group: 'relações', name: 'inversa (R⁻¹, f⁻¹)' },
  { sym: '∣', group: 'números', name: 'divide (a ∣ b)' },
  { sym: '²', group: 'números', name: 'ao quadrado' },
];

// Substituições feitas pelo editor enquanto se digita (a mais longa primeiro).
export const TYPING_REPLACEMENTS = [
  ['<->', '↔'], ['<=>', '≡'], ['≤>', '≡'], ['←>', '↔'], [':=', '≔'], ['->', '→'], ['|=', '⊨'],
  ['<=', '≤'], ['>=', '≥'], ['!=', '≠'], ['/=', '≠'],
];

export const SUPERSCRIPT_DIGITS = '⁰¹²³⁴⁵⁶⁷⁸⁹';
export const SUBSCRIPT_DIGITS = '₀₁₂₃₄₅₆₇₈₉';
