// Fonte única dos símbolos da linguagem: grafias ASCII e \latex aceitas pelo lexer
// (e, mais adiante, pelo editor e pela página de ajuda).
//
// sym:   caractere canônico
// ascii: grafias em texto simples
// latex: nomes usáveis como \nome
export const SYMBOLS = [
  // definição
  { sym: '≔', ascii: [':='], latex: ['coloneq', 'def'], name: 'definição' },
  // lógica
  { sym: '¬', ascii: ['not', '~'], latex: ['neg', 'lnot', 'not'], name: 'negação' },
  { sym: '∧', ascii: ['and', '&&', '/\\'], latex: ['land', 'wedge', 'and'], name: 'conjunção' },
  { sym: '∨', ascii: ['or', '||', '\\/'], latex: ['lor', 'vee', 'or'], name: 'disjunção' },
  { sym: '→', ascii: ['->', 'implies'], latex: ['to', 'rightarrow', 'implies'], name: 'condicional' },
  { sym: '↔', ascii: ['<->', 'iff'], latex: ['leftrightarrow', 'iff'], name: 'bicondicional' },
  { sym: '⊕', ascii: ['xor'], latex: ['oplus', 'xor'], name: 'ou exclusivo' },
  { sym: '⊤', ascii: [], latex: ['top'], name: 'verdadeiro' },
  { sym: '⊥', ascii: [], latex: ['bot'], name: 'falso' },
  { sym: '∀', ascii: ['forall'], latex: ['forall'], name: 'para todo' },
  { sym: '∃', ascii: ['exists'], latex: ['exists'], name: 'existe' },
  { sym: '⋀', ascii: [], latex: ['bigwedge'], name: 'conjunção de uma família' },
  { sym: '⋁', ascii: [], latex: ['bigvee'], name: 'disjunção de uma família' },
  { sym: '≡', ascii: ['<=>'], latex: ['equiv'], name: 'equivalência lógica (consulta)' },
  { sym: '⊨', ascii: ['|='], latex: ['models', 'vDash'], name: 'consequência lógica (consulta)' },
  // conjuntos
  { sym: '∈', ascii: ['in'], latex: ['in'], name: 'pertence / percorre' },
  { sym: '∉', ascii: [], latex: ['notin'], name: 'não pertence' },
  { sym: '∪', ascii: [], latex: ['cup'], name: 'união' },
  { sym: '∩', ascii: [], latex: ['cap'], name: 'interseção' },
  { sym: '∖', ascii: [], latex: ['setminus'], name: 'diferença' },
  { sym: '△', ascii: [], latex: ['triangle', 'symdiff'], name: 'diferença simétrica' },
  { sym: '×', ascii: [], latex: ['times'], name: 'produto cartesiano' },
  { sym: '⊆', ascii: [], latex: ['subseteq'], name: 'subconjunto' },
  { sym: '⊂', ascii: [], latex: ['subset'], name: 'subconjunto próprio' },
  { sym: '⊇', ascii: [], latex: ['supseteq'], name: 'superconjunto' },
  { sym: '⊃', ascii: [], latex: ['supset'], name: 'superconjunto próprio' },
  { sym: '∅', ascii: [], latex: ['emptyset', 'varnothing'], name: 'conjunto vazio' },
  { sym: '⋃', ascii: [], latex: ['bigcup'], name: 'união de uma família' },
  { sym: '⋂', ascii: [], latex: ['bigcap'], name: 'interseção de uma família' },
  { sym: '∘', ascii: [], latex: ['circ'], name: 'composição' },
  { sym: '⁺', ascii: [], latex: ['plus'], name: 'fecho transitivo (R⁺)' },
  { sym: '𝔹', ascii: ['Bool'], latex: ['B', 'Bool'], name: 'valores lógicos' },
  { sym: '𝒫', ascii: [], latex: ['P', 'powerset'], name: 'conjunto das partes' },
  // números e comparação
  { sym: '≠', ascii: ['!=', '/='], latex: ['ne', 'neq'], name: 'diferente' },
  { sym: '≤', ascii: ['<='], latex: ['le', 'leq'], name: 'menor ou igual' },
  { sym: '≥', ascii: ['>='], latex: ['ge', 'geq'], name: 'maior ou igual' },
  { sym: '·', ascii: ['*'], latex: ['cdot'], name: 'produto' },
  { sym: 'Σ', ascii: [], latex: ['sum', 'Sigma'], name: 'somatório' },
  { sym: '∏', ascii: [], latex: ['prod'], name: 'produtório' },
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

export const SUPERSCRIPT_DIGITS = '⁰¹²³⁴⁵⁶⁷⁸⁹';
export const SUBSCRIPT_DIGITS = '₀₁₂₃₄₅₆₇₈₉';
