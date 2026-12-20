// Funções embutidas. Os comandos têm nome em português e em inglês.
import { LangError } from '../lang/errors.js';
import { Builtin, FSet, Seq, Tuple, FuncTable, Grid, PowerSet, SymSet, show, key, isSymbolic } from './values.js';
import { project, imageOf, imageUnder } from './sets.js';
import { member } from './symbolic.js';
import { parseWorld, worldSpace, installWorldBuiltins, attribute, universeOf } from './world.js';
import { World } from './values.js';
import { installNumberBuiltins } from './numbers.js';
import { hasse, graph, arrows, dpllTree } from './diagrams.js';
import { normalFormSteps, dpll, closureSteps } from './didactic.js';
import { Table } from './values.js';
import * as Q from './queries.js';
import { checkProof } from './proof.js';

export function installBuiltins(interp) {
  const g = interp.global;
  const def = (names, fn) => {
    for (const n of names) g.define(n, new Builtin(names[0], fn));
  };
  const arity = (name, args, min, max = min) => {
    if (args.length < min || args.length > max) {
      const n = min === max ? `${min}` : `de ${min} a ${max}`;
      throw new LangError(`${name} espera ${n} argumento(s), recebeu ${args.length}`);
    }
  };
  const limitArg = (name, v) => {
    if (v === undefined) return undefined;
    if (!Number.isInteger(v) || v < 1) throw new LangError(`o limite de ${name} deve ser um inteiro positivo`);
    return v;
  };

  // constantes
  g.define('𝔹', FSet.from([true, false]));
  g.define('∅', FSet.from([]));
  for (const n of ['true', 'verdadeiro']) g.define(n, true);
  for (const n of ['false', 'falso']) g.define(n, false);

  // ---------- consultas lógicas ----------
  def(['sat', 'satisfazível', 'satisfazivel', 'satisfatível', 'satisfativel', 'satisfiable'], (a) => {
    arity('sat', a, 1);
    return Q.sat(Q.asFormula(a[0], 'sat'));
  });
  def(['válida', 'valida', 'valid', 'tautologia', 'tautology'], (a) => {
    arity('válida', a, 1);
    return Q.valid(Q.asFormula(a[0], 'válida'));
  });
  def(['equivalentes', 'equivalent'], (a) => {
    arity('equivalentes', a, 2);
    return Q.equivalent(Q.asFormula(a[0]), Q.asFormula(a[1]));
  });
  def(['consequência', 'consequencia', 'entails'], (a) => {
    arity('consequência', a, 2);
    return Q.entails(Q.asFormula(a[0]), Q.asFormula(a[1]));
  });
  def(['modelo', 'model'], (a) => {
    arity('modelo', a, 1);
    return Q.oneModel(Q.asFormula(a[0], 'modelo'));
  });
  def(['modelos', 'models'], (a) => {
    arity('modelos', a, 1, 2);
    const list = Q.allModels(Q.asFormula(a[0], 'modelos'), limitArg('modelos', a[1]));
    list.ofModels = true; // para exibir «nenhum modelo» quando vazia
    return list;
  });
  def(['tabela', 'table'], (a) => {
    if (a.length === 0) throw new LangError('tabela espera ao menos uma fórmula');
    return Q.truthTable(a.map((x) => Q.asFormula(x, 'tabela')));
  });
  def(['fnd', 'dnf'], (a) => { arity('fnd', a, 1); return Q.dnf(Q.asFormula(a[0], 'fnd')); });
  def(['fnc', 'cnf'], (a) => { arity('fnc', a, 1); return Q.cnf(Q.asFormula(a[0], 'fnc')); });

  // ---------- conjuntos e números ----------
  def(['𝒫', 'partes', 'powerset'], (a) => {
    arity('𝒫', a, 1);
    if (a[0] instanceof PowerSet) {
      // 𝒫(𝒫(A)): o conjunto interno precisa existir de fato
      try { a[0] = a[0].materialize(); } catch (e) { throw new LangError(e.message); }
    }
    if (!(a[0] instanceof FSet)) throw new LangError(`𝒫 espera um conjunto conhecido, não ${show(a[0])}`);
    return new PowerSet(a[0]);
  });
  // domínio e imagem de uma relação (conjunto de pares) ou de uma função finita
  def(['dom', 'domínio', 'dominio', 'domain'], (a) => {
    arity('dom', a, 1);
    if (a[0] instanceof FuncTable) return a[0].domain;
    if (a[0] instanceof FSet || a[0] instanceof SymSet) return project(a[0], 0);
    throw new LangError(`dom espera uma relação ou função, não ${show(a[0])}`);
  });
  const relOrFunc = (name, v) => {
    if (v instanceof FuncTable || v instanceof FSet || v instanceof SymSet) return v;
    throw new LangError(`${name} espera uma função finita ou relação, não ${show(v)}; para uma função definida por fórmula, escreva {f(x) | x ∈ X}`);
  };
  def(['img', 'imagem', 'image', 'range'], (a) => {
    arity('img', a, 1, 2);
    if (a.length === 2) return imageUnder(relOrFunc('img', a[0]), a[1], 0, member);
    if (a[0] instanceof FuncTable) return imageOf(a[0]);
    if (a[0] instanceof FSet || a[0] instanceof SymSet) return project(a[0], 1);
    throw new LangError(`img espera uma relação ou função, não ${show(a[0])}`);
  });
  def(['preimagem', 'pré_imagem', 'preimage'], (a) => {
    arity('preimagem', a, 2);
    return imageUnder(relOrFunc('preimagem', a[0]), a[1], 1, member);
  });
  const numbers = (name, a) => {
    const xs = a.length === 1 && (a[0] instanceof FSet || a[0] instanceof Seq)
      ? (a[0] instanceof FSet ? a[0].values() : a[0].items) : a;
    if (xs.length === 0) throw new LangError(`${name} de um conjunto vazio`);
    if (xs.some((x) => typeof x !== 'number')) throw new LangError(`${name} espera números conhecidos`);
    return xs;
  };
  def(['min'], (a) => Math.min(...numbers('min', a)));
  def(['max'], (a) => Math.max(...numbers('max', a)));

  // ---------- diagramas ----------
  // (venn é uma forma especial, tratada no avaliador)
  def(['hasse'], (a) => { arity('hasse', a, 1, 2); return hasse(a[0], a[1]); });
  def(['grafo', 'graph'], (a) => { arity('grafo', a, 1, 2); return graph(a[0], a[1]); });
  // setas(f) para função finita, setas(f, A[, B]) para f(x) ≔ …, setas(R[, A, B]) para relação
  def(['setas', 'arrows'], (a) => {
    arity('setas', a, 1, 3);
    let [f, A, B] = a;
    if (!(f instanceof FuncTable) && !(f instanceof FSet) && !(f instanceof SymSet)) {
      if (!(A instanceof FSet)) throw new LangError('setas(f, A): diga o domínio A da função');
      const table = new Map(A.values().map((x) => [key(x), interp.apply(f, [x])]));
      f = new FuncTable(A, table, { codomain: B });
    }
    return arrows(f, A, B);
  });
  def(['venn'], () => { throw new LangError('venn'); });
  // exportação (formas especiais no avaliador, para guardar o texto da fórmula)
  def(['smtlib', 'smt'], () => { throw new LangError('smtlib'); });
  def(['z3py', 'z3'], () => { throw new LangError('z3py'); });
  def(['esforço', 'esforco', 'effort'], () => { throw new LangError('esforço'); });

  // ---------- modos didáticos ----------
  def(['fnc_passos', 'cnf_steps'], (a) => {
    arity('fnc_passos', a, 1);
    return normalFormSteps(Q.asFormula(a[0], 'fnc_passos'), 'fnc').derivation;
  });
  def(['fnd_passos', 'dnf_steps'], (a) => {
    arity('fnd_passos', a, 1);
    return normalFormSteps(Q.asFormula(a[0], 'fnd_passos'), 'fnd').derivation;
  });
  def(['dpll'], (a) => {
    arity('dpll', a, 1);
    return dpllTree(dpll(Q.asFormula(a[0], 'dpll')));
  });
  def(['fecho_passos', 'closure_steps'], (a) => {
    arity('fecho_passos', a, 1);
    if (isSymbolic(a[0])) throw new LangError('fecho_passos: a relação ainda tem incógnitas; use um modelo, por exemplo fecho_passos(m[R])');
    return closureSteps(a[0]);
  });

  // ---------- teoria dos números ----------
  installNumberBuiltins(def, arity);

  // ---------- Mundo de Tarski ----------
  // mundo("a: quadrado azul (1, 5) …")  ou  mundo(4, "…")  (tabuleiro 5 × 5 por omissão)
  def(['mundo', 'world'], (a) => {
    arity('mundo', a, 1, 2);
    const [n, text] = a.length === 2 ? a : [5, a[0]];
    if (typeof text !== 'string') throw new LangError('mundo espera a descrição dos objetos entre aspas');
    return parseWorld(n, text);
  });
  // mundos(n, k): todos os mundos n × n com k objetos (a, b, c, …), para declarar incógnitas
  def(['mundos', 'worlds'], (a) => {
    arity('mundos', a, 2);
    return worldSpace(a[0], a[1]);
  });
  def(['objetos', 'objects'], (a) => {
    arity('objetos', a, 1);
    if (!(a[0] instanceof World)) throw new LangError(`objetos espera um mundo, não ${show(a[0])}`);
    return universeOf(a[0]);
  });
  installWorldBuiltins(def, arity);
  def(['forma', 'shape'], attribute('forma', 'forma'));
  def(['cor', 'color'], attribute('cor', 'cor'));
  def(['coluna', 'column'], attribute('coluna', 'x'));
  def(['linha', 'row'], attribute('linha', 'y'));

  // ---------- grades ----------
  // grade("53..7....\n6..195...") → função (i, j) ↦ dígito (0 nas casas vazias)
  def(['prova', 'proof', 'fitch'], (a) => {
    arity('prova', a, 1);
    if (typeof a[0] !== 'string') throw new LangError('prova espera o texto da prova entre aspas');
    return checkProof(a[0]);
  });
  def(['grade', 'grid'], (a) => {
    arity('grade', a, 1);
    if (typeof a[0] !== 'string') throw new LangError('grade espera uma cadeia de caracteres');
    const cells = [...a[0]].filter((c) => /[0-9.]/.test(c)).map((c) => (c === '.' ? 0 : Number(c)));
    const n = Math.round(Math.sqrt(cells.length));
    if (n * n !== cells.length || n === 0) {
      throw new LangError(`a grade tem ${cells.length} casas, que não formam um quadrado`);
    }
    const dom = [];
    const table = new Map();
    for (let i = 1; i <= n; i++) {
      for (let j = 1; j <= n; j++) {
        const t = new Tuple([i, j]);
        dom.push(t);
        table.set(key(t), cells[(i - 1) * n + (j - 1)]);
      }
    }
    return new FuncTable(FSet.from(dom), table);
  });
  // matriz(f, linhas, colunas): exibe f(i, j) como tabela
  // matriz(R, A[, B]): matriz 0/1 da relação R ⊆ A × B
  def(['matriz', 'matrix'], (a) => {
    arity('matriz', a, 2, 3);
    if (a[0] instanceof FSet || a[0] instanceof SymSet) {
      const [R, A, B = a[1]] = a;
      if (isSymbolic(R)) throw new LangError('matriz: a relação ainda tem incógnitas; use um modelo, por exemplo matriz(m[R], A)');
      if (!(A instanceof FSet) || !(B instanceof FSet)) throw new LangError('matriz(R, A, B) espera conjuntos conhecidos');
      const cells = A.values().map((x) => B.values().map((y) => (R.has(new Tuple([x, y])) ? '1' : '0')));
      return new Grid(cells, A.values().map(show), B.values().map(show));
    }
    if (a.length !== 3) throw new LangError('matriz(f, linhas, colunas) espera 3 argumentos');
    const [f, R, C] = a;
    if (!(R instanceof FSet) || !(C instanceof FSet)) throw new LangError('matriz espera dois conjuntos de índices');
    const cells = R.values().map((i) => C.values().map((j) => {
      const v = interp.apply(f, [i, j]);
      if (isSymbolic(v)) throw new LangError('matriz precisa de valores conhecidos: use m[f] com um modelo m');
      return show(v);
    }));
    return new Grid(cells);
  });

}
