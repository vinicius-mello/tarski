// Mundo de Tarski: tabuleiro n × n com objetos de forma (quadrado, triângulo, círculo)
// e cor (azul, cinza, rosa). A linha 1 fica embaixo e a coluna 1 à esquerda.
//
// Os predicados funcionam igualmente com objetos conhecidos e desconhecidos: os
// atributos de um objeto desconhecido são SymEnum e o resultado vira uma fórmula.
import { LangError } from '../lang/errors.js';
import { mkVar, mkNot, mkAnd } from '../logic/circuit.js';
import { Obj, World, FSet, SymEnum, key, show, isSymbolic } from './values.js';
import { lift, eqValues } from './symbolic.js';

export const SHAPES = ['quad', 'tri', 'circ'];
export const COLORS = ['azul', 'cinza', 'rosa'];

const SHAPE_WORDS = {
  quad: 'quad', quadrado: 'quad', square: 'quad',
  tri: 'tri', 'triângulo': 'tri', triangulo: 'tri', triangle: 'tri',
  circ: 'circ', 'círculo': 'circ', circulo: 'circ', circle: 'circ',
};
const COLOR_WORDS = {
  azul: 'azul', blue: 'azul', cinza: 'cinza', gray: 'cinza', grey: 'cinza', rosa: 'rosa', pink: 'rosa',
};

export function universeOf(w) {
  if (!w.universe) w.universe = FSet.from(w.objects);
  return w.universe;
}

// mundo("a: quadrado azul (1, 5)\nb: triângulo cinza (3, 4)")
export function parseWorld(n, text) {
  if (!Number.isInteger(n) || n < 1 || n > 12) throw new LangError('o tabuleiro deve ter de 1 a 12 casas de lado');
  const objects = [];
  const items = text.split(/[\n;]+/).map((s) => s.trim()).filter(Boolean);
  for (const item of items) {
    const m = /^([\p{L}_][\p{L}\p{N}_']*)\s*:\s*([\p{L}]+)\s+([\p{L}]+)\s*\(\s*(\d+)\s*,\s*(\d+)\s*\)$/u.exec(item);
    if (!m) {
      throw new LangError(`não entendi «${item}»; escreva, por exemplo, «a: quadrado azul (1, 5)»`);
    }
    const [, name, shapeW, colorW, xs, ys] = m;
    const forma = SHAPE_WORDS[shapeW.toLowerCase()];
    const cor = COLOR_WORDS[colorW.toLowerCase()];
    if (!forma) throw new LangError(`forma desconhecida «${shapeW}» (use quadrado, triângulo ou círculo)`);
    if (!cor) throw new LangError(`cor desconhecida «${colorW}» (use azul, cinza ou rosa)`);
    const x = Number(xs), y = Number(ys);
    if (x < 1 || x > n || y < 1 || y > n) throw new LangError(`${name} está fora do tabuleiro ${n}×${n}: (${x}, ${y})`);
    if (objects.some((o) => o.name === name)) throw new LangError(`há dois objetos chamados ${name}`);
    const other = objects.find((o) => o.x === x && o.y === y);
    if (other) throw new LangError(`${name} e ${other.name} ocupam a mesma casa (${x}, ${y})`);
    objects.push(new Obj(name, forma, cor, x, y));
  }
  return new World(n, objects);
}

// ---------- espaço de mundos (para incógnitas) ----------
export class WorldSpace {
  constructor(n, names) { this.n = n; this.names = names; }
}

export function worldSpace(n, spec) {
  if (!Number.isInteger(n) || n < 1 || n > 8) throw new LangError('mundos(n, …): o tabuleiro deve ter de 1 a 8 casas de lado');
  let names;
  if (Number.isInteger(spec)) {
    if (spec < 1 || spec > 12) throw new LangError('mundos(n, k): k deve estar entre 1 e 12');
    names = Array.from({ length: spec }, (_, i) => String.fromCharCode(97 + i));
  } else if (typeof spec === 'string') {
    names = spec.split(/[\s,]+/).filter(Boolean);
  } else {
    throw new LangError('mundos(n, k) espera o número de objetos ou uma lista de nomes como "a b c"');
  }
  if (names.length > n * n) throw new LangError(`${names.length} objetos não cabem num tabuleiro ${n}×${n}`);
  return new WorldSpace(n, names);
}

// Incógnita mundo: forma, cor e posição de cada objeto; casas distintas.
export function declareWorld(u, space) {
  const { n, names } = space;
  const coords = Array.from({ length: n }, (_, i) => i + 1);
  const enumOf = (label, values) => {
    const entries = values.map((v) => [v, mkVar({ label: `${label} = ${show(v)}`, owner: u, compound: true })]);
    u.vars.push(...entries.map(([, x]) => x));
    u.groups.push(entries.map(([, x]) => x));
    return new SymEnum(entries);
  };
  const objects = names.map((name) => new Obj(
    name,
    enumOf(`forma(${name})`, SHAPES),
    enumOf(`cor(${name})`, COLORS),
    enumOf(`x(${name})`, coords),
    enumOf(`y(${name})`, coords),
  ));
  const distinct = [];
  for (let i = 0; i < objects.length; i++) {
    for (let j = i + 1; j < objects.length; j++) {
      const a = objects[i], b = objects[j];
      distinct.push(mkNot(mkAnd([eqValues(a.x, b.x), eqValues(a.y, b.y)])));
    }
  }
  u.constraint = mkAnd(distinct);
  u.value = new World(n, objects);
  const pick = (e, assign) => (e.entries.find(([, l]) => assign(l)) ?? e.entries[0])[0];
  u.decode = (assign) => new World(n, objects.map((o) => new Obj(
    o.name, pick(o.forma, assign), pick(o.cor, assign), pick(o.x, assign), pick(o.y, assign),
  )));
}

// ---------- predicados ----------
function obj(v, pred) {
  if (!(v instanceof Obj)) throw new LangError(`${pred} espera objetos do mundo, não ${show(v)}`);
  return v;
}

const between = (ax, ay, bx, by, cx, cy) => {
  // b está entre a e c: alinhado com eles e estritamente no meio (como em fol_eval.js)
  if ((ax === bx && ay === by) || (cx === bx && cy === by)) return false;
  const cross = (bx - ax) * (cy - ay) - (by - ay) * (cx - ax);
  if (cross !== 0) return false;
  const inside = (p, q, r) => (p < q && q < r) || (r < q && q < p);
  if (ax === cx) return bx === ax && inside(ay, by, cy);
  if (ay === cy) return by === ay && inside(ax, bx, cx);
  return inside(ax, bx, cx) && inside(ay, by, cy);
};

// nome principal, sinônimos, aridade, definição
export const PREDICATES = [
  [['Quad', 'Square'], 1, (a) => eqValues(a.forma, 'quad')],
  [['Tri', 'Triangle'], 1, (a) => eqValues(a.forma, 'tri')],
  [['Circ', 'Circle'], 1, (a) => eqValues(a.forma, 'circ')],
  [['Azul', 'Blue'], 1, (a) => eqValues(a.cor, 'azul')],
  [['Cinza', 'Gray'], 1, (a) => eqValues(a.cor, 'cinza')],
  [['Rosa', 'Pink'], 1, (a) => eqValues(a.cor, 'rosa')],
  [['AcimaDe', 'AboveOf'], 2, (a, b) => lift((p, q) => p > q, a.y, b.y)],
  [['AbaixoDe', 'BelowOf'], 2, (a, b) => lift((p, q) => p < q, a.y, b.y)],
  [['EsquerdaDe', 'LeftOf'], 2, (a, b) => lift((p, q) => p < q, a.x, b.x)],
  [['DireitaDe', 'RightOf'], 2, (a, b) => lift((p, q) => p > q, a.x, b.x)],
  [['MesmaLinha', 'SameRow'], 2, (a, b) => eqValues(a.y, b.y)],
  [['MesmaColuna', 'SameColumn'], 2, (a, b) => eqValues(a.x, b.x)],
  [['MesmaForma', 'SameShape'], 2, (a, b) => eqValues(a.forma, b.forma)],
  [['MesmaCor', 'SameColor'], 2, (a, b) => eqValues(a.cor, b.cor)],
  [['Adjacente', 'Adjacent'], 2,
    (a, b) => lift((ax, ay, bx, by) => Math.abs(ax - bx) + Math.abs(ay - by) === 1, a.x, a.y, b.x, b.y)],
  [['Entre', 'Between'], 3,
    (a, b, c) => lift(between, a.x, a.y, b.x, b.y, c.x, c.y)],
];

export function installWorldBuiltins(def, arity) {
  for (const [names, n, fn] of PREDICATES) {
    def(names, (args) => {
      arity(names[0], args, n);
      return fn(...args.map((v) => obj(v, names[0])));
    });
  }
}

// atributos de um objeto, como funções (úteis em consultas e compreensões)
export function attribute(name, field) {
  return (args) => {
    if (args.length !== 1) throw new LangError(`${name} espera 1 argumento`);
    return obj(args[0], name)[field];
  };
}

export const isWorldLike = (v) => v instanceof World;
export { key, isSymbolic };
