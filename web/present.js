// Converte valores do interpretador em dados simples para a interface (o worker não
// pode enviar as classes nem as fórmulas). Roda dentro do worker.
import {
  Verdict, Model, Seq, TruthTable, Grid, World, Diagram, Table, Derivation, Proof, Code, show, isSymbolic,
} from '../src/runtime/values.js';

const worldView = (w) => ({
  kind: 'world', n: w.n,
  objects: w.objects.map((o) => ({ name: o.name, forma: o.forma, cor: o.cor, x: o.x, y: o.y })),
});

// [nome, texto, visão opcional]
const entries = (m) => m.entries.map(([u, v]) =>
  (v instanceof World && !isSymbolic(v) ? [u.name, '', worldView(v)] : [u.name, show(v)]));

const LABELS = {
  sat: ['satisfatível', 'insatisfatível'],
  valid: ['válida', 'não é válida'],
  equiv: ['equivalentes', 'não são equivalentes'],
  entails: ['é consequência lógica', 'não é consequência lógica'],
  world: ['verdadeira no mundo', 'falsa no mundo'],
  truth: ['verdadeira', 'falsa'],
};

export function present(v) {
  if (v instanceof Verdict) {
    const [yes, no] = LABELS[v.kind] ?? ['sim', 'não'];
    let note = null;
    if (!v.ok && v.kind === 'equiv') {
      note = `a primeira fórmula fica ${show(v.extra.left)}, a segunda ${show(v.extra.right)}`;
    }
    if (!v.ok && v.kind === 'entails') note = 'premissas verdadeiras, conclusão falsa';
    const w = v.extra?.witness;
    return {
      kind: 'verdict',
      ok: v.ok,
      label: v.ok ? yes : no,
      modelTitle: w ? v.extra.witnessTitle : v.kind === 'sat' ? 'modelo' : 'contraexemplo',
      model: w ?? (v.model ? entries(v.model) : null),
      note,
    };
  }
  if (v instanceof Model) return { kind: 'model', entries: entries(v) };
  if (v instanceof Seq && v.items.length > 0 && v.items.every((m) => m instanceof Model)) {
    const shown = v.items.slice(0, 500);
    return { kind: 'models', items: shown.map(entries), total: v.items.length };
  }
  if (v instanceof TruthTable) return { kind: 'table', headers: v.headers, rows: v.rows, varCount: v.varCount };
  if (v instanceof Grid) return { kind: 'grid', cells: v.cells, rowLabels: v.rowLabels, colLabels: v.colLabels };
  if (v instanceof Table) return { kind: 'datatable', headers: v.headers, rows: v.rows, caption: v.caption };
  if (v instanceof Derivation) return { kind: 'derivation', steps: v.steps, title: v.title };
  if (v instanceof Proof) return { kind: 'proof', lines: v.lines, ok: v.ok, summary: v.summary };
  if (v instanceof World && !isSymbolic(v)) return worldView(v);
  if (v instanceof Code) return { kind: 'code', lang: v.lang, text: v.text };
  if (v instanceof Diagram) return { kind: 'svg', svg: v.svg, text: v.text };
  if (typeof v === 'boolean') return { kind: 'bool', value: v };
  return { kind: 'text', text: show(v) };
}
