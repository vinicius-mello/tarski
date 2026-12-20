// Converte valores do interpretador em dados simples para a interface (o worker não
// pode enviar as classes nem as fórmulas). Roda dentro do worker.
import {
  Verdict, Model, Seq, TruthTable, Grid, show,
} from '../src/runtime/values.js';

const entries = (m) => m.entries.map(([u, v]) => [u.name, show(v)]);

const LABELS = {
  sat: ['satisfatível', 'insatisfatível'],
  valid: ['válida', 'não é válida'],
  equiv: ['equivalentes', 'não são equivalentes'],
  entails: ['é consequência lógica', 'não é consequência lógica'],
};

export function present(v) {
  if (v instanceof Verdict) {
    const [yes, no] = LABELS[v.kind] ?? ['sim', 'não'];
    let note = null;
    if (!v.ok && v.kind === 'equiv') {
      note = `a primeira fórmula fica ${show(v.extra.left)}, a segunda ${show(v.extra.right)}`;
    }
    if (!v.ok && v.kind === 'entails') note = 'premissas verdadeiras, conclusão falsa';
    return {
      kind: 'verdict',
      ok: v.ok,
      label: v.ok ? yes : no,
      modelTitle: v.kind === 'sat' ? 'modelo' : 'contraexemplo',
      model: v.model ? entries(v.model) : null,
      note,
    };
  }
  if (v instanceof Model) return { kind: 'model', entries: entries(v) };
  if (v instanceof Seq && v.items.length > 0 && v.items.every((m) => m instanceof Model)) {
    const shown = v.items.slice(0, 500);
    return { kind: 'models', items: shown.map(entries), total: v.items.length };
  }
  if (v instanceof TruthTable) return { kind: 'table', headers: v.headers, rows: v.rows, varCount: v.varCount };
  if (v instanceof Grid) return { kind: 'grid', cells: v.cells };
  if (typeof v === 'boolean') return { kind: 'bool', value: v };
  return { kind: 'text', text: show(v) };
}
