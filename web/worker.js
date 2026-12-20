// Worker de avaliação: executa o programa inteiro e devolve os resultados já
// preparados para exibição. A interface o encerra se a avaliação demorar demais.
import { Interpreter } from '../src/runtime/evaluator.js';
import { LangError, locate } from '../src/lang/errors.js';
import { present } from './present.js';

function describeError(source, err) {
  const lang = err instanceof LangError;
  const where = lang && err.span ? locate(source, err.span.start) : null;
  return {
    message: lang ? err.message : `erro interno: ${err?.message ?? err}`,
    kind: lang ? err.kind : 'internal',
    start: lang ? err.span?.start ?? null : null,
    end: lang ? err.span?.end ?? null : null,
    line: where?.line ?? null,
    col: where?.col ?? null,
  };
}

self.onmessage = ({ data }) => {
  if (data.type !== 'run') return;
  const { id, source } = data;
  const t0 = performance.now();
  try {
    const { outputs, error } = new Interpreter().run(source);
    const results = [];
    let presentError = null;
    for (const o of outputs) {
      try {
        results.push({
          source: o.source, start: o.span.start, end: o.span.end,
          line: locate(source, o.span.start).line, view: present(o.value),
        });
      } catch (e) {
        presentError = describeError(source, e);
        break;
      }
    }
    self.postMessage({
      type: 'result', id, results,
      error: error ? describeError(source, error) : presentError,
      time: performance.now() - t0,
    });
  } catch (e) {
    self.postMessage({ type: 'result', id, results: [], error: describeError(source, e), time: performance.now() - t0 });
  }
};

self.postMessage({ type: 'ready' });
