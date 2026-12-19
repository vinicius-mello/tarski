// Erros com posição no código-fonte: span = { start, end } (deslocamentos em unidades UTF-16).
export class LangError extends Error {
  constructor(message, span, kind = 'error') {
    super(message);
    this.span = span ?? null;
    this.kind = kind; // 'syntax' | 'error'
  }
}

export function locate(source, offset) {
  let line = 1, col = 1;
  for (let i = 0; i < offset && i < source.length; i++) {
    if (source[i] === '\n') { line++; col = 1; } else col++;
  }
  return { line, col };
}

export function formatError(source, err) {
  if (!(err instanceof LangError) || !err.span) return `erro: ${err.message}`;
  const { line, col } = locate(source, err.span.start);
  const text = source.split('\n')[line - 1] ?? '';
  const width = Math.max(1, Math.min(err.span.end - err.span.start, text.length - col + 1));
  const tag = err.kind === 'syntax' ? 'erro de sintaxe' : 'erro';
  return `${tag} (linha ${line}, coluna ${col}): ${err.message}\n  ${text}\n  ${' '.repeat(col - 1)}${'^'.repeat(width)}`;
}
