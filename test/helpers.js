import { run, formatError } from '../src/index.js';

// Executa e devolve os textos exibidos; lança o erro formatado, se houver.
export function texts(src) {
  const { outputs, error } = run(src);
  if (error) throw new Error(formatError(src, error));
  return outputs.map((o) => o.text);
}

// Executa e devolve a mensagem de erro (ou null).
export function errorOf(src) {
  const { error } = run(src);
  return error ? error.message : null;
}
