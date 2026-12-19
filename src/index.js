// Ponto de entrada da biblioteca.
export { Interpreter } from './runtime/evaluator.js';
export { formatError } from './lang/errors.js';
export { show } from './runtime/values.js';

import { Interpreter } from './runtime/evaluator.js';

// Executa um programa do zero. Devolve { outputs, error }.
export function run(src) {
  return new Interpreter().run(src);
}
