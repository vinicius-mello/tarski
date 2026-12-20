#!/usr/bin/env node
// Uso: tarski arquivo.tarski   (ou o programa pela entrada padrão)
import { readFileSync } from 'node:fs';
import { run, formatError } from '../src/index.js';

const file = process.argv[2];
const src = file && file !== '-' ? readFileSync(file, 'utf8') : readFileSync(0, 'utf8');
const t0 = performance.now();
const { outputs, error } = run(src);
for (const o of outputs) {
  console.log(`» ${o.source.replace(/"[^"]*\n[^"]*"/g, '"…"').replace(/\n\s*/g, ' ')}`);
  console.log(o.text.split('\n').map((l) => '  ' + l).join('\n'));
  console.log();
}
if (error) {
  console.error(formatError(src, error));
  if (!(error.span)) console.error(error.stack);
  process.exit(1);
}
if (process.env.TARSKI_TIME) console.error(`(${(performance.now() - t0).toFixed(0)} ms)`);
