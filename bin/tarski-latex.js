#!/usr/bin/env node
// Gera as caixas "No Tarski" de um livro em LaTeX.
//
//   node bin/tarski-latex.js livro.tex [--url https://…/tarski/]
//
// Lê livro.tex (seguindo \input e \include), roda cada ambiente tarski e grava
// tarski-gerado/<livro>-<n>.tex com o código, a saída, o link e o QR; os
// diagramas viram PDF (rsvg-convert). Um exemplo com erro interrompe o processo,
// para o livro nunca mostrar uma saída diferente da do sistema.
import { readFileSync, writeFileSync, mkdirSync, readdirSync, rmSync, existsSync } from 'node:fs';
import { dirname, join, basename, resolve } from 'node:path';
import { deflateRawSync } from 'node:zlib';
import { spawnSync } from 'node:child_process';
import { Interpreter } from '../src/index.js';
import { present } from '../web/present.js';
import { worldSVG } from '../src/runtime/worldsvg.js';

// ---------- argumentos ----------
const args = process.argv.slice(2);
const opt = (name, dflt) => {
  const i = args.indexOf(name);
  if (i < 0) return dflt;
  const v = args[i + 1];
  args.splice(i, 2);
  return v;
};
const baseUrl = opt('--url', process.env.TARSKI_URL ?? 'https://tarski.invalid/');
const main = args[0];
if (!main) {
  console.error('uso: tarski-latex livro.tex [--url https://endereço-do-app/]');
  process.exit(2);
}
if (baseUrl.includes('tarski.invalid')) {
  console.warn('aviso: sem --url, os links apontam para https://tarski.invalid/ (troque quando o app estiver publicado)');
}

// ---------- leitura dos blocos ----------
const stripComment = (line) => line.replace(/(^|[^\\])%.*$/, '$1');

function collect(file, blocks, seen = new Set()) {
  const path = resolve(file.endsWith('.tex') || existsSync(file) ? file : file + '.tex');
  if (seen.has(path)) return;
  seen.add(path);
  const lines = readFileSync(path, 'utf8').split('\n');
  for (let i = 0; i < lines.length; i++) {
    const code = stripComment(lines[i]);
    const begin = /\\begin\{tarski\}(?:\[([^\]]*)\])?/.exec(code);
    if (begin) {
      const body = [];
      const rest = code.slice(begin.index + begin[0].length);
      if (rest.trim()) body.push(rest);
      const start = i + 1; // linha (contando de 1) do \begin{tarski}
      while (++i < lines.length && !/^\s*\\end\{tarski\}/.test(lines[i])) body.push(lines[i]);
      if (i >= lines.length) fail(`${path}:${start}: \\begin{tarski} sem \\end{tarski}`);
      const options = (begin[1] ?? '').split(',').map((s) => s.trim()).filter(Boolean);
      const lead = rest.trim() ? 0 : body.findIndex((l) => l.trim()) + 1; // linhas até o código
      blocks.push({ file: path, line: start + lead, code: dedent(body), options });
      continue;
    }
    // \input / \include na ordem em que aparecem
    for (const m of code.matchAll(/\\(?:input|include)\{([^}]+)\}/g)) {
      const target = join(dirname(path), m[1]);
      if (existsSync(target) || existsSync(target + '.tex')) collect(target, blocks, seen);
    }
  }
}

function dedent(lines) {
  while (lines.length && !lines[0].trim()) lines.shift();
  while (lines.length && !lines[lines.length - 1].trim()) lines.pop();
  const ind = Math.min(...lines.filter((l) => l.trim()).map((l) => l.match(/^\s*/)[0].length));
  return lines.map((l) => l.slice(Number.isFinite(ind) ? ind : 0)).join('\n');
}

function fail(msg) {
  console.error(msg);
  process.exit(1);
}

// ---------- LaTeX ----------
const TEX_ESC = { '\\': '\\textbackslash{}', '{': '\\{', '}': '\\}', $: '\\$', '&': '\\&', '#': '\\#', '^': '\\^{}', _: '\\_', '%': '\\%', '~': '\\~{}' };
const tex = (s) => String(s).replace(/[\\{}$&#^_%~]/g, (c) => TEX_ESC[c]);
const mono = (s) => `{\\tarskimono ${tex(s)}}`;
const verb = (text) => `\\begin{TarskiSaida}\n${text}\n\\end{TarskiSaida}`;

// link do programa: ?p=<deflate-raw em base64url, com «.» no lugar de «_»>
function link(code) {
  const b64 = deflateRawSync(Buffer.from(code, 'utf8')).toString('base64')
    .replace(/\+/g, '-').replace(/\//g, '.').replace(/=+$/, '');
  return `${baseUrl}${baseUrl.includes('?') ? '&' : '?'}p=${b64}`;
}

// altura do QR (vai na margem): cresce com o link, até caber na margem interna
function qrHeight(url) {
  const n = url.length;
  if (n > 600) console.warn(`aviso: link com ${n} caracteres; o QR pode ficar difícil de ler`);
  return n <= 120 ? '1.5cm' : n <= 250 ? '1.9cm' : '2.3cm';
}

// ---------- diagramas em PDF ----------
const SVG_STYLE = `
text { font-family: 'JuliaMono', 'DejaVu Sans Mono', monospace; font-size: 13px; fill: #1d1d1f; text-anchor: middle; }
.dg-node rect, .dg-node circle { fill: #fff; stroke: #7a3fbf; stroke-width: 1.5; }
.dg-edge { stroke: #6b6b70; stroke-width: 1.4; fill: none; }
.dg-arrowhead { fill: #6b6b70; }
.dg-set { fill: #efefec; stroke: #c9c9c4; stroke-width: 1.2; }
.dg-universe { fill: none; stroke: #9a9a9f; stroke-width: 1.2; }
.dg-ring { fill: none; stroke: #1d1d1f; stroke-width: 1.5; }
.dg-shade { fill: #7a3fbf; fill-opacity: 0.35; }
.dg-setname { font-family: sans-serif; font-style: italic; font-weight: bold; fill: #7a3fbf; }
.dg-clauses { text-anchor: start; fill: #6b6b70; }
.dg-decision rect { fill: #efefec; stroke: none; }
.dg-decision text { fill: #7a3fbf; font-weight: bold; }
.dg-bad rect { stroke: #c4372f; fill: #fbeae8; }
.dg-good rect { stroke: #2f8a4c; fill: #e7f4eb; }
.w-board { fill: #fff; stroke: none; }
.w-frame { fill: none; stroke: #1d1d1f; stroke-width: 1.5; }
.w-grid { stroke: #d9d9d4; stroke-width: 1; }
.w-coord { fill: #6b6b70; font-size: 11px; }
.w-shape { stroke: #1d1d1f; stroke-width: 1.3; }
.w-name { font-size: 12px; font-style: italic; }
`;

let haveRsvg = null;
function svgToPdf(svg, file) {
  if (haveRsvg === null) haveRsvg = spawnSync('rsvg-convert', ['--version']).status === 0;
  if (!haveRsvg) fail('rsvg-convert não encontrado: instale librsvg para converter os diagramas');
  const full = svg.replace(/^<svg /, '<svg xmlns="http://www.w3.org/2000/svg" ')
    .replace(/^(<svg[^>]*>)/, `$1<style>${SVG_STYLE}</style>`);
  const r = spawnSync('rsvg-convert', ['-f', 'pdf', '-o', file], { input: full });
  if (r.status !== 0) fail(`rsvg-convert falhou: ${r.stderr}`);
}

// ---------- uma saída ----------
function render(view, ctx) {
  const image = (svg) => {
    const name = `${ctx.prefix}-${++ctx.images}.pdf`;
    svgToPdf(svg, join(ctx.dir, name));
    return `\\tarskiimagem{${ctx.rel}/${name}}`;
  };
  const entriesTeX = (entries) => {
    const plain = entries.filter((e) => !e[2]).map(([n, v]) => `${n} = ${v}`);
    const rich = entries.filter((e) => e[2]);
    const out = [];
    if (plain.length) out.push(verb(plain.join(', ')));
    for (const [n, , w] of rich) out.push(`\\tarskinota{${tex(n)} =}`, image(worldSVG(w)));
    return out.join('\n');
  };
  switch (view.kind) {
    case 'verdict': {
      const mark = (t, extra = '') => `\\tarski${view.ok ? 'sim' : 'nao'}${extra && `[{${extra}}]`}{${t}}`;
      const short = view.model && view.model.every((e) => !e[2]) &&
        view.model.map(([n, v]) => `${n} = ${v}`).join(', ');
      if (short && short.length <= 60 && !short.includes('\n')) {
        // testemunha/contraexemplo curto: numa linha só, como na web
        const out = [mark(tex(view.label), `\\small\\tarskimono\\ — ${tex(view.modelTitle)}: ${tex(short)}`)];
        if (view.note) out.push(`\\tarskinota{${tex(view.note)}}`);
        return out.join('\n');
      }
      const out = [mark(tex(view.label))];
      if (view.model) {
        out.push(`\\tarskinota{${tex(view.modelTitle)}:}`);
        out.push(entriesTeX(view.model));
      }
      if (view.note) out.push(`\\tarskinota{${tex(view.note)}}`);
      return out.join('\n');
    }
    case 'model': return entriesTeX(view.entries);
    case 'models': {
      const MAX = 20;
      const lines = view.items.slice(0, MAX).map((m, i) => `${String(i + 1).padStart(String(Math.min(view.total, MAX)).length)}. ${m.map(([n, v]) => `${n} = ${v}`).join(', ')}`);
      if (view.total > MAX) lines.push(`… (${view.total} modelos ao todo)`);
      return verb(lines.join('\n'));
    }
    case 'table': {
      const cols = view.headers.map((_, i) => (i === view.varCount && i > 0 ? '|c' : 'c')).join('');
      const head = view.headers.map(mono).join(' & ');
      const rows = view.rows.map((r) => r.map((b) => (b ? '\\tarskiV' : '\\tarskiF')).join(' & ')).join(' \\\\\n');
      return `\\par\\smallskip\\hspace*{1.2em}\\tarskiajusta{\\small\\begin{tabular}{${cols}}\n${head} \\\\ \\midrule\n${rows}\n\\end{tabular}}\\par\\smallskip`;
    }
    case 'grid': {
      const lab = !!view.rowLabels;
      const cols = (lab ? 'r|' : '') + view.cells[0].map(() => 'c').join('');
      const head = view.colLabels ? `${lab ? ' & ' : ''}${view.colLabels.map(mono).join(' & ')} \\\\ \\hline\n` : '';
      const rows = view.cells.map((r, i) => (lab ? `${mono(view.rowLabels[i])} & ` : '') + r.map(mono).join(' & ')).join(' \\\\\n');
      return `\\par\\smallskip\\hspace*{1.2em}{\\small\\begin{tabular}{${cols}}\n${head}${rows}\n\\end{tabular}}\\par\\smallskip`;
    }
    case 'datatable': {
      const cols = view.headers.map(() => 'l').join('');
      const head = view.headers.map(mono).join(' & ');
      const rows = view.rows.map((r) => r.map(mono).join(' & ')).join(' \\\\\n');
      const cap = view.caption ? `\n\\tarskinota{${tex(view.caption)}}` : '';
      return `\\par\\smallskip\\hspace*{1.2em}\\tarskiajusta{\\small\\begin{tabular}{${cols}}\n\\toprule ${head} \\\\ \\midrule\n${rows} \\\\ \\bottomrule\n\\end{tabular}}\\par${cap}`;
    }
    case 'derivation': {
      const rows = view.steps.map((st, i) => (i === 0 ? '' : `$\\equiv$ & \\tarskilei{${tex(st.law)}} \\\\\n`)
        + ` & ${mono(st.expr)} \\\\`).join('\n');
      return `\\par\\smallskip\\hspace*{1.2em}{\\small\\begin{tabular}{@{}l@{\\ }l@{}}\n${rows}\n\\end{tabular}}\\par\\smallskip`;
    }
    case 'proof': {
      const rows = view.lines.map((l) => {
        const bars = Array.from({ length: l.depth + 1 }, (_, k) =>
          (l.sibling && k === l.depth ? '\\tarskibarranova' : '\\tarskibarra')).join('');
        const f = l.hyp || l.premEnd ? `\\tarskihip{${tex(l.text)}}` : `{}${tex(l.text)}`;
        const rule = l.errors.length ? `\\textcolor{tarskivermelho}{${tex(l.rule)}}` : `\\textcolor{tarskicinza}{${tex(l.rule)}}`;
        const row = `${l.n} & ${bars}${f} & ${rule} \\\\`;
        return l.errors.length ? `${row}\n & \\multicolumn{2}{l}{\\tarskierro{${tex(l.errors.join('; '))}}} \\\\` : row;
      }).join('\n');
      // o sequente vai na fonte de código (tem ¬, ∨, ⊢…)
      const m = /^([^:]*:)\s*(.*)$/.exec(view.summary);
      const label = view.ok && m ? `${tex(m[1])} {\\tarskimono\\mdseries ${tex(m[2])}}` : tex(view.summary);
      const verdict = view.ok ? `\\tarskisim{${label}}` : `\\tarskinao{${label}}`;
      return `\\begin{tarskiprova}\n${rows}\n\\end{tarskiprova}\n${verdict}`;
    }
    case 'bool': return `\\par\\hspace*{1.2em}${view.value ? '\\tarskiV' : '\\tarskiF'}\\par`;
    case 'world': return image(worldSVG(view));
    case 'svg': return image(view.svg);
    case 'code': return verb(view.text);
    default: return verb(view.text);
  }
}

// ---------- principal ----------
const blocks = [];
collect(main, blocks);
const job = basename(main).replace(/\.tex$/, '');
const rel = 'tarski-gerado';
const dir = join(dirname(resolve(main.endsWith('.tex') ? main : main + '.tex')), rel);
mkdirSync(dir, { recursive: true });
for (const f of readdirSync(dir)) if (f.startsWith(`${job}-`)) rmSync(join(dir, f));

let interp = null, chain = '', queries = 0;
blocks.forEach((b, k) => {
  const n = k + 1;
  const cont = b.options.includes('continua');
  if (!cont || !interp) { interp = new Interpreter(); chain = ''; }
  const r = interp.run(b.code);
  if (r.error) {
    const loc = r.error.span ? b.code.slice(0, r.error.span.start).split('\n').length - 1 : 0;
    fail(`${b.file}:${b.line + loc}: ${r.error.message}`);
  }
  chain = chain ? `${chain}\n\n${b.code}` : b.code;
  const ctx = { dir, rel, prefix: `${job}-${n}`, images: 0 };
  const noLink = b.options.includes('sem link');
  const url = noLink ? '' : link(chain);
  const out = ['% gerado por tarski-latex — não edite; rode o script de novo',
    url ? `\\begin{tarskibox}[${qrHeight(url)}]{${url}}` : '\\begin{tarskibox}{}', '\\begin{TarskiCodigo}', b.code, '\\end{TarskiCodigo}'];
  if (!b.options.includes('sem saída') && r.outputs.length) {
    out.push('\\tcbline');
    for (const o of r.outputs) {
      // textos de várias linhas (provas, mundos) aparecem abreviados: prova("…")
      const src = o.source.replace(/"[^"]*\n[^"]*"/g, '"…"').replace(/\s*\n\s*/g, ' ');
      out.push(`\\tarskiconsulta{${tex(src)}}`);
      out.push(render(present(o.value), ctx));
      queries++;
    }
  }
  out.push('\\end{tarskibox}', '');
  writeFileSync(join(dir, `${job}-${n}.tex`), out.join('\n'));
});
console.log(`${blocks.length} blocos, ${queries} consultas → ${dir}`);
