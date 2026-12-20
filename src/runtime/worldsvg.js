// Desenho de um mundo de Tarski em SVG (usado pela página e pelo gerador do livro).
const esc = (s) => String(s).replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;').replace(/"/g, '&quot;');

// Como tarski_world.js, com as cores dos slides.
const WORLD_FILL = { azul: '#3f6fd8', cinza: '#9a9aa0', rosa: '#e86fa6' };
export function worldSVG(w) {
  const cell = w.n <= 5 ? 56 : Math.max(32, Math.floor(300 / w.n));
  const pad = 22, board = w.n * cell, size = board + 2 * pad;
  const parts = [];
  parts.push(`<rect x="${pad}" y="${pad}" width="${board}" height="${board}" class="w-board"/>`);
  for (let i = 0; i <= w.n; i++) {
    const v = pad + i * cell;
    parts.push(`<line x1="${v}" y1="${pad}" x2="${v}" y2="${pad + board}" class="w-grid"/>`);
    parts.push(`<line x1="${pad}" y1="${v}" x2="${pad + board}" y2="${v}" class="w-grid"/>`);
  }
  parts.push(`<rect x="${pad}" y="${pad}" width="${board}" height="${board}" class="w-frame"/>`);
  for (let i = 1; i <= w.n; i++) {
    parts.push(`<text x="${pad + (i - 0.5) * cell}" y="${pad + board + 15}" class="w-coord">${i}</text>`);
    parts.push(`<text x="${pad - 9}" y="${pad + (w.n - i + 0.5) * cell + 4}" class="w-coord">${i}</text>`);
  }
  const r = cell * 0.27;
  for (const o of w.objects) {
    const cx = pad + (o.x - 0.5) * cell, cy = pad + (w.n - o.y + 0.5) * cell - 4;
    const fill = WORLD_FILL[o.cor] ?? '#888';
    let shape;
    if (o.forma === 'tri') {
      shape = `<polygon points="${cx},${cy - r * 1.1} ${cx - r * 1.1},${cy + r * 0.9} ${cx + r * 1.1},${cy + r * 0.9}" fill="${fill}" class="w-shape"/>`;
    } else if (o.forma === 'quad') {
      shape = `<rect x="${cx - r}" y="${cy - r}" width="${2 * r}" height="${2 * r}" fill="${fill}" class="w-shape"/>`;
    } else {
      shape = `<circle cx="${cx}" cy="${cy}" r="${r}" fill="${fill}" class="w-shape"/>`;
    }
    parts.push(`<g><title>${esc(o.name)}: ${o.forma} ${o.cor} (${o.x}, ${o.y})</title>${shape}<text x="${cx}" y="${cy + r + 13}" class="w-name">${esc(o.name)}</text></g>`);
  }
  return `<svg class="world" width="${size}" height="${size + 6}" viewBox="0 0 ${size} ${size + 6}" role="img" aria-label="Mundo de Tarski ${w.n}×${w.n}">${parts.join('')}</svg>`;
}
