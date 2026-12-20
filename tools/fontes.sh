#!/bin/sh
# Recorta a JuliaMono (SIL OFL 1.1) para os símbolos usados pelo Tarski.
# Requer pyftsubset (pip install fonttools brotli). Uso: tools/fontes.sh [pasta-da-juliamono]
set -e
SRC=${1:-/usr/share/texmf-dist/fonts/truetype/public/juliamono}
OUT=$(dirname "$0")/../web/fonts
UNICODES="U+0020-007E,U+00A0-00FF,U+0391-03C9,U+2000-206F,U+2070-209F,U+2100-214F,U+2190-21FF,\
U+2200-22FF,U+2300-23FF,U+2500-257F,U+25A0-25FF,U+2713-2717,U+27E8-27E9,U+1D4AB,U+1D539"
for w in Regular SemiBold; do
  pyftsubset "$SRC/JuliaMono-$w.ttf" --unicodes="$UNICODES" --flavor=woff2 \
    --layout-features='*' --output-file="$OUT/JuliaMono-$w.woff2"
done
ls -la "$OUT"
