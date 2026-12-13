#!/usr/bin/env bash
# shrink.sh <module dir> <out prefix>: readable step file and all mechanical shrinking stages, with sizes.
#   <out>.step.lean   concatenation (make_h1_min.py step: comments, blank lines, #print, example removed)
#   <out>.nm0.lean    minify_names.py  (alpha-renaming of names that are no constant component of Mathlib)
#   <out>.ws.lean     minify_ws.py     (spaces; MUST come after the renaming, new names can form tokens)
#   <out>.ind.lean    minify_indent.py (indentation steps -> 1 column)
#   <out>.mg.lean     minify_extra.py merge (consecutive modules of one namespace share one scope)
#   <out>.min.lean    minify_extra.py alias,ascii,lemma (Mathlib aliases, ASCII operators, lemma)
# Then compile <out>.min.lean (min/cc.sh); for each failing command use the .mg version:
#   python3 scripts/revert_decls.py <out>.mg.lean <out>.min.lean <out>.min.lean.log <out>.fix.lean
# The alias stage reads min/alias_info.txt; regenerate it for new text with min/t/AliasInfo.lean (reads
# min/alias_cand.txt, see FINAL_PIPELINE.md) when golfing changed which Mathlib names are used often.
set -euo pipefail
K="$(cd "$(dirname "$0")/.." && pwd)"
SRC="$1"; OUT="$2"
python3 "$K/scripts/make_h1_min.py" step "$SRC" "$OUT.step.lean"
python3 "$K/scripts/minify_names.py" "$OUT.step.lean" "$OUT.nm0.lean"
python3 "$K/scripts/minify_ws.py" "$OUT.nm0.lean" "$OUT.ws.lean"
python3 "$K/scripts/minify_indent.py" "$OUT.ws.lean" "$OUT.ind.lean"
python3 "$K/scripts/minify_extra.py" "$OUT.ind.lean" "$OUT.mg.lean" merge
python3 "$K/scripts/minify_extra.py" "$OUT.mg.lean" "$OUT.min.lean" alias,ascii,lambda,lemma
for f in step nm0 ws ind mg min; do printf '%-5s %8d bytes\n' $f "$(wc -c < "$OUT.$f.lean")"; done
echo "cap 524288; margin $(( 524288 - $(wc -c < "$OUT.min.lean") ))"
