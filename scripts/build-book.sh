#!/usr/bin/env bash
set -euo pipefail
root=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
cd "$root/book"
mkdir -p build
# A clean output directory prevents stale auxiliary files masking errors.
rm -f build/scaffold.{aux,bbl,blg,log,out,pdf,toc} build/lean-names.txt build/lean-names-sources.tsv
tectonic -Z search-path=. --keep-intermediates --keep-logs --outdir build fixtures/scaffold.tex
log=build/scaffold.log
# Run every check before failing: the registry check locates duplicate IDs that
# LaTeX reports only as multiply defined labels.
status=0
if grep -Ei 'LaTeX Warning: (There were undefined references|Reference .* undefined|Citation .* undefined|There were multiply-defined labels|Label .* multiply defined)|Package .* Warning:.*(undefined references|undefined citations)|undefined citations' "$log"; then
  echo 'Book build failed: resolve the references, citations or duplicate labels above.' >&2
  status=1
fi
if [[ -f build/scaffold.blg ]] && grep -Ei "(Warning--I didn't find a database entry|I couldn't open database file|error message)" build/scaffold.blg; then
  echo 'Book build failed: resolve the bibliography diagnostics above.' >&2
  status=1
fi
echo 'Draft gaps reported in the log:'
grep -F 'DRAFT PENDING:' "$log" || true
python3 "$root/scripts/check-correspondence.py" build/scaffold.aux build/lean-names.txt || status=1
if (( status )); then
  exit "$status"
fi
echo "Built $root/book/build/scaffold.pdf"
