#!/usr/bin/env bash
# Build the manuscript and the infrastructure fixture, then check both.
set -euo pipefail
root=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
cd "$root/book"
mkdir -p build
# A clean output directory prevents stale auxiliary files masking errors.
rm -f build/{main,scaffold}.{aux,bbl,blg,log,out,pdf,toc} build/{main,scaffold}-names{,-sources}.t{xt,sv}
rm -f build/lean-names.txt build/lean-names-sources.tsv

# Build one document and run every check on it before failing: the registry
# check locates duplicate IDs that LaTeX reports only as multiply defined labels.
build() {
  local source=$1 name status=0
  name=$(basename "$source" .tex)
  tectonic -Z search-path=. --keep-intermediates --keep-logs --outdir build "$source"
  if grep -Ei 'LaTeX Warning: (There were undefined references|Reference .* undefined|Citation .* undefined|There were multiply-defined labels|Label .* multiply defined)|Package .* Warning:.*(undefined references|undefined citations)|undefined citations' "build/$name.log"; then
    echo "Build of $source failed: resolve the references, citations or duplicate labels above." >&2
    status=1
  fi
  if [[ -f build/$name.blg ]] && grep -Ei "(Warning--I didn't find a database entry|I couldn't open database file|error message)" "build/$name.blg"; then
    echo "Build of $source failed: resolve the bibliography diagnostics above." >&2
    status=1
  fi
  echo "Draft gaps reported in $name.log:"
  grep -F 'DRAFT PENDING:' "build/$name.log" || true
  python3 "$root/scripts/check-correspondence.py" "build/$name.aux" "build/$name-names.txt" || status=1
  if (( status )); then
    exit "$status"
  fi
  echo "Built $root/book/build/$name.pdf"
}

build main.tex
build fixtures/scaffold.tex

# The Lean audit reads one list covering both documents.
sort -u build/main-names.txt build/scaffold-names.txt > build/lean-names.txt
{ cat build/main-names-sources.tsv; tail -n +2 build/scaffold-names-sources.tsv; } > build/lean-names-sources.tsv
