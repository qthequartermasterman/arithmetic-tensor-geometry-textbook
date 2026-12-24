#!/usr/bin/env bash
# Build the manuscript and the infrastructure fixture, then check both.
set -euo pipefail
root=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
bundle_url=https://relay.fullyjustified.net/default_bundle_v33.tar
# Recorded alongside the bundle URL in the release manifest.
bundle_redirect_target=https://data1.fullyjustified.net/tlextras-2022.0r0.tar
cd "$root/book"
mkdir -p build
# A clean output directory prevents stale auxiliary files masking errors.
rm -f build/{main,scaffold}.{aux,bbl,blg,log,out,pdf,toc} build/{main,scaffold}-names{,-sources}.t{xt,sv}
rm -f build/lean-names.txt build/lean-names-sources.tsv
# Remove auxiliary files from earlier builds that used chapter-level \include.
rm -rf build/chapters

# Build one document and run every check on it before failing: the registry
# check locates duplicate IDs that LaTeX reports only as multiply defined labels.
build() {
  local source=$1 name extension status=0
  name=$(basename "$source" .tex)
  tectonic --bundle "$bundle_url" -Z search-path=. \
    --keep-intermediates --keep-logs --outdir build "$source"
  # Draft notices come first so that the reasons for a failure end the output.
  echo "Draft gaps reported in $name.log:"
  grep -F 'DRAFT PENDING:' "build/$name.log" || true
  python3 "$root/scripts/check-correspondence.py" "build/$name.aux" "build/$name-names.txt" || status=1
  # Tectonic can exit successfully without writing everything the checks read.
  # Outputs of earlier builds were removed above, so these are current.
  for extension in aux blg log pdf; do
    if [[ ! -s build/$name.$extension ]]; then
      echo "Build of $source failed: missing or empty output build/$name.$extension." >&2
      status=1
    fi
  done
  if grep -Ei 'LaTeX Warning: (There were undefined references|Reference .* undefined|Citation .* undefined|There were multiply-defined labels|Label .* multiply defined)|Package .* Warning:.*(undefined references|undefined citations)|undefined citations' "build/$name.log"; then
    echo "Build of $source failed: resolve the references, citations or duplicate labels above." >&2
    status=1
  fi
  # TeX drops a character that the font lacks and carries on. Tectonic's own
  # warning above gives the file and line; the log names the character and font.
  if grep -aE '^(! )?Missing character:' "build/$name.log"; then
    echo "Build of $source failed: the characters above are missing from the PDF. Tectonic's warnings give their source lines." >&2
    status=1
  fi
  # BibTeX reports lost fields as warnings, and Tectonic ignores its errors.
  # Print the whole log: it gives the entry or the line of the .bib file.
  if grep -Eq '^Warning--|^\(There (was|were) [0-9]+ error messages?\)' "build/$name.blg"; then
    cat "build/$name.blg" >&2
    echo "Build of $source failed: bibliography errors in build/$name.blg." >&2
    status=1
  fi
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
