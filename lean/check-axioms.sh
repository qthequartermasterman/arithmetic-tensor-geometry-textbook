#!/bin/sh
# Build and audit every source module, including those not imported by ATG.lean.
set -eu
if [ "$#" -gt 1 ]; then
  echo "Usage: $0 [declarations-file]" >&2
  exit 2
fi
names_file=${1:-}
if [ -n "$names_file" ]; then
  names_file=$(cd "$(dirname "$names_file")" && pwd)/$(basename "$names_file")
  # The scaffold fixture always supplies names, even if every chapter is pending.
  if [ ! -f "$names_file" ] || [ ! -s "$names_file" ]; then
    echo "Declaration list must be a nonempty file: $names_file" >&2
    exit 2
  fi
fi
cd "$(dirname "$0")"
lake build
# BSD mktemp only randomizes trailing Xs, so put the .lean file in a directory.
work=$(mktemp -d "${TMPDIR:-/tmp}/atg-audit.XXXXXX")
trap 'rm -rf "$work"' EXIT HUP INT TERM
file=$work/Audit.lean
modules=$work/modules.txt
find ATG -type f -name '*.lean' -print | LC_ALL=C sort > "$modules"
printf 'import Lean\nimport ATG\n' > "$file"
while IFS= read -r path; do
  module=${path%.lean}
  module=$(printf '%s' "$module" | tr / .)
  printf 'import %s\n' "$module" >> "$file"
done < "$modules"
cat Audit.lean >> "$file"
if [ -n "$names_file" ]; then
  while IFS= read -r name || [ -n "$name" ]; do
    case "$name" in
      ''|*[!A-Za-z0-9_\.\']*) echo "Invalid declaration name: $name" >&2; exit 2 ;;
    esac
    printf '#audit_decl %s\n' "$name" >> "$file"
  done < "$names_file"
fi
lake env lean "$file"
# An example leaves no declaration to audit, so look for sorry directly. Lake
# repeats the warnings of modules it has already built. The text search finds a
# sorry whose warning is turned off. It matches whole words in Lean files only.
lake build > "$work/build.log" 2>&1
if grep -F 'declaration uses `sorry`' "$work/build.log" || grep -rnwE --include='*.lean' 'sorry|sorryAx' ATG.lean ATG; then
  echo "The companion must not use sorry, or mention it in a comment." >&2
  exit 1
fi
