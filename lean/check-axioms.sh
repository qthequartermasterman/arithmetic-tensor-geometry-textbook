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
fi
cd "$(dirname "$0")"
lake build
file=$(mktemp "${TMPDIR:-/tmp}/atg-audit.XXXXXX.lean")
modules=$(mktemp "${TMPDIR:-/tmp}/atg-modules.XXXXXX")
trap 'rm -f "$file" "$modules"' EXIT HUP INT TERM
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
