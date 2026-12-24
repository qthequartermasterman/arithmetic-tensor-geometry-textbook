#!/usr/bin/env bash
# Install a fixed elan release on a GitHub Actions runner (x86-64 Linux).
# Elan then installs the toolchain that lean/lean-toolchain names.
set -euo pipefail
version=4.5.0
# From https://github.com/leanprover/elan/releases/tag/v4.5.0. Change both together.
sha256=797beeb1244d07a6887942f85b32b5c03339c5a69adbb24ffa6ca747eb6bd5e4

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
curl --fail --show-error --silent --location --retry 3 \
  "https://github.com/leanprover/elan/releases/download/v$version/elan-x86_64-unknown-linux-gnu.tar.gz" \
  --output "$work/elan.tar.gz"
printf '%s  %s\n' "$sha256" "$work/elan.tar.gz" | sha256sum --check
tar -xzf "$work/elan.tar.gz" -C "$work" elan-init
"$work/elan-init" -y --default-toolchain none --no-modify-path
"$HOME/.elan/bin/elan" --version | grep -F "elan $version "
printf '%s\n' "$HOME/.elan/bin" >> "$GITHUB_PATH"
