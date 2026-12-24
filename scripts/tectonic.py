#!/usr/bin/env python3
"""Run Tectonic with the pinned TeX bundle, then check which bundle it used.

Arguments are passed on to Tectonic. The address and the digest are in
tex-bundle.json. Tectonic reads the digest from the bundle's SHA256SUM file and
stores its cache under it, but it accepts a changed digest without a warning.
"""
import json
from pathlib import Path
import re
import subprocess
import sys

BUNDLE = json.loads(Path(__file__).with_name('tex-bundle.json').read_text(encoding='utf-8'))


def digest_record(cache, url):
    """The file in which Tectonic 0.17.0 records the digest of the bundle at url."""
    name = re.sub(r'[^A-Za-z0-9._-]', lambda match: f',{ord(match[0])},', url)
    return Path(cache) / 'hashes' / name


def bundle_problem(cache):
    """Say why the bundle recorded in Tectonic's cache is not the pinned one."""
    record = digest_record(cache, BUNDLE['url'])
    if not record.is_file():
        return f'Tectonic left no digest for the TeX bundle at {record}; use Tectonic 0.17.0'
    used = record.read_text(encoding='utf-8').strip()
    if used != BUNDLE['content_digest']:
        return (f"the TeX bundle at {BUNDLE['url']} has digest {used}, "
                f"but scripts/tex-bundle.json records {BUNDLE['content_digest']}")
    return None


def main(arguments):
    status = subprocess.run(['tectonic', '--bundle', BUNDLE['url'], *arguments], check=False).returncode
    if status:
        return status
    cache = subprocess.run(['tectonic', '-X', 'show', 'user-cache-dir'], check=True,
                           stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True).stdout.strip()
    problem = bundle_problem(cache)
    if problem:
        print(f'Build refused: {problem}.', file=sys.stderr)
        return 1
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
