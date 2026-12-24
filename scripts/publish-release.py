#!/usr/bin/env python3
"""Check built release files and publish them as a GitHub release.

`notes` checks the files and prints the release notes. `publish` also requires
the tag to match the files and to be on main, and then creates the release.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile


VERSION = re.compile(r'(0|[1-9][0-9]*)\.(?:0|[1-9][0-9]*)\.(?:0|[1-9][0-9]*)')
REPOSITORY = Path(__file__).resolve().parent.parent


def load(files):
    """Read the manifest and check every file against it."""
    manifest = json.loads((files / 'manifest.json').read_text(encoding='utf-8'))
    version = manifest['version']
    match = VERSION.fullmatch(version)
    if not match:
        raise ValueError(f'invalid version in the manifest: {version!r}')
    expected = manifest['files_sha256']
    found = {path.name for path in files.iterdir()} - {'manifest.json'}
    if found != set(expected):
        raise ValueError('files differ from the manifest: '
                         + ', '.join(sorted(found ^ set(expected))))
    for name, digest in expected.items():
        if hashlib.sha256((files / name).read_bytes()).hexdigest() != digest:
            raise ValueError(f'checksum does not match the manifest: {name}')
    draft = match[1] == '0'
    outstanding = manifest['pending'] + manifest['incomplete_reviews']
    if not draft and outstanding:
        raise ValueError(f'version {version} cannot be published:\n' + bullets(outstanding))
    return manifest, draft


def bullets(items):
    return '\n'.join(f'- {item}' for item in items) or 'None.'


def notes(manifest, draft):
    """Write release notes that disclose what is unfinished."""
    if draft:
        opening = ('**This is a draft, not a publishable edition.** Its mathematics, proofs '
                   'and references can still change. The open items are listed below.')
    else:
        opening = 'This edition has no pending items, and all five reviews are recorded as complete.'
    packages = [f"{package['name']}: `{package.get('rev') or package.get('dir')}`"
                for package in manifest['lake_manifest'].get('packages', [])]
    return '\n\n'.join([
        opening,
        f"Built from commit {manifest['commit']}. The PDF and the LaTeX and Lean sources in "
        'the archive come from this commit.',
        '## Draft notices in the manuscript\n\n' + bullets(manifest['pending']),
        '## Incomplete reviews\n\n' + bullets(manifest['incomplete_reviews']),
        '## Checks that ran\n\n' + bullets(manifest['checks']),
        '## Dependencies\n\n' + bullets([
            f"Lean toolchain: `{manifest['lean_toolchain']}`",
            f"Tectonic: `{manifest['tectonic_version']}`",
            f"TeX bundle: {manifest['tex_bundle']['url']} "
            f"(content digest `{manifest['tex_bundle']['content_digest']}`)", *packages]),
    ]) + '\n'


def git(*args):
    return subprocess.check_output(['git', *args], cwd=REPOSITORY, text=True).strip()


def check_tag(tag, manifest):
    """The tag must name this version, point to the built commit and be on main."""
    if tag != 'v' + manifest['version']:
        raise ValueError(f"tag {tag} does not match version {manifest['version']}")
    commit = git('rev-parse', '--verify', '--end-of-options', f'refs/tags/{tag}^{{commit}}')
    if commit != manifest['commit']:
        raise ValueError(f"tag {tag} points to {commit}, but the files were built from "
                         f"{manifest['commit']}")
    on_main = subprocess.run(['git', 'merge-base', '--is-ancestor', commit, 'refs/remotes/origin/main'],
                             cwd=REPOSITORY, check=False)
    if on_main.returncode == 1:
        raise ValueError(f'tag {tag} is not on main')
    on_main.check_returncode()


def publish(tag, files, manifest, draft):
    version = manifest['version']
    # Build logs stay in the workflow artifact.
    assets = [str(files / name) for name in (
        f'atg-{version}.pdf', f'atg-{version}-source.tar', 'PENDING.txt', 'manifest.json')]
    with tempfile.TemporaryDirectory() as tmp:
        text = Path(tmp) / 'notes.md'
        text.write_text(notes(manifest, draft), encoding='utf-8')
        kind = ['--prerelease', '--latest=false'] if draft else []
        title = f"Arithmetic Tensor Geometry {version}" + (' (draft)' if draft else '')
        # --verify-tag: never create a tag. gh refuses to replace an existing release.
        subprocess.run(['gh', 'release', 'create', tag, *assets, '--verify-tag', '--title', title,
                        '--notes-file', str(text), *kind], cwd=REPOSITORY, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest='command', required=True)
    for name in ('notes', 'publish'):
        command = commands.add_parser(name)
        command.add_argument('files', type=Path, help='output directory of preview-release.py')
        if name == 'publish':
            command.add_argument('tag', help='existing tag, such as v0.1.0')
    args = parser.parse_args()
    files = args.files.resolve()
    manifest, draft = load(files)
    if args.command == 'notes':
        print(notes(manifest, draft), end='')
    else:
        check_tag(args.tag, manifest)
        publish(args.tag, files, manifest, draft)


if __name__ == '__main__':
    try:
        main()
    except (KeyError, ValueError, OSError, subprocess.CalledProcessError) as exc:
        print(f'Release refused: {exc}', file=sys.stderr)
        sys.exit(1)
