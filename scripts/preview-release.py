#!/usr/bin/env python3
"""Build a local draft preview from one committed Git tree."""
import argparse
from contextlib import suppress
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile


DRAFT_VERSION = re.compile(r'0\.(?:0|[1-9][0-9]*)\.(?:0|[1-9][0-9]*)')
NOTICE = 'DRAFT PENDING:'


def run(args, cwd, log=None):
    if log is None:
        return subprocess.check_output(args, cwd=cwd, text=True).strip()
    try:
        with log.open('w') as stream:
            subprocess.run(args, cwd=cwd, stdout=stream, stderr=subprocess.STDOUT, check=True)
    except subprocess.CalledProcessError:
        last_lines = log.read_text(errors='replace').splitlines()[-30:]
        print('\n'.join(last_lines), file=sys.stderr)
        raise


def validate_version(version):
    if not DRAFT_VERSION.fullmatch(version):
        raise ValueError(f'version must be a draft version 0.x.y without leading zeroes: {version!r}')


def ensure_new_output(output):
    # is_symlink also catches a dangling link, for which exists() is false.
    if output.exists() or output.is_symlink():
        raise ValueError(f'output already exists: {output}')


def publish(result, output):
    """Move a finished result into place without overwriting anything."""
    ensure_new_output(output)
    # mkdir fails if another process created the destination in the meantime.
    output.mkdir()
    try:
        os.replace(result, output)
    except OSError:
        with suppress(OSError):
            output.rmdir()
        raise


def create_archive(root, commit, prefix, archive):
    # Fix the settings that would otherwise let local Git config change the bytes.
    with archive.open('wb') as stream:
        subprocess.run(['git', '-c', 'tar.umask=0022', '-c', 'core.autocrlf=false',
                        '-c', 'core.eol=lf', '-c', f'core.attributesFile={os.devnull}',
                        'archive', '--format=tar', f'--prefix={prefix}/', commit],
                       cwd=root, stdout=stream, check=True)


def extract_archive(archive, stage):
    """Extract regular files and directories only, all inside stage."""
    with tarfile.open(archive) as tar:
        for member in tar.getmembers():
            path = PurePosixPath(member.name)
            if path.is_absolute() or '..' in path.parts or not (member.isfile() or member.isdir()):
                raise ValueError(f'unsupported archive entry: {member.name}')
        # Older patch releases of Python have no extraction filters.
        options = {'filter': 'data'} if hasattr(tarfile, 'data_filter') else {}
        tar.extractall(stage, **options)


def recover_gaps(log):
    """Return every draft notice in a LaTeX log, undoing TeX's line wrapping."""
    # TeX wraps long messages mid-word, possibly inside the marker itself.
    flattened = log.replace('\n', '')
    gaps = re.findall(NOTICE + r' .*?\(tracking issue: [0-9]+\)', flattened)
    if flattened.count(NOTICE) != len(gaps) or any(gap.count(NOTICE) != 1 for gap in gaps):
        raise ValueError('could not recover every draft notice from the LaTeX log')
    return gaps


def uses_mathlib(lake_manifest):
    return any(package.get('name') == 'mathlib' for package in lake_manifest.get('packages', []))


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def build(root, commit, version, requested_ref, tmp):
    """Build all artifacts under tmp and return the directory that holds them."""
    result = tmp / 'result'
    result.mkdir()
    prefix = f'atg-{version}-source'
    archive = result / f'{prefix}.tar'
    create_archive(root, commit, prefix, archive)
    extract_archive(archive, tmp / 'extracted')
    stage = tmp / 'extracted' / prefix

    manifest_path = stage / 'lean/lake-manifest.json'
    manifest_bytes = manifest_path.read_bytes()
    lake_manifest = json.loads(manifest_bytes)
    # Read before building: without this file, elan would silently use its default.
    lean_toolchain = (stage / 'lean/lean-toolchain').read_text().strip()
    checks = ['book build and correspondence registry']

    run(['bash', 'scripts/build-book.sh'], stage, result / 'book-build.log')
    if uses_mathlib(lake_manifest):
        print('Fetching the Mathlib build cache...', flush=True)
        run(['lake', 'exe', 'cache', 'get'], stage / 'lean', result / 'mathlib-cache.log')
    run(['sh', 'lean/check-axioms.sh', 'book/build/lean-names.txt'], stage, result / 'lean-audit.log')
    checks.append('Lean build and transitive axiom audit including manuscript names')
    if manifest_path.read_bytes() != manifest_bytes:
        raise ValueError('the build changed lean/lake-manifest.json; commit an up-to-date manifest')

    shutil.copyfile(stage / 'book/build/scaffold.pdf', result / f'atg-{version}.pdf')
    shutil.copyfile(stage / 'book/build/scaffold.log', result / 'latex.log')
    gaps = recover_gaps((stage / 'book/build/scaffold.log').read_text(errors='replace'))
    (result / 'PENDING.txt').write_text(
        'Draft preview: pending items block publication.\n\n'
        + ('\n'.join(gaps) if gaps else
           'No draft notices found in the build log; review remains required.') + '\n')
    metadata = {
        'status': 'local draft preview; not a publishable release',
        'version': version, 'commit': commit, 'requested_ref': requested_ref,
        'lean_toolchain': lean_toolchain,
        'lake_manifest': lake_manifest,
        'tectonic_version': run(['tectonic', '--version'], stage),
        'lean_version': run(['lake', 'env', 'lean', '--version'], stage / 'lean'),
        'tex_bundle': 'Tectonic default bundle; content digest not pinned or recorded',
        'source_archive_sha256': sha256(archive),
        'files_sha256': {path.name: sha256(path) for path in sorted(result.iterdir())},
        'checks': checks,
    }
    (result / 'manifest.json').write_text(json.dumps(metadata, indent=2) + '\n')
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('version', help='draft version 0.x.y')
    parser.add_argument('output', type=Path, help='new output directory')
    parser.add_argument('--ref', default='HEAD', help='committed Git ref (default: HEAD)')
    args = parser.parse_args()
    try:
        validate_version(args.version)
    except ValueError as error:
        parser.error(str(error))
    root = Path(__file__).resolve().parent.parent
    commit = run(['git', 'rev-parse', '--verify', '--end-of-options', args.ref + '^{commit}'], root)
    output = args.output.absolute()
    ensure_new_output(output)
    output.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix='.atg-preview-', dir=output.parent) as tmp:
        publish(build(root, commit, args.version, args.ref, Path(tmp)), output)
    print(f'Draft preview created: {output}')


if __name__ == '__main__':
    try:
        main()
    except (ValueError, OSError, tarfile.TarError, subprocess.CalledProcessError) as exc:
        print(f'Preview failed: {exc}', file=sys.stderr)
        sys.exit(1)
