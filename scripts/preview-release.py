#!/usr/bin/env python3
"""Build release files from one committed Git tree, without publishing them.

By default only draft versions 0.x.y are accepted. With --release, version 1.0.0
and later are accepted too, but only with no pending item and complete reviews.
"""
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
PUBLISHABLE_VERSION = re.compile(r'[1-9][0-9]*\.(?:0|[1-9][0-9]*)\.(?:0|[1-9][0-9]*)')
NOTICE = 'DRAFT PENDING:'
# The first directory is the prefix that the source archive adds.
SKILL_LINK = re.compile(r'[^/]+/\.claude/skills/[^/]+')
REVIEWS = 'docs/release-reviews.json'
REVIEW_PASSES = ('review-exercises', 'review-lean-correspondence', 'review-mathematics',
                 'review-typesetting', 'review-undergraduate-accessibility')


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


def is_publishable(version):
    return PUBLISHABLE_VERSION.fullmatch(version) is not None


def validate_version(version, release=False):
    if DRAFT_VERSION.fullmatch(version) or (release and is_publishable(version)):
        return
    if release:
        raise ValueError(f'version must be X.Y.Z without leading zeroes: {version!r}')
    raise ValueError(f'version must be a draft version 0.x.y without leading zeroes: {version!r}')


def review_problems(record, trees):
    """Return what is missing from the review record, given the reviewed trees.

    Each pass names the Git trees of book/ and lean/ that it covered, so any
    later change to either directory makes the pass out of date.
    """
    if record is None:
        return [f'{name}: no review recorded in {REVIEWS}' for name in REVIEW_PASSES]
    try:
        record = json.loads(record)
    except ValueError as error:
        raise ValueError(f'{REVIEWS} is not valid JSON: {error}') from error
    if not isinstance(record, dict):
        raise ValueError(f'{REVIEWS} must be an object with one entry for each review pass')
    problems = []
    for name in REVIEW_PASSES:
        entry = record.get(name)
        if not isinstance(entry, dict):
            problems.append(f'{name}: no review recorded in {REVIEWS}')
            continue
        for field in ('reviewer', 'evidence'):
            if not isinstance(entry.get(field), str) or not entry[field].strip():
                problems.append(f'{name}: {field} is missing')
        findings = entry.get('open_findings')
        if type(findings) is not int or findings != 0:
            problems.append(f'{name}: open_findings must be 0, not {findings!r}')
        for directory, tree in trees.items():
            if entry.get(directory) != tree:
                problems.append(f'{name}: {directory}/ has changed since the recorded review')
    return problems


def read_reviews(root, commit):
    if not run(['git', 'ls-tree', '--name-only', commit, '--', REVIEWS], root):
        return None
    return run(['git', 'show', f'{commit}:{REVIEWS}'], root)


def refuse(version, problems):
    if problems:
        raise ValueError(f'version {version} cannot be published:\n'
                         + '\n'.join(f'- {problem}' for problem in problems))


def bullets(items, empty):
    return '\n'.join(f'- {item}' for item in items) if items else empty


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
    """Extract regular files and directories only, all inside stage.

    The links to the review skills are for coding agents, so they stay in the
    archive but are not extracted. Any other link is refused: leaving out a linked
    Lean module, for example, would skip its audit without an error.
    """
    with tarfile.open(archive) as tar:
        members = [member for member in tar.getmembers()
                   if not (member.issym() and SKILL_LINK.fullmatch(member.name))]
        for member in members:
            path = PurePosixPath(member.name)
            if path.is_absolute() or '..' in path.parts or not (member.isfile() or member.isdir()):
                raise ValueError(f'unsupported archive entry: {member.name}')
        # Older patch releases of Python have no extraction filters.
        options = {'filter': 'data'} if hasattr(tarfile, 'data_filter') else {}
        tar.extractall(stage, members=members, **options)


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


def tex_bundle_metadata(build_script):
    values = {}
    for name, value in re.findall(
            r'(?m)^(bundle_url|bundle_redirect_target)=(\S+)$', build_script.read_text()):
        if name in values:
            raise ValueError(f'{build_script} must define {name} exactly once')
        value = value.strip('"\'')
        if not value.startswith('https://'):
            raise ValueError(f'{build_script} {name} must be an HTTPS URL')
        values[name] = value
    missing = {'bundle_url', 'bundle_redirect_target'} - values.keys()
    if missing:
        raise ValueError(f'{build_script} is missing: {", ".join(sorted(missing))}')
    return {
        'tex_bundle_url': values['bundle_url'],
        'tex_bundle_redirect_target': values['bundle_redirect_target'],
    }


def build(root, commit, version, requested_ref, tmp):
    """Build all artifacts under tmp and return the directory that holds them."""
    publishable = is_publishable(version)
    trees = {name: run(['git', 'rev-parse', f'{commit}:{name}'], root) for name in ('book', 'lean')}
    reviews = review_problems(read_reviews(root, commit), trees)
    if publishable:
        refuse(version, reviews)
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
    gaps = recover_gaps((stage / 'book/build/main.log').read_text(errors='replace'))
    if publishable:
        refuse(version, gaps)
        # The fixture keeps its draft notices on purpose, so check only the manuscript.
        run([sys.executable, 'scripts/check-correspondence.py', 'book/build/main.aux',
             str(tmp / 'release-names.txt'), '--release'], stage, result / 'correspondence.log')
        checks.append('correspondence registry with no draft gaps')
    if uses_mathlib(lake_manifest):
        print('Fetching the Mathlib build cache...', flush=True)
        run(['lake', 'exe', 'cache', 'get'], stage / 'lean', result / 'mathlib-cache.log')
    run(['sh', 'lean/check-axioms.sh', 'book/build/lean-names.txt'], stage, result / 'lean-audit.log')
    checks.append('Lean build and transitive axiom audit including manuscript names')
    if manifest_path.read_bytes() != manifest_bytes:
        raise ValueError('the build changed lean/lake-manifest.json; commit an up-to-date manifest')

    shutil.copyfile(stage / 'book/build/main.pdf', result / f'atg-{version}.pdf')
    shutil.copyfile(stage / 'book/build/main.log', result / 'latex.log')
    (result / 'PENDING.txt').write_text(
        f'Gap report for version {version}, commit {commit}.\n'
        'Any item below blocks a publishable edition (1.0.0 and later).\n\n'
        'Draft notices in the manuscript:\n'
        + bullets(gaps, 'None found in the build log.')
        + '\n\nIncomplete reviews:\n' + bullets(reviews, 'None.') + '\n')
    metadata = {
        'status': 'publishable edition' if publishable else 'draft; not a publishable edition',
        'version': version, 'commit': commit, 'requested_ref': requested_ref,
        'lean_toolchain': lean_toolchain,
        'lake_manifest': lake_manifest,
        'tectonic_version': run(['tectonic', '--version'], stage),
        'lean_version': run(['lake', 'env', 'lean', '--version'], stage / 'lean'),
        **tex_bundle_metadata(stage / 'scripts/build-book.sh'),
        'source_archive_sha256': sha256(archive),
        'files_sha256': {path.name: sha256(path) for path in sorted(result.iterdir())},
        'checks': checks,
        'pending': gaps,
        'incomplete_reviews': reviews,
        'reviewed_trees': trees,
    }
    (result / 'manifest.json').write_text(json.dumps(metadata, indent=2) + '\n')
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('version', help='version, such as 0.1.0')
    parser.add_argument('output', type=Path, help='new output directory')
    parser.add_argument('--ref', default='HEAD', help='committed Git ref (default: HEAD)')
    parser.add_argument('--release', action='store_true',
                        help='also accept 1.0.0 and later, with no pending item and complete reviews')
    args = parser.parse_args()
    try:
        validate_version(args.version, args.release)
    except ValueError as error:
        parser.error(str(error))
    root = Path(__file__).resolve().parent.parent
    commit = run(['git', 'rev-parse', '--verify', '--end-of-options', args.ref + '^{commit}'], root)
    output = args.output.absolute()
    ensure_new_output(output)
    output.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix='.atg-preview-', dir=output.parent) as tmp:
        publish(build(root, commit, args.version, args.ref, Path(tmp)), output)
    print(f'Release files created, nothing published: {output}')


if __name__ == '__main__':
    try:
        main()
    except (ValueError, OSError, tarfile.TarError, subprocess.CalledProcessError) as exc:
        print(f'Preview failed: {exc}', file=sys.stderr)
        sys.exit(1)
