"""Test what a release refuses, with stand-ins for Tectonic, Lean and gh."""
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest


ROOT = Path(__file__).resolve().parent.parent
PASSES = ('review-exercises', 'review-lean-correspondence', 'review-mathematics',
          'review-typesetting', 'review-undergraduate-accessibility')
OBJECT = r'\atgentry{def:wire}{ATG.Wire}{object}{1.2.3}{}{a.tex:3}'
GAP = r'\atggap{def:wire}{6}{a.tex:4}'
NOTICE = 'DRAFT PENDING: Missing proof (tracking issue: 6)'
BUILD = r'''set -eu
bundle_url=https://relay.fullyjustified.net/default_bundle_v33.tar
bundle_redirect_target=https://data1.fullyjustified.net/tlextras-2022.0r0.tar
mkdir -p book/build
cp book/main.aux book/main.log book/build/
echo PDF > book/build/main.pdf
echo ATG.Wire > book/build/lean-names.txt
'''


class ReleaseCase(unittest.TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.tmp = Path(temp.name)
        self.root, self.output = self.tmp / 'repo', self.tmp / 'release'
        self.write('scripts/build-book.sh', BUILD)
        self.write('lean/check-axioms.sh', 'exit 0\n')
        self.write('lean/lean-toolchain', 'stub-toolchain\n')
        self.write('lean/lake-manifest.json', json.dumps(
            {'packages': [{'name': 'example', 'rev': 'abc123'}]}))
        self.write('book/main.aux', OBJECT + '\n')
        self.write('book/main.log', 'clean\n')
        for name in ('preview-release.py', 'publish-release.py', 'check-correspondence.py'):
            shutil.copyfile(ROOT / 'scripts' / name, self.root / 'scripts' / name)
        # The repository links to its review skills in the same way.
        (self.root / '.claude/skills').mkdir(parents=True)
        (self.root / '.claude/skills/review').symlink_to('../../scripts')
        (self.tmp / 'bin').mkdir()
        for name in ('tectonic', 'lake', 'gh'):
            tool = self.tmp / 'bin' / name
            tool.write_text('#!/bin/sh\necho stub version\n')
            tool.chmod(0o755)
        # Record the arguments and the notes, which gh would send to GitHub.
        (self.tmp / 'bin/gh').write_text(
            '#!/bin/sh\nprintf "%s\\n" "$@" > "$GH_RECORD"\n'
            'while [ "$1" != --notes-file ]; do shift; done\ncat "$2" > "$GH_RECORD.notes"\n')
        self.git('init', '--quiet')
        self.commit()

    def write(self, name, text):
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding='utf-8')

    def git(self, *args):
        return subprocess.check_output(
            ['git', '-c', 'user.name=Test', '-c', 'user.email=test@example.invalid',
             '-c', 'commit.gpgsign=false', '-c', 'tag.gpgsign=false', *args],
            cwd=self.root, text=True).strip()

    def commit(self):
        self.git('add', '.')
        self.git('commit', '--quiet', '--allow-empty', '--message=test')

    def record_reviews(self, **changes):
        """Commit a complete record for the current trees, with changes to one pass."""
        entry = {'reviewer': 'Reviewer', 'evidence': 'https://example.invalid/1', 'open_findings': 0,
                 'book': self.git('rev-parse', 'HEAD:book'), 'lean': self.git('rev-parse', 'HEAD:lean')}
        record = {name: dict(entry) for name in PASSES}
        record['review-mathematics'].update(changes)
        self.write('docs/release-reviews.json', json.dumps(record))
        self.commit()

    def call(self, script, *args):
        env = {**os.environ, 'PATH': f"{self.tmp / 'bin'}{os.pathsep}{os.environ['PATH']}",
               'GH_RECORD': str(self.tmp / 'gh')}
        return subprocess.run([sys.executable, str(self.root / 'scripts' / script), *map(str, args)],
                              env=env, capture_output=True, text=True, check=False)

    def build(self, version):
        return self.call('preview-release.py', version, self.output, '--release')

    def assert_built(self, version):
        result = self.build(version)
        self.assertEqual(result.returncode, 0, result.stderr)
        return json.loads((self.output / 'manifest.json').read_text())

    def assert_refused(self, version, message):
        result = self.build(version)
        self.assertEqual(result.returncode, 1, result.stderr)
        self.assertIn(message, result.stderr)
        self.assertFalse(self.output.exists())


class BuildTests(ReleaseCase):
    def test_complete_edition_is_accepted(self):
        self.record_reviews()
        manifest = self.assert_built('1.0.0')
        self.assertEqual((manifest['pending'], manifest['incomplete_reviews']), ([], []))

    def test_edition_refused_for_a_draft_notice(self):
        self.write('book/main.log', NOTICE + '\n')
        self.commit()
        self.record_reviews()
        for version in ('1.0.0', '1.2.3', '10.0.0'):
            with self.subTest(version=version):
                self.assert_refused(version, NOTICE)

    def test_edition_refused_for_a_gap_only_in_the_registry(self):
        self.write('book/main.aux', f'{OBJECT}\n{GAP}\n')
        self.commit()
        self.record_reviews()
        self.assert_refused('1.0.0', 'draft gap in release')

    def test_edition_refused_without_reviews(self):
        self.assert_refused('1.0.0', 'review-mathematics: no review recorded')

    def test_edition_refused_for_an_incomplete_review(self):
        for change, message in (
            ({'open_findings': 1}, 'open_findings must be 0'),
            ({'open_findings': None}, 'open_findings must be 0'),
            ({'open_findings': False}, 'open_findings must be 0'),
            ({'reviewer': ' '}, 'reviewer is missing'),
            ({'evidence': None}, 'evidence is missing'),
        ):
            with self.subTest(change=change):
                self.record_reviews(**change)
                self.assert_refused('1.0.0', 'review-mathematics: ' + message)

    def test_edition_refused_when_one_review_is_absent(self):
        self.record_reviews()
        path = self.root / 'docs/release-reviews.json'
        record = json.loads(path.read_text())
        del record['review-typesetting']
        path.write_text(json.dumps(record))
        self.commit()
        self.assert_refused('1.0.0', 'review-typesetting: no review recorded')

    def test_edition_refused_when_content_changed_after_review(self):
        for name in ('book/main.log', 'lean/lean-toolchain'):
            with self.subTest(name=name):
                self.record_reviews()
                self.write(name, 'changed\n')
                self.commit()
                self.assert_refused('1.0.0', name.split('/')[0] + '/ has changed since the recorded review')

    def test_edition_refused_for_an_invalid_record(self):
        for text in ('not json', '[]'):
            with self.subTest(text=text):
                self.write('docs/release-reviews.json', text)
                self.commit()
                self.assert_refused('1.0.0', 'docs/release-reviews.json')

    def test_linked_lean_module_is_refused(self):
        self.write('hidden.txt', 'theorem hidden : False := sorry\n')
        (self.root / 'lean/ATG').mkdir()
        (self.root / 'lean/ATG/Hidden.lean').symlink_to('../../hidden.txt')
        self.commit()
        self.record_reviews()
        for version in ('0.1.0', '1.0.0'):
            with self.subTest(version=version):
                self.assert_refused(version, 'lean/ATG/Hidden.lean')

    def test_failed_audit_or_book_build_is_refused(self):
        for script in ('lean/check-axioms.sh', 'scripts/build-book.sh'):
            original = (self.root / script).read_text()
            self.write(script, f"echo 'stub failure in {script}' >&2\nexit 1\n")
            self.commit()
            self.record_reviews()
            for version in ('0.1.0', '1.0.0'):
                with self.subTest(script=script, version=version):
                    self.assert_refused(version, f'stub failure in {script}')
            self.write(script, original)

    def test_draft_is_built_and_reports_its_gaps(self):
        self.write('book/main.log', NOTICE + '\n')
        self.commit()
        manifest = self.assert_built('0.1.0')
        self.assertEqual(manifest['pending'], [NOTICE])
        self.assertEqual(len(manifest['incomplete_reviews']), len(PASSES))
        report = (self.output / 'PENDING.txt').read_text()
        self.assertIn(NOTICE, report)
        self.assertIn('review-mathematics: no review recorded', report)

    def test_edition_needs_the_release_option(self):
        self.record_reviews()
        result = self.call('preview-release.py', '1.0.0', self.output)
        self.assertEqual(result.returncode, 2, result.stderr)

    def test_malformed_versions_are_refused(self):
        for version in ('1.0', 'v1.0.0', '1.0.0-rc1', '01.0.0', '1.00.0', '1.0.0\n'):
            with self.subTest(version=version):
                self.assertEqual(self.build(version).returncode, 2)

    def test_passes_match_the_review_skills(self):
        skills = {path.parent.name for path in (ROOT / '.agents/skills').glob('review-*/SKILL.md')}
        self.assertEqual(skills, set(PASSES))


class PublishTests(ReleaseCase):
    def tag(self, version, on_main=True, annotated=False):
        """Tag the current commit. origin/main contains it unless on_main is false."""
        self.git('tag', *(['--annotate', '--message=release'] if annotated else []), f'v{version}')
        self.git('update-ref', 'refs/remotes/origin/main', 'HEAD' if on_main else 'HEAD~1')

    def publish(self, tag):
        return self.call('publish-release.py', 'publish', self.output, tag)

    def assert_not_published(self, tag, message):
        result = self.publish(tag)
        self.assertEqual(result.returncode, 1, result.stderr)
        self.assertIn(message, result.stderr)
        self.assertFalse((self.tmp / 'gh').exists())

    def edit_manifest(self, **changes):
        path = self.output / 'manifest.json'
        path.write_text(json.dumps({**json.loads(path.read_text()), **changes}))

    def test_draft_is_a_prerelease_that_discloses_its_gaps(self):
        self.write('book/main.log', NOTICE + '\n')
        self.commit()
        self.assert_built('0.1.0')
        self.tag('0.1.0', annotated=True)
        # main can move on after the tag.
        self.commit()
        self.git('update-ref', 'refs/remotes/origin/main', 'HEAD')
        result = self.publish('v0.1.0')
        self.assertEqual(result.returncode, 0, result.stderr)
        sent = (self.tmp / 'gh').read_text().splitlines()
        self.assertEqual(sent[:3], ['release', 'create', 'v0.1.0'])
        for option in ('--prerelease', '--latest=false', '--verify-tag'):
            self.assertIn(option, sent)
        self.assertEqual([Path(item).name for item in sent[3:7]],
                         ['atg-0.1.0.pdf', 'atg-0.1.0-source.tar', 'PENDING.txt', 'manifest.json'])
        text = (self.tmp / 'gh.notes').read_text()
        for expected in ('This is a draft', NOTICE, 'review-mathematics: no review recorded',
                         'abc123', 'https://relay.fullyjustified.net/default_bundle_v33.tar',
                         'https://data1.fullyjustified.net/tlextras-2022.0r0.tar'):
            self.assertIn(expected, text)

    def test_complete_edition_is_a_full_release(self):
        self.record_reviews()
        self.assert_built('1.0.0')
        self.tag('1.0.0')
        self.assertEqual(self.publish('v1.0.0').returncode, 0)
        sent = (self.tmp / 'gh').read_text().splitlines()
        self.assertNotIn('--prerelease', sent)
        self.assertNotIn('This is a draft', (self.tmp / 'gh.notes').read_text())

    def test_tag_must_be_on_main(self):
        self.commit()
        self.assert_built('0.1.0')
        self.tag('0.1.0', on_main=False)
        self.assert_not_published('v0.1.0', 'tag v0.1.0 is not on main')

    def test_unknown_main_is_refused(self):
        self.assert_built('0.1.0')
        self.git('tag', 'v0.1.0')
        self.assert_not_published('v0.1.0', 'Release refused')

    def test_tag_must_match_the_files(self):
        self.assert_built('0.1.0')
        self.tag('0.1.0')
        self.git('tag', 'v0.2.0')
        self.assert_not_published('v0.2.0', 'does not match version 0.1.0')
        self.commit()
        self.git('tag', '--force', 'v0.1.0')
        self.assert_not_published('v0.1.0', 'but the files were built from')

    def test_missing_tag_is_refused(self):
        self.assert_built('0.1.0')
        self.assert_not_published('v0.1.0', 'Release refused')

    def test_changed_files_are_refused(self):
        self.assert_built('0.1.0')
        self.tag('0.1.0')
        (self.output / 'extra').write_text('extra')
        self.assert_not_published('v0.1.0', 'files differ from the manifest: extra')
        (self.output / 'extra').unlink()
        (self.output / 'atg-0.1.0.pdf').write_text('changed')
        self.assert_not_published('v0.1.0', 'checksum does not match the manifest: atg-0.1.0.pdf')

    def test_edition_with_outstanding_items_is_refused_again(self):
        self.record_reviews()
        self.assert_built('1.0.0')
        self.tag('1.0.0')
        for field in ('pending', 'incomplete_reviews'):
            with self.subTest(field=field):
                self.edit_manifest(**{'pending': [], 'incomplete_reviews': [], field: ['open item']})
                self.assert_not_published('v1.0.0', 'open item')


class WorkflowTests(unittest.TestCase):
    """Check the permissions by reading the workflow, without a YAML parser."""

    def setUp(self):
        text = (ROOT / '.github/workflows/release.yml').read_text()
        self.top, self.build, self.publish = re.split(r'^  (?:build|publish):\n', text, flags=re.MULTILINE)

    def test_only_publish_can_write(self):
        self.assertIn('\npermissions:\n  contents: read\n', self.top)
        self.assertNotRegex(self.top + self.build, r':\s*write')
        self.assertNotIn('GH_TOKEN', self.top + self.build)
        self.assertEqual(re.findall(r'(\S+): write', self.publish), ['contents'])

    def test_publish_needs_the_build_and_a_pushed_version_tag(self):
        self.assertIn('    needs: build\n', self.publish)
        self.assertIn("    if: github.event_name == 'push' && startsWith(github.ref, 'refs/tags/v')\n",
                      self.publish)
        self.assertRegex(self.top, r"\n  push:\n    branches: \[main\]\n    tags: \['v\*'\]\n")
        self.assertNotIn('pull_request_target', self.top)


if __name__ == '__main__':
    unittest.main()
