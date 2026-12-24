"""Fast tests for the draft preview script. They need neither Lean nor Tectonic."""

import importlib.util
import io
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
from tempfile import TemporaryDirectory
import unittest


SCRIPT = Path(__file__).with_name("preview-release.py")
SPEC = importlib.util.spec_from_file_location("preview_release", SCRIPT)
preview = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(preview)


class VersionTests(unittest.TestCase):
    def test_accepts_draft_versions(self):
        for version in ("0.0.0", "0.1.0", "0.12.34"):
            preview.validate_version(version)

    def test_rejects_other_versions(self):
        for version in ("1.0.0", "2.1.0", "0.1", "0.1.0.0", "v0.1.0", "0.01.0", "0.1.00",
                        "00.1.0", "0.1.0-rc1", "0.1.0\n", " 0.1.0", "0.-1.0", ""):
            with self.subTest(version=version), self.assertRaises(ValueError):
                preview.validate_version(version)

    def test_command_rejects_publishable_version_before_writing(self):
        with TemporaryDirectory() as directory:
            output = Path(directory) / "out"
            result = subprocess.run([sys.executable, str(SCRIPT), "1.0.0", str(output)],
                                    capture_output=True, text=True, check=False)
            self.assertEqual(result.returncode, 2, result.stderr)
            self.assertIn("0.x.y", result.stderr)
            self.assertFalse(output.exists())


class GapTests(unittest.TestCase):
    FIRST = "DRAFT PENDING: The declaration has not been created (tracking issue: 3)"
    SECOND = "DRAFT PENDING: No formal exercise exists (tracking issue: 14)"

    def test_recovers_notices_wrapped_at_every_position(self):
        for split in range(1, len(self.FIRST)):
            log = f"noise\n{self.FIRST[:split]}\n{self.FIRST[split:]}\n{self.SECOND}\nmore\n"
            with self.subTest(split=split):
                self.assertEqual(preview.recover_gaps(log), [self.FIRST, self.SECOND])

    def test_recovers_a_notice_wrapped_twice(self):
        log = "\n".join(self.FIRST[i:i + 20] for i in range(0, len(self.FIRST), 20))
        self.assertEqual(preview.recover_gaps(log), [self.FIRST])

    def test_log_without_notices(self):
        self.assertEqual(preview.recover_gaps("This is a log.\n"), [])

    def test_rejects_unterminated_notice(self):
        broken = "DRAFT PENDING: cut off"
        for log in (broken, f"{broken}\n{self.SECOND}\n", f"{self.FIRST}\n{broken}\n"):
            with self.subTest(log=log), self.assertRaises(ValueError):
                preview.recover_gaps(log)


class ArchiveTests(unittest.TestCase):
    def extract(self, directory, name, kind=tarfile.REGTYPE, mode=0o644, link=""):
        archive = Path(directory) / "source.tar"
        member = tarfile.TarInfo(name)
        member.type, member.mode, member.linkname = kind, mode, link
        with tarfile.open(archive, "w") as tar:
            tar.addfile(member, io.BytesIO())
        stage = Path(directory) / "stage"
        preview.extract_archive(archive, stage)
        return stage

    def test_keeps_executable_bit(self):
        with TemporaryDirectory() as directory:
            stage = self.extract(directory, "source/build.sh", mode=0o755)
            self.assertTrue((stage / "source/build.sh").stat().st_mode & 0o100)

    def test_leaves_out_links_to_review_skills(self):
        name = "source/.claude/skills/review"
        with TemporaryDirectory() as directory:
            stage = self.extract(directory, name, tarfile.SYMTYPE, link="target")
            self.assertFalse((stage / name).is_symlink())

    def test_rejects_unsafe_entries(self):
        cases = [("/absolute", tarfile.REGTYPE), ("../outside", tarfile.REGTYPE),
                 ("source/../../outside", tarfile.REGTYPE),
                 ("source/link", tarfile.SYMTYPE),
                 ("source/lean/ATG/Hidden.lean", tarfile.SYMTYPE),
                 ("source/lean/.claude/skills/link", tarfile.SYMTYPE),
                 ("source/.claude/skills/../../lean/link", tarfile.SYMTYPE),
                 ("source/hard", tarfile.LNKTYPE), ("source/pipe", tarfile.FIFOTYPE),
                 ("source/device", tarfile.CHRTYPE)]
        for name, kind in cases:
            with self.subTest(name=name), TemporaryDirectory() as directory:
                with self.assertRaises(ValueError):
                    self.extract(directory, name, kind, link="target")
                self.assertFalse((Path(directory) / "stage").exists())


class OutputTests(unittest.TestCase):
    def test_publishes_to_a_new_directory(self):
        with TemporaryDirectory() as directory:
            result, output = Path(directory) / "result", Path(directory) / "out"
            result.mkdir()
            (result / "file").write_text("new")
            preview.publish(result, output)
            self.assertEqual((output / "file").read_text(), "new")

    def test_refuses_to_overwrite(self):
        with TemporaryDirectory() as directory:
            root = Path(directory)
            result = root / "result"
            result.mkdir()
            (root / "file").write_text("keep")
            (root / "empty").mkdir()
            (root / "dangling").symlink_to(root / "missing")
            for name in ("file", "empty", "dangling"):
                with self.subTest(name=name):
                    with self.assertRaises(ValueError):
                        preview.publish(result, root / name)
                    self.assertTrue(result.is_dir())
            self.assertEqual((root / "file").read_text(), "keep")
            self.assertEqual(list((root / "empty").iterdir()), [])
            self.assertTrue((root / "dangling").is_symlink())


class BookBuildTests(unittest.TestCase):
    def test_failed_book_build_stops_the_preview(self):
        with TemporaryDirectory() as directory:
            root, output = Path(directory) / "repo", Path(directory) / "previews/out"
            (root / "scripts").mkdir(parents=True)
            (root / "lean").mkdir()
            (root / "book").mkdir()
            (root / "book/main.tex").write_text("stub\n")
            shutil.copyfile(SCRIPT, root / "scripts" / SCRIPT.name)
            (root / "scripts/build-book.sh").write_text("echo 'stub book failure' >&2\nexit 1\n")
            (root / "lean/check-axioms.sh").write_text("echo 'unexpected Lean audit' >&2\nexit 1\n")
            (root / "lean/lake-manifest.json").write_text('{"packages": []}\n')
            (root / "lean/lean-toolchain").write_text("stub\n")
            for args in (["init", "--quiet"], ["add", "."],
                         ["-c", "user.name=Test", "-c", "user.email=test@example.invalid",
                          "-c", "commit.gpgsign=false", "commit", "--quiet", "--message=test"]):
                subprocess.run(["git", *args], cwd=root, check=True)
            result = subprocess.run(
                [sys.executable, str(root / "scripts" / SCRIPT.name), "0.1.0", str(output)],
                capture_output=True, text=True, check=False)
            self.assertEqual(result.returncode, 1, result.stderr)
            self.assertIn("stub book failure", result.stderr)
            self.assertIn("Preview failed:", result.stderr)
            self.assertNotIn("unexpected Lean audit", result.stderr)
            # Neither a result nor a temporary directory is left behind.
            self.assertEqual(list(output.parent.iterdir()), [])


class MathlibTests(unittest.TestCase):
    def test_cache_is_fetched_only_for_mathlib(self):
        self.assertTrue(preview.uses_mathlib(
            {"packages": [{"name": "batteries"}, {"name": "mathlib"}]}))
        for manifest in ({}, {"packages": []}, {"packages": [{"name": "batteries"}]},
                         {"name": "mathlib", "packages": []}):
            with self.subTest(manifest=manifest):
                self.assertFalse(preview.uses_mathlib(manifest))


class BundleTests(unittest.TestCase):
    def test_metadata_reads_bundle_url_from_build_script(self):
        with TemporaryDirectory() as directory:
            build_script = Path(directory) / "build-book.sh"
            build_script.write_text(
                'bundle_url=https://example.invalid/v33.tar\n'
                'bundle_redirect_target=https://example.invalid/v33-resolved.tar\n')
            self.assertEqual(
                preview.tex_bundle_metadata(build_script),
                {
                    'tex_bundle_url': 'https://example.invalid/v33.tar',
                    'tex_bundle_redirect_target': 'https://example.invalid/v33-resolved.tar',
                })

    def test_bundle_metadata_rejects_missing_or_duplicate_assignment(self):
        with TemporaryDirectory() as directory:
            build_script = Path(directory) / "build-book.sh"
            for content in (
                    '',
                    'bundle_url=https://example.invalid/one.tar\n',
                    'bundle_url=https://example.invalid/one.tar\n'
                    'bundle_redirect_target=https://example.invalid/target.tar\n'
                    'bundle_url=https://example.invalid/two.tar\n'):
                with self.subTest(content=content):
                    build_script.write_text(content)
                    with self.assertRaises(ValueError):
                        preview.tex_bundle_metadata(build_script)


if __name__ == "__main__":
    unittest.main()
