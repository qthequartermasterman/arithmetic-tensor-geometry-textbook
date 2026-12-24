"""Regression cases for registry validation and LaTeX draft notices."""

from pathlib import Path
from shutil import copyfile, which
from subprocess import run
import sys
from tempfile import TemporaryDirectory
import unittest


CHECK = Path(__file__).with_name("check-correspondence.py")
OBJECT = r"\atgentry{def:wire}{ATG.Wire}{object}{1.2.3}{}"
EXERCISE = r"\atgentry{ex:wire}{ATG.wire}{exercise}{1.2.1}{}"
SOLUTION = r"\atgentry{sol:wire}{ATG.wire}{solution}{2.1.1}{ex:wire}"
PENDING = r"\atgentry{def:pending}{ATG.TBD}{object}{1.2.4}{}"
GAP = r"\atggap{def:pending}{6}"


class RegistryTests(unittest.TestCase):
    def check(self, *records, release=False):
        with TemporaryDirectory() as directory:
            source = Path(directory) / "book.aux"
            target = Path(directory) / "names.txt"
            source.write_text("\n".join(records) + "\n", encoding="utf-8")
            command = [sys.executable, str(CHECK), str(source), str(target)]
            if release:
                command.append("--release")
            result = run(command, capture_output=True, text=True, check=False)
            names = target.read_text(encoding="utf-8").splitlines() if target.exists() else []
            return result, names

    def test_shared_declaration_and_renumbering(self):
        result, names = self.check(OBJECT, EXERCISE, SOLUTION, release=True)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(names, ["ATG.Wire", "ATG.wire"])
        result, moved_names = self.check(
            OBJECT.replace("1.2.3", "3.4.5"), EXERCISE, SOLUTION
        )
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(moved_names, names)

    def test_duplicate_identifier(self):
        result, _ = self.check(OBJECT, OBJECT)
        self.assertEqual(result.returncode, 1)
        self.assertIn("duplicate stable ID", result.stderr)

    def test_omitted_or_mislinked_solution(self):
        result, _ = self.check(OBJECT, EXERCISE)
        self.assertEqual(result.returncode, 1)
        self.assertIn("found 0", result.stderr)
        result, _ = self.check(OBJECT, EXERCISE, SOLUTION.replace("{ex:wire}", "{ex:other}"))
        self.assertEqual(result.returncode, 1)
        self.assertIn("reference to an exercise", result.stderr)

    def test_pending_only_allowed_in_draft(self):
        result, names = self.check(OBJECT, GAP, PENDING)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(names, ["ATG.Wire"])
        self.assertIn("issue #6", result.stdout)
        result, _ = self.check(OBJECT, GAP, PENDING, release=True)
        self.assertEqual(result.returncode, 1)
        self.assertIn("draft gap in release", result.stderr)

    def test_empty_or_malformed_registry(self):
        for records in [(), (OBJECT[:-1],)]:
            with self.subTest(records=records):
                result, _ = self.check(*records)
                self.assertEqual(result.returncode, 1)

    def test_pending_record_requires_tracking_issue(self):
        for gap in (r"\atggap{def:wire}{}", r"\atggap{}{0}"):
            with self.subTest(gap=gap):
                result, _ = self.check(OBJECT, gap)
                self.assertEqual(result.returncode, 1)
                self.assertIn("expected a positive draft issue number", result.stderr)


@unittest.skipUnless(which("tectonic"), "Tectonic is required for LaTeX integration")
class DraftNoticeTests(unittest.TestCase):
    def build(self, inside="", outside="", release=False, chapter=None):
        with TemporaryDirectory() as directory:
            root = Path(directory)
            copyfile(CHECK.resolve().parent.parent / "book/atg.sty", root / "atg.sty")
            source = "\n".join((
                r"\documentclass[11pt,oneside]{book}",
                r"\usepackage{atg}",
                r"\begin{document}",
                r"\begin{bookobject}",
                r"\objectidentity{def:wire}{ATG.Wire}",
                "A numbered object.",
                inside,
                r"\end{bookobject}",
                outside,
                r"\end{document}",
            ))
            (root / "book.tex").write_text(source, encoding="utf-8")
            if chapter is not None:
                (root / "chapter.tex").write_text(chapter, encoding="utf-8")
            latex = run(
                ["tectonic", "--keep-intermediates", "book.tex"],
                cwd=root, capture_output=True, text=True, check=False,
            )
            self.assertEqual(latex.returncode, 0, latex.stderr)
            command = [sys.executable, str(CHECK.resolve()), "book.aux", "names.txt"]
            if release:
                command.append("--release")
            result = run(command, cwd=root, capture_output=True, text=True, check=False)
            names = root / "names.txt"
            return result, names.read_text(encoding="utf-8") if names.exists() else None

    def test_notice_outside_numbered_object_blocks_release(self):
        result, names = self.build(outside=r"\draftgap{Missing source}{6}")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(names, "ATG.Wire\n")
        self.assertIn("Pending unattached draft notice", result.stdout)
        result, _ = self.build(outside=r"\draftgap{Missing source}{6}", release=True)
        self.assertEqual(result.returncode, 1)
        self.assertIn("unattached draft notice: draft gap in release", result.stderr)

    def test_grouped_notice_still_marks_its_object_pending(self):
        result, names = self.build(inside=r"{\draftgap{Missing proof}{6}}")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(names, "")
        self.assertIn("Pending def:wire", result.stdout)
        result, _ = self.build(inside=r"{\draftgap{Missing proof}{6}}", release=True)
        self.assertEqual(result.returncode, 1)
        self.assertIn("def:wire: draft gap in release", result.stderr)

    def test_included_chapter_records_are_checked(self):
        chapter = "\n".join((
            r"\begin{bookobject}",
            r"\objectidentity{def:included}{ATG.Included}",
            r"\end{bookobject}",
            r"\begin{bookobject}",
            r"\objectidentity{def:pending}{ATG.TBD}",
            r"\draftgap{Missing proof}{6}",
            r"\end{bookobject}",
        ))
        result, names = self.build(outside=r"\include{chapter}", chapter=chapter)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(names, "ATG.Included\nATG.Wire\n")
        self.assertIn("Pending def:pending", result.stdout)
        result, _ = self.build(
            outside=r"\include{chapter}", chapter=chapter, release=True
        )
        self.assertEqual(result.returncode, 1)
        self.assertIn("def:pending: draft gap in release", result.stderr)

    def test_empty_issue_is_rejected(self):
        for release in (False, True):
            with self.subTest(release=release):
                result, _ = self.build(inside=r"\draftgap{Missing proof}{}", release=release)
                self.assertEqual(result.returncode, 1)
                self.assertIn("expected a positive draft issue number", result.stderr)


if __name__ == "__main__":
    unittest.main()
