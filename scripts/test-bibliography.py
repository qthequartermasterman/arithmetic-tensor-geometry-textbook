"""Exercise final BibTeX diagnostics through the real Tectonic build."""
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path

import regression_logs

ROOT = Path(__file__).resolve().parent.parent


class BibliographyBuildTest(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        shutil.copytree(ROOT / "book", self.root / "book", ignore=shutil.ignore_patterns("build"))
        shutil.copytree(ROOT / "scripts", self.root / "scripts")
        regression_logs.clear(self.id())

    def build(self):
        result = subprocess.run(
            ["bash", "scripts/build-book.sh"], cwd=self.root,
            text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        )
        self.kept = regression_logs.keep(self.id(), self.root / "book/build", result.stdout)
        return result

    def test_logs_outlive_the_temporary_copy(self):
        result = self.build()
        self.doCleanups()
        self.assertFalse(self.root.exists())
        self.assertEqual((self.kept / "output.log").read_text(encoding="utf-8"), result.stdout)
        for name in ("main", "scaffold"):
            for extension in ("aux", "blg", "log"):
                self.assertTrue((self.kept / f"{name}.{extension}").stat().st_size)

    def test_clean_build_and_fixture_database(self):
        result = self.build()
        self.assertEqual(result.returncode, 0, result.stdout)
        for name in ("main", "scaffold"):
            log = (self.root / "book" / "build" / f"{name}.blg").read_text()
            self.assertNotIn("error message", log)
        self.assertIn("fixtures/references.bib", (self.root / "book/build/scaffold.blg").read_text())
        self.assertFalse(list((self.root / "book/build").glob("chapters/*.blg")))

    def test_duplicate_entry_fails_for_each_document(self):
        for document, bib, key in (
            ("main", "references.bib", "OpenAI2026Arithmetic"),
            ("scaffold", "fixtures/references.bib", "latex-guide"),
        ):
            with self.subTest(document=document):
                path = self.root / "book" / bib
                original = path.read_text()
                try:
                    path.write_text(original + f"\n@misc{{{key}, title={{duplicate}}}}\n")
                    result = self.build()
                    log = (self.root / "book/build" / f"{document}.blg").read_text()
                    self.assertNotEqual(result.returncode, 0, result.stdout)
                    self.assertIn("error message", log)
                    self.assertIn(f"bibliography errors in build/{document}.blg", result.stdout)
                finally:
                    path.write_text(original)

    def test_missing_citation_fails_for_each_document(self):
        for document, source in (
            ("main", "chapters/sharing-a-label.tex"),
            ("scaffold", "fixtures/scaffold.tex"),
        ):
            with self.subTest(document=document):
                path = self.root / "book" / source
                original = path.read_text()
                try:
                    path.write_text(original.replace("\\end{document}", "\\cite{missing-bib-entry}\n\\end{document}")
                                    if document == "scaffold" else original + "\n\\cite{missing-bib-entry}\n")
                    result = self.build()
                    self.assertNotEqual(result.returncode, 0, result.stdout)
                    log_path = self.root / "book/build" / f"{document}.blg"
                    self.assertTrue(log_path.exists(), result.stdout)
                    log = log_path.read_text()
                    self.assertIn("didn't find a database entry", log)
                    self.assertIn("Warning--I didn't find a database entry for \"missing-bib-entry\"", result.stdout)
                    self.assertIn(f"bibliography errors in build/{document}.blg", result.stdout)
                finally:
                    path.write_text(original)


if __name__ == "__main__":
    unittest.main()
