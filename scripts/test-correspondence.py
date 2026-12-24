"""Regression cases for the registry reader, independent of a TeX install."""

from pathlib import Path
from subprocess import run
import sys
from tempfile import TemporaryDirectory
import unittest


CHECK = Path(__file__).with_name("check-correspondence.py")
OBJECT = r"\atgentry{def:wire}{ATG.Wire}{object}{1.2.3}{}{}"
EXERCISE = r"\atgentry{ex:wire}{ATG.wire}{exercise}{1.2.1}{}{}"
SOLUTION = r"\atgentry{sol:wire}{ATG.wire}{solution}{2.1.1}{}{ex:wire}"
PENDING = r"\atgentry{def:pending}{ATG.TBD}{object}{1.2.4}{6}{}"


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
        result, names = self.check(OBJECT, PENDING)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(names, ["ATG.Wire"])
        self.assertIn("issue #6", result.stdout)
        result, _ = self.check(OBJECT, PENDING, release=True)
        self.assertEqual(result.returncode, 1)
        self.assertIn("draft gap in release", result.stderr)

    def test_empty_or_malformed_registry(self):
        for records in [(), (OBJECT[:-1],)]:
            with self.subTest(records=records):
                result, _ = self.check(*records)
                self.assertEqual(result.returncode, 1)


if __name__ == "__main__":
    unittest.main()
