#!/usr/bin/env python3
"""Regression cases for Lean files and names that the audit could silently skip."""

from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]


def run(*command, cwd):
    return subprocess.run([str(part) for part in command], cwd=cwd, text=True, timeout=120,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT, check=False)


class TemporaryProject(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory(prefix="atg-lean-scope-test-")
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name).resolve()

    def write(self, name, contents=""):
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(contents, encoding="utf-8")
        return path

    def assert_fails(self, result, message):
        self.assertNotEqual(result.returncode, 0, result.stdout)
        self.assertIn(message, result.stdout)

    def assert_passes(self, result, message):
        self.assertEqual(result.returncode, 0, result.stdout)
        self.assertIn(message, result.stdout)


class ScopeTests(TemporaryProject):
    def setUp(self):
        super().setUp()
        self.write("scripts/check-lean-scope.py",
                   (ROOT / "scripts/check-lean-scope.py").read_text(encoding="utf-8"))
        self.write(".gitignore", ".lake/\n")
        for name in ("lean/ATG.lean", "lean/ATG/Exercises/Unimported.lean", "lean/Audit.lean",
                     "lean/lakefile.lean", "tests/review-fixture/ReviewFixture.lean",
                     "lean/.lake/packages/dependency/Dependency.lean"):
            self.write(name)
        subprocess.run(["git", "init", "--quiet"], cwd=self.root, check=True)

    def check(self):
        return run(sys.executable, "scripts/check-lean-scope.py", cwd=self.root)

    def test_modules_exemptions_and_ignored_dependencies_pass(self):
        self.assert_passes(self.check(), "Found 2 companion modules")

    def test_stray_solution_fails_before_and_after_staging(self):
        for name in ("lean/Solutions/Chapter.lean", "book/solutions/Chapter.lean",
                     "lean/ATGSolutions.lean"):
            with self.subTest(name=name):
                path = self.write(name)
                self.assert_fails(self.check(), f"{name}: outside lean/ATG/")
                subprocess.run(["git", "add", name], cwd=self.root, check=True)
                self.assert_fails(self.check(), f"{name}: outside lean/ATG/")
                path.unlink()
                self.assert_passes(self.check(), "no stray Lean files")

    def test_linked_module_fails(self):
        (self.root / "lean/ATG/Linked.lean").symlink_to("Exercises/Unimported.lean")
        self.assert_fails(self.check(), "lean/ATG/Linked.lean: symbolic link")

    def test_linked_exempt_file_fails(self):
        # An empty stand-in for Audit.lean would remove the command that audits.
        self.write("empty.txt")
        for name in ("lean/Audit.lean", "lean/lakefile.lean",
                     "tests/review-fixture/ReviewFixture.lean"):
            with self.subTest(name=name):
                path = self.root / name
                path.unlink()
                path.symlink_to(self.root / "empty.txt")
                self.assert_fails(self.check(), f"{name}: symbolic link")
                path.unlink()
                self.write(name)
                self.assert_passes(self.check(), "no stray Lean files")

    def test_linked_directory_fails_before_and_after_staging(self):
        # Git ignores the target, so only the link itself can reveal the proofs.
        self.write("lean/.lake/hidden/Proof.lean")
        (self.root / "lean/ATG/Skipped").symlink_to("../.lake/hidden", target_is_directory=True)
        self.assert_fails(self.check(), "lean/ATG/Skipped: symbolic link")
        subprocess.run(["git", "add", "lean/ATG/Skipped"], cwd=self.root, check=True)
        self.assert_fails(self.check(), "lean/ATG/Skipped: symbolic link")

    def test_link_outside_the_library_to_unchecked_files_fails(self):
        self.write("lean/.lake/hidden/Proof.lean")
        (self.root / "book").mkdir()
        for name, target in (("ignored", "../lean/.lake/hidden"), ("dangling", "../missing")):
            with self.subTest(name=name):
                (self.root / "book" / name).symlink_to(target, target_is_directory=True)
                self.assert_fails(self.check(), f"book/{name}: symbolic link")

    def test_submodule_fails(self):
        other = self.root / "lean/.lake/other"
        self.write("lean/.lake/other/Proof.lean", "theorem hidden : False := sorry\n")
        for command in (["init", "--quiet"], ["add", "."],
                        ["-c", "user.name=test", "-c", "user.email=test@example.com",
                         "commit", "--quiet", "--no-gpg-sign", "-m", "test"]):
            subprocess.run(["git", *command], cwd=other, check=True)
        for name in ("extra", "lean/ATG/Extra"):
            with self.subTest(name=name):
                subprocess.run(["git", "-c", "protocol.file.allow=always", "submodule", "--quiet",
                                "add", str(other), name], cwd=self.root, check=True)
                self.assert_fails(self.check(), f"{name}: Git submodule")
                # CI does not fetch submodules, so their directories are empty there.
                shutil.rmtree(self.root / name)
                self.assert_fails(self.check(), f"{name}: Git submodule")
                subprocess.run(["git", "rm", "--quiet", "--cached", name], cwd=self.root, check=True)
                self.assert_passes(self.check(), "no stray Lean files")

    def test_link_to_a_checked_directory_passes(self):
        # The review skills are linked this way. Git lists the target's own files.
        self.write(".agents/skills/review/SKILL.md")
        (self.root / "skills").symlink_to(".agents/skills", target_is_directory=True)
        self.assert_passes(self.check(), "Found 2 companion modules")

    def test_linked_library_directory_fails(self):
        (self.root / "lean/ATG").rename(self.root / "lean/.lake/ATG")
        (self.root / "lean/ATG").symlink_to(".lake/ATG", target_is_directory=True)
        self.assert_fails(self.check(), "lean/ATG: symbolic link")

    def test_other_files_in_the_library_are_ignored(self):
        self.write("lean/ATG/notes.md")
        self.assert_passes(self.check(), "Found 2 companion modules")


class AuditInputTests(TemporaryProject):
    def setUp(self):
        super().setUp()
        (self.root / "lean").mkdir()
        for name in ("check-axioms.sh", "Audit.lean", "lean-toolchain"):
            shutil.copy2(ROOT / "lean" / name, self.root / "lean" / name)
        # Keep the real target and globs. These fixtures do not need Mathlib.
        lakefile, count = re.subn(r'require mathlib from git\s+"[^"]+"\s*@\s*"[^"]+"\s*', "",
                                  (ROOT / "lean/lakefile.lean").read_text(encoding="utf-8"))
        self.assertEqual(count, 1, "could not remove the Mathlib dependency")
        self.write("lean/lakefile.lean", lakefile)
        self.write("lean/ATG.lean", "-- Imports no submodules.\n")
        (self.root / "lean/ATG").mkdir()

    def audit(self, *arguments):
        return run(self.root / "lean/check-axioms.sh", *arguments, cwd=self.root)

    def test_library_without_declarations_fails(self):
        self.assert_fails(self.audit(), "No ATG declarations to audit")

    def test_unusable_name_list_fails(self):
        # Without the check on the list, this valid module would let the audit pass.
        self.write("lean/ATG/Unimported.lean", "theorem ATG.done : True := trivial\n")
        directory = self.write("directory/names.txt", "ATG.done\n").parent
        for path in (self.write("empty.txt"), self.root / "missing.txt", directory):
            with self.subTest(path=path.name):
                self.assert_fails(self.audit(path), "Declaration list must be a nonempty file")

    def test_blank_name_list_fails(self):
        self.write("lean/ATG/Unimported.lean", "theorem ATG.done : True := trivial\n")
        for contents in ("\n", "  \n\t\n"):
            with self.subTest(contents=contents):
                self.assert_fails(self.audit(self.write("names.txt", contents)),
                                  "Invalid declaration name:")

    def test_pending_draft_entry_and_unimported_module_pass(self):
        self.write("lean/ATG/Unimported.lean", "theorem ATG.done : True := trivial\n")
        registry = self.write("book.aux", "\n".join((
            r"\atgentry{thm:done}{ATG.done}{object}{1.1.1}{}{a.tex:1}",
            r"\atgentry{thm:later}{ATG.later}{object}{1.1.2}{}{a.tex:5}",
            r"\atggap{thm:later}{41}{a.tex:6}",
        )) + "\n")
        names = self.root / "names.txt"
        result = run(sys.executable, ROOT / "scripts/check-correspondence.py", registry, names,
                     cwd=self.root)
        self.assert_passes(result, "Pending object thm:later (1.1.2) (issue #41)")
        result = self.audit(names)
        self.assert_passes(result, "Requested ATG.done:")
        self.assertNotIn("ATG.later", result.stdout)


if __name__ == "__main__":
    unittest.main()
