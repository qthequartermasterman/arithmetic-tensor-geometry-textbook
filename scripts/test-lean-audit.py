#!/usr/bin/env python3
"""Exercise the real Lean audit against isolated, intentionally invalid projects."""

from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]


class LeanAuditRegression(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix="atg-lean-audit-test-")
        self.addCleanup(self.temp.cleanup)
        self.lean = Path(self.temp.name) / "lean"
        self.lean.mkdir()
        for name in ("check-axioms.sh", "Audit.lean", "lean-toolchain"):
            shutil.copy2(ROOT / "lean" / name, self.lean / name)
        # Preserve the production Lake target and globs. These core-only fixtures
        # do not need Mathlib, so remove only its pinned dependency declaration.
        lakefile = (ROOT / "lean" / "lakefile.lean").read_text()
        lakefile, count = re.subn(
            r'require mathlib from git\s+"[^"\n]+"\s*@\s*"[^"\n]+"\s*',
            "", lakefile, count=1,
        )
        if count != 1:
            raise RuntimeError("Could not isolate the production Mathlib dependency")
        (self.lean / "lakefile.lean").write_text(lakefile)
        (self.lean / "ATG").mkdir()
        (self.lean / "ATG.lean").write_text("-- Deliberately imports no ATG submodules.\n")
        (self.lean / "ATG" / "Control.lean").write_text(
            "theorem auditControl : True := trivial\n"
        )

    def audit(self, names=None):
        command = [str(self.lean / "check-axioms.sh")]
        if names is not None:
            names_file = self.lean / "names.txt"
            names_file.write_text(names)
            command.append(str(names_file))
        return subprocess.run(command, cwd=self.lean, text=True,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                              timeout=120, check=False)

    def hidden_module(self, contents):
        (self.lean / "ATG" / "Unimported.lean").write_text(contents)

    def assert_audit_failure(self, result, *messages):
        self.assertNotEqual(result.returncode, 0, result.stdout)
        for message in messages:
            self.assertIn(message, result.stdout)

    def test_clean_project_and_exact_name_succeed(self):
        result = self.audit("auditControl\n")
        self.assertEqual(result.returncode, 0, result.stdout)
        self.assertIn("Requested auditControl:", result.stdout)
        self.assertIn("0 forbidden axiom dependencies", result.stdout)

    def test_broken_proof_in_unimported_module_fails_build(self):
        self.hidden_module("theorem brokenProof : False := True.intro\n")
        result = self.audit()
        self.assert_audit_failure(result, "Unimported.lean", "Type mismatch")

    def test_missing_requested_declaration_fails(self):
        result = self.audit("ATG.DoesNotExist\n")
        self.assert_audit_failure(result, "Missing exact declaration: ATG.DoesNotExist")

    def test_transitive_forbidden_axiom_in_unimported_module_fails(self):
        self.hidden_module("axiom inventedFact : False\ntheorem reliesOnInvented : False := inventedFact\n")
        result = self.audit()
        self.assert_audit_failure(result, "reliesOnInvented depends on forbidden axiom inventedFact")

    def test_sorry_in_unimported_module_fails(self):
        self.hidden_module("theorem unfinishedProof : False := by sorry\n")
        result = self.audit()
        self.assert_audit_failure(result, "unfinishedProof depends on forbidden axiom sorryAx")


if __name__ == "__main__":
    unittest.main(verbosity=2)
