#!/usr/bin/env python3
"""Exercise the real Lean audit against isolated, intentionally invalid projects."""

from pathlib import Path
import os
import re
import shutil
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]


class LeanAuditRegression(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.env = os.environ.copy()
        # Select the checked-in toolchain even when a temporary directory lies
        # outside an elan directory override. Verify it against production below.
        cls.env["ELAN_TOOLCHAIN"] = (ROOT / "lean" / "lean-toolchain").read_text().strip()
        cls.production_version = subprocess.run(
            ["lake", "env", "lean", "--version"], cwd=ROOT / "lean",
            text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
            timeout=120, check=True,
        ).stdout.strip()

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
        fixture_version = subprocess.run(
            ["lake", "env", "lean", "--version"], cwd=self.lean, env=self.env,
            text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
            timeout=120, check=True,
        ).stdout.strip()
        self.assertEqual(fixture_version, self.production_version,
                         "Fixture and production use different Lean toolchains")

    def audit(self, names=None):
        command = [str(self.lean / "check-axioms.sh")]
        if names is not None:
            names_file = self.lean / "names.txt"
            names_file.write_text(names)
            command.append(str(names_file))
        return subprocess.run(command, cwd=self.lean, text=True,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                              timeout=120, check=False, env=self.env)

    def hidden_module(self, contents):
        directory = self.lean / "ATG" / "Exercises"
        directory.mkdir(exist_ok=True)
        (directory / "Solutions.lean").write_text(contents)

    def assert_audit_failure(self, result, *messages):
        self.assertNotEqual(result.returncode, 0, result.stdout)
        for message in messages:
            self.assertIn(message, result.stdout)

    def test_clean_project_and_exact_name_succeed(self):
        result = self.audit("auditControl\n")
        self.assertEqual(result.returncode, 0, result.stdout)
        self.assertIn("Requested auditControl:", result.stdout)
        self.assertIn("0 forbidden axiom dependencies", result.stdout)

    def list_declarations(self):
        output = self.lean / "names.tsv"
        output.unlink(missing_ok=True)
        result = subprocess.run(
            [sys.executable, str(ROOT / "scripts/lean-declarations.py"), str(self.lean), str(output)],
            env=self.env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
            timeout=120, check=False)
        return result, output.read_text().splitlines() if output.exists() else None

    def test_declarations_are_listed_as_written(self):
        self.hidden_module(
            "/-- theorem inAComment : False -/\nstructure Wire where\n  size : Nat\n"
            "namespace ATG\nprivate theorem secret : True := trivial\n"
            "theorem _root_.outside : True := trivial\n"
            "def length : Nat → Nat\n  | 0 => 0\n  | n + 1 => length n\nend ATG\n")
        result, lines = self.list_declarations()
        self.assertEqual(result.returncode, 0, result.stdout)
        self.assertEqual([line for line in lines if line.startswith("module")],
                         ["module\tATG", "module\tATG.Control", "module\tATG.Exercises.Solutions"])
        self.assertEqual({line.split("\t")[1] for line in lines if line.startswith("declaration")},
                         {"auditControl", "Wire", "Wire.mk", "Wire.size", "outside", "ATG.length"})

    def test_broken_companion_is_not_listed(self):
        self.hidden_module("theorem brokenProof : False := True.intro\n")
        result, lines = self.list_declarations()
        self.assertEqual((result.returncode, lines), (1, None))
        self.assertIn("lake build failed", result.stdout)

    def test_broken_proof_in_unimported_module_fails_build(self):
        self.hidden_module("theorem brokenProof : False := True.intro\n")
        result = self.audit()
        self.assert_audit_failure(result, "Exercises/Solutions.lean", "Type mismatch")

    def test_missing_requested_declaration_fails(self):
        result = self.audit("ATG.DoesNotExist\n")
        self.assert_audit_failure(result, "Missing exact declaration: ATG.DoesNotExist")

    def test_transitive_forbidden_axiom_in_unimported_module_fails(self):
        # The intermediate theorem makes the dependency indirect, so an audit that
        # looks only at constants used directly by each proof would miss it.
        self.hidden_module(
            "axiom inventedFact : False\n"
            "theorem intermediateStep : False := inventedFact\n"
            "theorem reliesOnInvented : False := intermediateStep\n"
        )
        result = self.audit()
        self.assert_audit_failure(result, "reliesOnInvented depends on forbidden axiom inventedFact")

    def test_requested_external_declaration_with_forbidden_axiom_fails(self):
        (self.lean / "External.lean").write_text(
            "namespace External\naxiom forbidden : False\n"
            "theorem intermediate : False := forbidden\n"
            "theorem bad : False := intermediate\nend External\n"
        )
        output = self.lean / ".lake" / "build" / "lib" / "lean" / "External.olean"
        output.parent.mkdir(parents=True, exist_ok=True)
        subprocess.run(
            ["lake", "env", "lean", "-o", str(output), "External.lean"],
            cwd=self.lean, env=self.env, text=True, stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT, timeout=120, check=True,
        )
        (self.lean / "ATG.lean").write_text("import External\n")
        # The package-wide audit deliberately covers only ATG modules. The
        # external dependency is rejected only when explicitly requested.
        control = self.audit()
        self.assertEqual(control.returncode, 0, control.stdout)
        result = self.audit("External.bad\n")
        self.assert_audit_failure(
            result, "External.bad depends on forbidden axiom External.forbidden"
        )

    def test_sorry_in_unimported_module_fails(self):
        self.hidden_module("theorem unfinishedProof : False := by sorry\n")
        result = self.audit()
        self.assert_audit_failure(result, "unfinishedProof depends on forbidden axiom sorryAx")

    def test_sorry_without_a_declaration_fails_even_when_cached(self):
        for contents, message in (
            ("example : False := by sorry\n", "Solutions.lean:1:0: declaration uses `sorry`"),
            ("example : False := by admit\n", "Solutions.lean:1:0: declaration uses `sorry`"),
            ("set_option warn.sorry false in\nexample : False := by sorry\n",
             "Solutions.lean:1:set_option warn.sorry false in"),
            ("#guard_msgs (drop warning) in\nexample : False := by sorry\n",
             "Solutions.lean:2:example : False := by sorry"),
            ("#guard_msgs (drop warning) in\nexample : False := sorryAx _ false\n",
             "Solutions.lean:2:example : False := sorryAx _ false"),
        ):
            with self.subTest(contents=contents):
                self.hidden_module(contents)
                # The second run finds the module already built.
                for _ in range(2):
                    self.assert_audit_failure(self.audit(), message, "must not use sorry")

    def test_proved_example_and_other_warnings_pass(self):
        self.hidden_module("example (unused : Nat) : True := by trivial\n")
        for _ in range(2):
            result = self.audit()
            self.assertEqual(result.returncode, 0, result.stdout)
            self.assertIn("linter.unusedVariables", result.stdout)

    def test_longer_names_and_other_files_may_contain_sorry(self):
        self.hidden_module("theorem sorryFree : True := trivial\ntheorem not_sorry : True := trivial\n")
        (self.lean / "ATG" / "notes.md").write_text("No proof here uses sorry.\n")
        result = self.audit()
        self.assertEqual(result.returncode, 0, result.stdout)

    def test_whole_word_in_a_lean_comment_fails(self):
        (self.lean / "ATG.lean").write_text("-- sorry\n")
        self.assert_audit_failure(self.audit(), "ATG.lean:1:-- sorry", "must not use sorry")


if __name__ == "__main__":
    unittest.main(verbosity=2)
