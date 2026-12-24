#!/usr/bin/env python3
"""Regression cases for the gap report."""

import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
CHAPTER = r"""\begin{bookobject}[Wire]
\objectidentity{def:wire}{ATG.wire}
A wire.
\end{bookobject}
\begin{bookobject}
\objectidentity{thm:cut}{ATG.cut}
A cut bound.
\end{bookobject}
\begin{proof}
Count the wires.
\end{proof}
"""
FIXTURE = r"""\begin{bookobject}
\objectidentity{fixture:object}{ATG.Sample}
\draftgap{A permanent sample}{3}
\end{bookobject}
"""
NOTICE = "\\draftgap{A source is\nneeded}{14}\n"
# Issue 14 is open, 15 is closed and 16 is a pull request. Nothing else exists.
GH = """#!/bin/sh
case "$2" in
  */14) echo '{"title": "Pilot", "state": "open"}' ;;
  */15) echo '{"title": "Done", "state": "closed"}' ;;
  */16) echo '{"title": "Change", "state": "open", "pull_request": {}}' ;;
  */17) echo 'gh: Server Error (HTTP 500)' >&2; exit 1 ;;
  *) echo 'gh: Not Found (HTTP 404)' >&2; exit 1 ;;
esac
"""


def registry(text, source):
    """Write the records LaTeX would, for objects and notices in source order."""
    records, current = [], ""
    pattern = re.compile(r"\\objectidentity\{(.*?)\}\{(.*?)\}|\\draftgap\{[^}]*\}\{(\d+)\}|\\end\{bookobject\}")
    for match in pattern.finditer(text):
        place = f"{source}:{text.count(chr(10), 0, match.end()) + 1}"
        if match[1]:
            current = match[1]
            records.append(rf"\atgentry{{{current}}}{{{match[2]}}}{{object}}{{1.1.1}}{{}}{{{place}}}")
        elif match[3]:
            records.append(rf"\atggap{{{current}}}{{{match[3]}}}{{{place}}}")
        else:
            current = ""
    return "\n".join(records) + "\n"


class ReportTests(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory(prefix="atg-gap-report-test-")
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name).resolve()
        (self.root / "scripts").mkdir()
        for name in ("gap-report.py", "check-correspondence.py"):
            shutil.copy2(ROOT / "scripts" / name, self.root / "scripts" / name)
        self.write("bin/gh", GH).chmod(0o755)
        self.audit("ATG.wire", "ATG.cut")

    def write(self, name, contents):
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(contents, encoding="utf-8")
        return path

    def audit(self, *names):
        self.write("audit.txt", "".join(f"Requested {name}: [propext]\n" for name in names))

    def book(self, chapter, folder="", fixture=FIXTURE):
        self.write(f"{folder}book/chapters/one.tex", chapter)
        self.write(f"{folder}book/build/main.aux", registry(chapter, "chapters/one.tex"))
        self.write(f"{folder}book/fixtures/scaffold.tex", fixture)
        self.write(f"{folder}book/build/scaffold.aux", registry(fixture, "scaffold.tex"))

        if folder:
            self.write(f"{folder}built-commit.txt", "abc123\n")

    def page(self):
        return (self.root / "book/build/gap-report.md").read_text(encoding="utf-8")

    def report(self, *options, code=0):
        output = self.root / "book/build/gap-report.json"
        output.unlink(missing_ok=True)
        environment = {**os.environ, "PATH": f"{self.root / 'bin'}{os.pathsep}{os.environ['PATH']}"}
        result = subprocess.run(
            [sys.executable, "scripts/gap-report.py", "--audit", "audit.txt", *options],
            cwd=self.root, env=environment, text=True, stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT, check=False)
        self.assertEqual(result.returncode, code, result.stdout)
        self.output = result.stdout
        return json.loads(output.read_text(encoding="utf-8")) if output.exists() else None

    def test_added_gap_passes_as_a_draft_and_blocks_a_release(self):
        self.book(CHAPTER, "base/")
        self.book(NOTICE + CHAPTER)
        report = self.report("--base", "base", "--check-issues")
        gap, = report["manuscript"]["added"]
        self.assertEqual((gap["id"], gap["issue"], gap["reason"], gap["issue_title"]),
                         ("", 14, "A source is needed", "Pilot"))
        self.assertEqual(report["manuscript"]["resolved"], [])
        self.assertEqual(report["fixture"]["added"], [])
        self.assertEqual(len(report["fixture"]["pending"]), 1)
        self.assertIn("Gaps added in the manuscript",
                      (self.root / "book/build/gap-report.md").read_text(encoding="utf-8"))
        strict = subprocess.run(
            [sys.executable, "scripts/check-correspondence.py", "--release",
             "book/build/main.aux", "names.txt"],
            cwd=self.root, text=True, capture_output=True, check=False)
        self.assertEqual(strict.returncode, 1)
        self.assertIn("draft gap in release (issue #14)", strict.stderr)

    def test_moved_gap_is_unchanged_and_a_repeated_one_is_added(self):
        self.book(NOTICE + CHAPTER, "base/")
        self.book("New first line.\n" + NOTICE + CHAPTER)
        self.assertEqual(self.report("--base", "base")["manuscript"]["added"], [])
        self.book(NOTICE + CHAPTER + NOTICE)
        self.assertEqual(len(self.report("--base", "base")["manuscript"]["added"]), 1)

    def test_notices_on_one_line_keep_their_own_text(self):
        first, second = r"\draftgap{First}{14}", r"\draftgap{Second}{14}"
        self.book(first + second + "\n" + CHAPTER, "base/")
        for kept, gone in ((second, "First"), (first, "Second")):
            with self.subTest(gone=gone):
                self.book(kept + "\n" + CHAPTER)
                part = self.report("--base", "base")["manuscript"]
                self.assertEqual(part["added"], [])
                self.assertEqual([gap["reason"] for gap in part["resolved"]], [gone])

    def test_notice_text_is_read_as_tex(self):
        for source, reason in (
            (r"\draftgap {A space}{14}", "A space"),
            ("\\draftgap\n{A line break}{14}", "A line break"),
            (r"\draftgap{A set \{1\} and \} alone}{14}", r"A set \{1\} and \} alone"),
            (r"\draftgap{Nested {\em text}}{14}", r"Nested {\em text}"),
            (r"\draftgap{The real one, 5\% done}{14} % \draftgap{Commented}{99}",
             r"The real one, 5\% done"),
            ("\\draftgap{Split % } a comment\nin two}{14}", "Split in two"),
        ):
            with self.subTest(source=source):
                self.book(CHAPTER)
                self.write("book/chapters/one.tex", source + "\n" + CHAPTER)
                line = source.count("\n") + 1
                aux = self.root / "book/build/main.aux"
                aux.write_text(aux.read_text(encoding="utf-8")
                               + rf"\atggap{{}}{{14}}{{chapters/one.tex:{line}}}" + "\n",
                               encoding="utf-8")
                gap, = self.report()["manuscript"]["pending"]
                self.assertEqual(gap["reason"], reason)

    def test_report_names_its_base(self):
        self.book(CHAPTER, "base/")
        self.book(CHAPTER)
        self.assertEqual(self.report("--base", "base")["base"], "abc123")
        self.assertIn("Compared with abc123.", self.page())
        self.assertIsNone(self.report()["base"])
        self.assertIn("Not compared with a base.", self.page())

    def test_unavailable_base_does_not_fail_the_repair(self):
        self.book(CHAPTER)
        # A failed build can leave nothing at all, or some of its files.
        for partial in (False, True):
            with self.subTest(partial=partial):
                if partial:
                    self.write("base/book/build/main.aux", "")
                report = self.report("--base", "base")
                self.assertEqual((report["base"], report["manuscript"]["added"]), (None, None))
                self.assertIn("Base unavailable", self.page())

    def test_workflow_continues_after_a_failed_base_build(self):
        text = (ROOT / ".github/workflows/build.yml").read_text(encoding="utf-8")
        step = text.split("- name: Build the base manuscript for the gap report\n")[1].split("- name:")[0]
        self.assertIn("continue-on-error: true\n", step)
        # The marker must come last, so that it proves the build succeeded.
        self.assertTrue(step.rstrip().endswith("> book/build/base/built-commit.txt"))

    def test_removed_lean_modules_and_declarations_are_listed(self):
        self.book(CHAPTER)
        self.write("base.tsv", "module\tATG\nmodule\tATG.Old\nmodule\tATG.Moved\n"
                   "declaration\tATG.wire\ndeclaration\tATG.gone\n")
        self.write("now.tsv", "module\tATG\nmodule\tATG.Moved\nmodule\tATG.New\n"
                   "declaration\tATG.wire\ndeclaration\tATG.new\n")
        options = ("--lean", "now.tsv", "--lean-base", "base.tsv")
        self.assertEqual(self.report(*options)["lean"]["removed"],
                         {"modules": ["ATG.Old"], "declarations": ["ATG.gone"]})
        self.assertIn("## Lean modules removed\n\n- `ATG.Old`\n", self.page())
        self.assertIn("## Lean declarations removed\n\n- `ATG.gone`\n", self.page())
        self.assertEqual(self.report("--lean", "now.tsv", "--lean-base", "now.tsv")["lean"]["removed"],
                         {"modules": [], "declarations": []})

    def test_unavailable_lean_base_is_not_an_empty_comparison(self):
        self.book(CHAPTER)
        self.write("now.tsv", "module\tATG\ndeclaration\tATG.wire\n")
        self.assertIsNone(self.report("--lean", "now.tsv", "--lean-base", "absent")["lean"]["removed"])
        self.assertIn("## Removed from the Lean companion\n\nBase unavailable", self.page())
        # An empty or damaged list would hide a removal or invent one.
        for contents in ("", "module\tATG\n", "module\tATG\nATG.wire\n"):
            with self.subTest(contents=contents):
                self.write("base.tsv", contents)
                self.assertIsNone(self.report("--lean", "now.tsv", "--lean-base", "base.tsv", code=1))
                self.assertIn("base.tsv: ", self.output)

    def test_workflow_continues_without_the_lean_base(self):
        text = (ROOT / ".github/workflows/build.yml").read_text(encoding="utf-8")
        step = text.split("- name: List the Lean declarations of the base\n")[1].split("- name:")[0]
        self.assertIn("continue-on-error: true\n", step)
        # The list must come last, so that it proves the checks before it passed.
        self.assertTrue(step.rstrip().endswith("book/build/base-lean-declarations.tsv"))

    def test_deleting_an_object_does_not_resolve_its_gap(self):
        pending = CHAPTER.replace("A cut bound.\n", "A cut bound.\n\\draftgap{No proof}{14}\n")
        self.book(pending, "base/")
        self.book(CHAPTER)
        part = self.report("--base", "base")["manuscript"]
        self.assertEqual(([gap["id"] for gap in part["resolved"]], part["removed"]), (["thm:cut"], []))
        self.book(CHAPTER[:CHAPTER.index("\\begin{bookobject}\n")])
        part = self.report("--base", "base")["manuscript"]
        self.assertEqual((part["resolved"], part["removed"]), ([], ["thm:cut"]))

    def test_issue_must_exist_and_be_open(self):
        for number, fault in ((15, "is closed"), (16, "is a pull request"), (99, "does not exist")):
            with self.subTest(number=number):
                self.book(NOTICE.replace("14", str(number)) + CHAPTER)
                problem, = self.report("--check-issues", code=1)["problems"]
                self.assertIn(f"names issue #{number}, which {fault}", problem)
        # A failed lookup is an error, not evidence that the issue is missing.
        self.book(NOTICE.replace("14", "17") + CHAPTER)
        self.assertIsNone(self.report("--check-issues", code=1))
        self.assertIn("could not look up issue #17", self.output)

    def test_compiled_objects_must_have_passed_the_audit(self):
        self.book(CHAPTER.replace("A cut bound.\n", "\\draftgap{No proof}{14}\n"))
        self.audit("ATG.wire")
        self.assertEqual([(row["id"], row["status"]) for row in self.report()["objects"]],
                         [("def:wire", "compiled"), ("thm:cut", "pending")])
        self.book(CHAPTER)
        self.assertIsNone(self.report(code=1))
        self.assertIn("ATG.cut is not in the Lean audit", self.output)
        self.write("audit.txt", "Requested ATG.wire: [sorryAx]\nRequested ATG.cut: []\n"
                   "error: ATG.wire depends on forbidden axiom sorryAx\n")
        self.assertIsNone(self.report(code=1))
        self.assertIn("the Lean audit failed", self.output)


if __name__ == "__main__":
    unittest.main()
