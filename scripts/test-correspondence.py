"""Regression cases for registry validation and LaTeX draft notices."""

import os
from pathlib import Path
import re
from shutil import copyfile, which
from subprocess import run
import sys
from tempfile import TemporaryDirectory
import unittest

import tectonic


CHECK = Path(__file__).with_name("check-correspondence.py")
TECTONIC = [sys.executable, str(Path(__file__).resolve().with_name("tectonic.py"))]
OBJECT = r"\atgentry{def:wire}{ATG.Wire}{object}{1.2.3}{}{a.tex:3}"
EXERCISE = r"\atgentry{ex:wire}{ATG.wire}{exercise}{1.2.1}{}{a.tex:9}"
SOLUTION = r"\atgentry{sol:wire}{ATG.wire}{solution}{2.1.1}{ex:wire}{s.tex:2}"
PENDING = r"\atgentry{def:pending}{ATG.TBD}{object}{1.2.4}{}{a.tex:20}"
GAP = r"\atggap{def:pending}{6}{a.tex:21}"
PART = r"\atgentry{part:wire}{ATG.wire}{exercise-part}{1.2.1(a)}{ex:wire}{a.tex:11}"
PART_SOLUTION = r"\atgentry{sol:part}{ATG.wire}{solution}{2.1.2}{part:wire}{s.tex:8}"
ASSERTION = r"\atgentry{claim:wire}{ATG.Wire}{assertion}{prose}{}{a.tex:30}"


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
            report = target.with_name("names-sources.tsv")
            self.report = report.read_text(encoding="utf-8") if report.exists() else ""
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
        self.assertIn(
            "a.tex:3: object def:wire (1.2.3): duplicate stable ID, "
            "first used by object def:wire (1.2.3) at a.tex:3",
            result.stderr,
        )

    def test_omitted_or_mislinked_solution(self):
        result, _ = self.check(OBJECT, EXERCISE)
        self.assertEqual(result.returncode, 1)
        self.assertIn("a.tex:9: exercise ex:wire (1.2.1): expected one linked solution, found 0",
                      result.stderr)
        result, _ = self.check(EXERCISE, SOLUTION, SOLUTION.replace("sol:wire", "sol:again"))
        self.assertIn("found 2: sol:wire at s.tex:2, sol:again at s.tex:2", result.stderr)
        result, _ = self.check(OBJECT, EXERCISE, SOLUTION.replace("{ex:wire}", "{ex:other}"))
        self.assertEqual(result.returncode, 1)
        self.assertIn("reference to an exercise", result.stderr)

    def test_part_requires_parent_and_its_own_solution(self):
        result, names = self.check(EXERCISE, SOLUTION, PART, PART_SOLUTION, ASSERTION)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(names, ["ATG.Wire", "ATG.wire"])
        result, _ = self.check(EXERCISE, SOLUTION, PART)
        self.assertIn(
            "a.tex:11: exercise-part part:wire (1.2.1(a)): expected one linked solution, found 0",
            result.stderr,
        )
        result, _ = self.check(EXERCISE, SOLUTION, PART.replace("{ex:wire}", "{ex:missing}"), PART_SOLUTION)
        self.assertIn("expected a parent exercise", result.stderr)

    def test_missing_or_invalid_assertion_name(self):
        for name in ("", "not a name"):
            result, _ = self.check(ASSERTION.replace("ATG.Wire", name))
            self.assertEqual(result.returncode, 1)
            self.assertIn("a.tex:30: assertion claim:wire (unnumbered): "
                          "expected a qualified Lean name", result.stderr)

    def test_lean_names_can_be_traced_to_their_objects(self):
        result, _ = self.check(OBJECT, ASSERTION, GAP, PENDING)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(self.report.splitlines(), [
            "lean_name\tstable_id\tkind\tnumber\tsource\tstatus",
            "ATG.TBD\tdef:pending\tobject\t1.2.4\ta.tex:20\tpending",
            "ATG.Wire\tclaim:wire\tassertion\tprose\ta.tex:30\tchecked",
            "ATG.Wire\tdef:wire\tobject\t1.2.3\ta.tex:3\tchecked",
        ])

    def test_pending_only_allowed_in_draft(self):
        result, names = self.check(OBJECT, GAP, PENDING)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(names, ["ATG.Wire"])
        self.assertIn("a.tex:21: Pending object def:pending (1.2.4) (issue #6)", result.stdout)
        result, _ = self.check(OBJECT, GAP, PENDING, release=True)
        self.assertEqual(result.returncode, 1)
        self.assertIn("a.tex:21: object def:pending (1.2.4): draft gap in release", result.stderr)

    def test_empty_or_malformed_registry(self):
        for records in [(), (OBJECT[:-1],)]:
            with self.subTest(records=records):
                result, _ = self.check(*records)
                self.assertEqual(result.returncode, 1)

    def test_pending_record_requires_tracking_issue(self):
        for gap in (r"\atggap{def:wire}{}{a.tex:4}", r"\atggap{}{0}{a.tex:4}"):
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
                [*TECTONIC, "--keep-intermediates", "book.tex"],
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
        self.assertIn("Pending object def:wire", result.stdout)
        result, _ = self.build(inside=r"{\draftgap{Missing proof}{6}}", release=True)
        self.assertEqual(result.returncode, 1)
        self.assertIn("object def:wire (0.0.1): draft gap in release", result.stderr)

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
        self.assertIn("Pending object def:pending", result.stdout)
        result, _ = self.build(
            outside=r"\include{chapter}", chapter=chapter, release=True
        )
        self.assertEqual(result.returncode, 1)
        self.assertIn("chapter.tex:6: object def:pending (0.0.3): draft gap in release", result.stderr)

    def test_empty_issue_is_rejected(self):
        for release in (False, True):
            with self.subTest(release=release):
                result, _ = self.build(inside=r"\draftgap{Missing proof}{}", release=release)
                self.assertEqual(result.returncode, 1)
                self.assertIn("expected a positive draft issue number", result.stderr)



CHAPTER = r"""\chapter{Parts}
\section{Parts and claims}
\begin{exercise}
\objectidentity{ex:one}{ATG.ExOne}
\begin{exercisepart}
\objectidentity{part:a}{ATG.PartA}
First part.
\draftgap{Missing proof}{6}
\end{exercisepart}
\begin{exercisepart}
\objectidentity{part:b}{ATG.PartB}
Second part.
\end{exercisepart}
\end{exercise}
\begin{exercise}
\objectidentity{ex:two}{ATG.ExTwo}
\begin{exercisepart}
\objectidentity{part:c}{ATG.PartC}
Only part.
\end{exercisepart}
\draftgap{Missing statement}{6}
\end{exercise}
Before the claim.
\edef\parasbefore{\arabic{paras}}%
\begin{proseassertion}
\objectidentity{claim:first}{ATG.ClaimFirst}
\draftgap{Missing source}{6}
A claim in a paragraph.
\end{proseassertion}
After the claim.
\typeout{NEW PARAGRAPHS \the\numexpr\value{paras}-\parasbefore\relax}
"""
SOLUTIONS = r"""
\begin{solution}\objectidentity{sol:one}{ATG.SolOne}\solutionfor{ex:one}\end{solution}
\begin{solution}\objectidentity{sol:a}{ATG.SolA}\solutionfor{part:a}\end{solution}
\begin{solution}\objectidentity{sol:b}{ATG.SolB}\solutionfor{part:b}\end{solution}
\begin{solution}\objectidentity{sol:two}{ATG.SolTwo}\solutionfor{ex:two}\end{solution}
\begin{solution}\objectidentity{sol:c}{ATG.SolC}\solutionfor{part:c}\end{solution}
Parts~\ref{part:b} and~\ref{part:c}; claims~\ref{claim:first} and~\ref{claim:second}.
\begin{proseassertion}\objectidentity{claim:second}{ATG.ClaimSecond}Another.\end{proseassertion}
"""
MAIN = r"""\documentclass{book}
\usepackage{atg}
\newcounter{paras}
\AddToHook{para/begin}{\stepcounter{paras}}
\begin{document}
\include{chapter}
\input{solutions}
\begin{bookobject}
\objectidentity{def:after}{ATG.After}
\end{bookobject}
\end{document}
"""
MISUSE = r"""\documentclass{book}
\usepackage{atg}
% Record every package error in one run instead of stopping at the first.
\renewcommand{\PackageError}[3]{\typeout{ATGERR #2}}
\newcommand{\case}[1]{\typeout{CASE #1}}
\begin{document}
\case{identity-outside}
\objectidentity{x:outside}{ATG.X}
\case{part-outside}
\begin{exercisepart}\objectidentity{part:outside}{ATG.X}\end{exercisepart}
\case{part-before-parent-identity}
\begin{exercise}
\begin{exercisepart}\objectidentity{part:early}{ATG.X}\end{exercisepart}
\objectidentity{ex:early}{ATG.X}
\end{exercise}
\case{nested-part}
\begin{exercise}\objectidentity{ex:nest}{ATG.X}
\begin{exercisepart}\objectidentity{part:outer}{ATG.X}
\begin{exercisepart}\objectidentity{part:inner}{ATG.X}\end{exercisepart}
\end{exercisepart}
\end{exercise}
\case{part-without-identity}
\begin{exercise}\objectidentity{ex:anon}{ATG.X}
\begin{exercisepart}Anonymous.\end{exercisepart}
\end{exercise}
\case{assertion-without-identity}
\begin{proseassertion}Anonymous.\end{proseassertion}
\case{solutionfor-misplaced}
\begin{bookobject}\objectidentity{def:x}{ATG.X}\solutionfor{ex:nest}\end{bookobject}
\case{solutionfor-repeated}
\begin{solution}\objectidentity{sol:x}{ATG.X}
\solutionfor{ex:nest}\solutionfor{ex:anon}\end{solution}
\case{end}
\end{document}
"""


@unittest.skipUnless(which("tectonic"), "Tectonic is required for LaTeX integration")
class PartsAndClaimsTests(unittest.TestCase):
    def compile(self, root, source, **files):
        copyfile(CHECK.resolve().parent.parent / "book/atg.sty", root / "atg.sty")
        for name, text in {"book": source, **files}.items():
            (root / f"{name}.tex").write_text(text, encoding="utf-8")
        latex = run(
            [*TECTONIC, "--keep-intermediates", "--keep-logs", "book.tex"],
            cwd=root, capture_output=True, text=True, check=False,
        )
        self.assertEqual(latex.returncode, 0, latex.stderr)
        return latex.stderr, (root / "book.log").read_text(errors="replace")

    def check(self, root, *flags):
        return run(
            [sys.executable, str(CHECK.resolve()), "book.aux", "names.txt", *flags],
            cwd=root, capture_output=True, text=True, check=False,
        )

    def test_parts_claims_and_locations(self):
        def at(name, text, marker):
            line = next(n for n, row in enumerate(text.splitlines(), 1) if marker in row)
            return f"{name}.tex:{line}"

        with TemporaryDirectory() as directory:
            root = Path(directory)
            messages, log = self.compile(root, MAIN, chapter=CHAPTER, solutions=SOLUTIONS)
            aux = (root / "book.aux").read_text(encoding="utf-8")
            labels = aux + (root / "chapter.aux").read_text(encoding="utf-8")

            # A part's gap stays on the part; a gap after a part is the parent's.
            result = self.check(root)
            self.assertEqual(result.returncode, 0, result.stderr)
            pending = [line for line in result.stdout.splitlines() if "Pending" in line]
            self.assertEqual(pending, [
                f"{at('chapter', CHAPTER, 'Missing proof')}: "
                "Pending exercise-part part:a (1.1.1(a)) (issue #6)",
                f"{at('chapter', CHAPTER, 'Missing statement')}: "
                "Pending exercise ex:two (1.1.2) (issue #6)",
                f"{at('chapter', CHAPTER, 'Missing source')}: "
                "Pending assertion claim:first (unnumbered) (issue #6)",
            ])
            names = (root / "names.txt").read_text().split()
            self.assertEqual(
                {"ATG.ExOne", "ATG.PartB", "ATG.PartC", "ATG.ClaimSecond"} - set(names), set())
            self.assertEqual({"ATG.PartA", "ATG.ExTwo", "ATG.ClaimFirst"} & set(names), set())

            # The file name is right in an included chapter, an input file and
            # the main file after both.
            report = (root / "names-sources.tsv").read_text()
            for name, text, stable_id in (
                ("chapter", CHAPTER, "part:b"),
                ("solutions", SOLUTIONS, "sol:two"),
                ("book", MAIN, "def:after"),
            ):
                row = next(row for row in report.splitlines() if f"\t{stable_id}\t" in row)
                self.assertIn(at(name, text, "{" + stable_id + "}"), row.split("\t"))

            references = dict(re.findall(r"\\newlabel\{([^}]*)\}\{\{(.*?)\}\{", labels))
            self.assertEqual(references["part:b"], "1.1.1(b)")
            self.assertEqual(references["part:c"], "1.1.2(a)")
            self.assertEqual(references["claim:second"], "claim:second")
            anchors = re.findall(r"\\newlabel\{.*\{([^{}]+)\}\{\}\}$", labels, re.MULTILINE)
            self.assertEqual(len(anchors), len(references))
            self.assertEqual(len(set(anchors)), len(anchors), anchors)
            self.assertNotIn("already defined", messages + log)
            self.assertIn("NEW PARAGRAPHS 0", log)

            # Without its solution, a part is reported where it was written.
            (root / "book.aux").write_text(
                "".join(line for line in aux.splitlines(True) if "{sol:b}" not in line)
                .replace(r"\@input{chapter.aux}", (root / "chapter.aux").read_text()),
                encoding="utf-8",
            )
            result = self.check(root)
            self.assertIn(
                f"{at('chapter', CHAPTER, '{part:b}')}: exercise-part part:b (1.1.1(b)): "
                "expected one linked solution, found 0",
                result.stderr,
            )

    def test_misuse_is_rejected_by_tex(self):
        with TemporaryDirectory() as directory:
            _, log = self.compile(Path(directory), MISUSE)
        # The log wraps long lines, so compare without line breaks.
        flat = log.replace("\n", "")
        cases = dict(re.findall(r"CASE ([a-z-]+)(.*?)(?=CASE |$)", flat))
        for case, expected in {
            "identity-outside": "objectidentity needs a tracked environment",
            "part-outside": "Exercise part must be inside an exercise",
            "part-before-parent-identity": "Exercise part needs its parent identity",
            "nested-part": "Exercise part must be inside an exercise",
            "part-without-identity": "Missing objectidentity in exercise-part 0.0.3(a)",
            "assertion-without-identity": "Missing objectidentity in assertion",
            "solutionfor-misplaced": "solutionfor needs a solution",
            "solutionfor-repeated": "Repeated solutionfor in sol:x",
        }.items():
            with self.subTest(case=case):
                self.assertIn("ATGERR " + expected, cases[case])


class BuildScriptTests(unittest.TestCase):
    def test_duplicate_labels_still_reach_the_registry_check(self):
        with TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "scripts").mkdir()
            (root / "book").mkdir()
            (root / "bin").mkdir()
            for name in ("build-book.sh", "check-correspondence.py", "tectonic.py", "tex-bundle.json"):
                copyfile(CHECK.with_name(name), root / "scripts" / name)
            record = tectonic.digest_record(root / "cache", tectonic.BUNDLE["url"])
            record.parent.mkdir(parents=True)
            record.write_text(tectonic.BUNDLE["content_digest"] + "\n")
            # Stand in for Tectonic: what matters is what the script does next.
            fake = root / "bin/tectonic"
            fake.write_text(
                "#!/usr/bin/env bash\n"
                f"if [[ $* == *user-cache-dir ]]; then echo '{root / 'cache'}'; exit; fi\n"
                'name=$(basename "${@: -1}" .tex)\n'
                "echo 'LaTeX Warning: There were multiply-defined labels.' > \"build/$name.log\"\n"
                f"printf '%s\\n' '{OBJECT}' '{OBJECT}' > \"build/$name.aux\"\n"
            )
            fake.chmod(0o755)
            result = run(
                ["bash", str(root / "scripts/build-book.sh")],
                env={**os.environ, "PATH": f"{root / 'bin'}{os.pathsep}{os.environ['PATH']}"},
                capture_output=True, text=True, check=False,
            )
            self.assertEqual(result.returncode, 1)
            self.assertIn("a.tex:3: object def:wire (1.2.3): duplicate stable ID", result.stderr)
            self.assertNotIn("Built ", result.stdout)


if __name__ == "__main__":
    unittest.main()
