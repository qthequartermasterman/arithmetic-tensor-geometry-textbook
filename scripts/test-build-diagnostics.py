"""Check that the book build fails when content or outputs are silently lost."""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

import regression_logs
import tectonic


ROOT = Path(__file__).resolve().parent.parent
DOCUMENTS = ("main", "scaffold")


class BuildCase(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        shutil.copytree(ROOT / "scripts", self.root / "scripts")

    def build(self, **env):
        return subprocess.run(
            ["bash", "scripts/build-book.sh"], cwd=self.root, env={**os.environ, **env},
            text=True, errors="replace", stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        )

    def assert_failed(self, result, document):
        self.assertEqual(result.returncode, 1, result.stdout)
        self.assertNotIn(f"build/{document}.pdf\n", result.stdout)


class LostContentTests(BuildCase):
    """Run the real Tectonic. It exits successfully in every case here."""

    def setUp(self):
        super().setUp()
        shutil.copytree(ROOT / "book", self.root / "book", ignore=shutil.ignore_patterns("build"))
        regression_logs.clear(self.id())

    def build(self, **env):
        result = super().build(**env)
        regression_logs.keep(self.id(), self.root / "book/build", result.stdout)
        return result

    def edit(self, name, old, new):
        """Replace the first occurrence of old and return the line it is on."""
        path = self.root / "book" / name
        text = path.read_text(encoding="utf-8")
        self.assertIn(old, text)
        path.write_text(text.replace(old, new, 1), encoding="utf-8")
        return text[:text.index(old)].count("\n") + 1

    def test_unchanged_book_builds(self):
        result = self.build()
        self.assertEqual(result.returncode, 0, result.stdout)
        for document in DOCUMENTS:
            self.assertIn(f"build/{document}.pdf\n", result.stdout)

    def test_undefined_string_in_main(self):
        key = "@misc{OpenAI2026Arithmetic,\n"
        line = self.edit("references.bib", key, key + "  month = undefinedmacro,\n") + 1
        result = self.build()
        self.assert_failed(result, "main")
        self.assertIn('Warning--string name "undefinedmacro" is undefined\n'
                      f"--line {line} of file references.bib", result.stdout)
        self.assertIn("main.tex failed: bibliography errors", result.stdout)

    def test_undefined_strings_in_fixture(self):
        self.edit("fixtures/references.bib", "{Addison-Wesley}", "undefinedmacro")
        self.edit("fixtures/references.bib", "{1994}", "undefinedmacro")
        result = self.build()
        self.assert_failed(result, "scaffold")
        for field in ("publisher", "year"):
            self.assertIn(f"Warning--empty {field} in latex-guide", result.stdout)
        self.assertIn("of file fixtures/references.bib", result.stdout)
        self.assertIn("scaffold.tex failed: bibliography errors", result.stdout)

    def test_missing_glyph_in_each_document(self):
        # Tectonic prints each file name as TeX opened it.
        for document, name, printed, anchor in (
            ("main", "chapters/sharing-a-label.tex", "chapters/sharing-a-label",
             r"\label{sec:shared-label}"),
            ("scaffold", "fixtures/scaffold.tex", "scaffold.tex",
             "This file tests book infrastructure"),
        ):
            with self.subTest(document=document):
                line = self.edit(name, anchor, "漢 " + anchor)
                result = self.build()
                self.edit(name, "漢 ", "")
                self.assert_failed(result, document)
                self.assertIn("Missing character: There is no 漢 (U+6F22)", result.stdout)
                self.assertIn(f"warning: {printed}:{line}: Missing character", result.stdout)
                self.assertIn(f"{document}.tex failed: the characters above", result.stdout)


class MissingOutputTests(BuildCase):
    """Stand in for Tectonic to control which outputs exist."""

    def setUp(self):
        super().setUp()
        (self.root / "book").mkdir()
        (self.root / "bin").mkdir()
        stub = self.root / "bin/tectonic"
        self.record = tectonic.digest_record(self.root / "cache", tectonic.BUNDLE["url"])
        self.record.parent.mkdir(parents=True)
        self.record.write_text(tectonic.BUNDLE["content_digest"] + "\n")
        # SKIP and EMPTY name one output, such as main.log.
        stub.write_text(r"""#!/usr/bin/env bash
if [[ $* == *user-cache-dir ]]; then echo "$CACHE"; exit; fi
name=$(basename "${@: -1}" .tex)
for extension in aux blg log pdf; do
  output=$name.$extension
  [[ $output == "$SKIP" ]] && continue
  if [[ $output == "$EMPTY" ]]; then
    : > "build/$output"
  elif [[ $extension == aux ]]; then
    printf '%s\n' '\atgentry{def:wire}{ATG.Wire}{object}{1.2.3}{}{a.tex:3}' > "build/$output"
  else
    echo "clean $extension" > "build/$output"
    if [[ $extension == log ]]; then printf '%s' "$NOTICES" >> "build/$output"; fi
  fi
done
""")
        stub.chmod(0o755)

    def stub_build(self, skip="", empty="", notices=""):
        path = f"{self.root / 'bin'}{os.pathsep}{os.environ['PATH']}"
        return self.build(PATH=path, CACHE=str(self.root / "cache"), SKIP=skip, EMPTY=empty,
                          NOTICES=notices)

    def test_complete_outputs_pass(self):
        result = self.stub_build()
        self.assertEqual(result.returncode, 0, result.stdout)

    def test_another_tex_bundle_fails(self):
        self.record.write_text("0" * 64 + "\n")
        result = self.stub_build()
        self.assert_failed(result, "main")
        self.assertIn("has digest " + "0" * 64, result.stdout)
        self.record.unlink()
        result = self.stub_build()
        self.assert_failed(result, "main")
        self.assertIn("Tectonic left no digest", result.stdout)

    def test_missing_or_empty_output_fails(self):
        for document in DOCUMENTS:
            for extension in ("aux", "blg", "log", "pdf"):
                output = f"{document}.{extension}"
                for case in ({"skip": output}, {"empty": output}):
                    with self.subTest(**case):
                        # A good build first: its outputs must not hide the loss.
                        self.assertEqual(self.stub_build().returncode, 0)
                        result = self.stub_build(**case)
                        self.assert_failed(result, document)
                        self.assertIn(f"missing or empty output build/{output}.", result.stdout)

    def test_draft_notices_do_not_hide_a_missing_output(self):
        # The release preview shows only the last 30 lines of a failed build.
        result = self.stub_build(skip="main.pdf", notices="DRAFT PENDING: gap\n" * 40)
        self.assert_failed(result, "main")
        self.assertEqual(result.stdout.count("DRAFT PENDING:"), 40)
        excerpt = "\n".join(result.stdout.splitlines()[-30:])
        self.assertIn("missing or empty output build/main.pdf.", excerpt)


if __name__ == "__main__":
    unittest.main()
