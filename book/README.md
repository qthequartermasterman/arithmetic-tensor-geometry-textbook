# Building the book

The manuscript is `main.tex`, which includes the files in `chapters/`. The build
also compiles `fixtures/scaffold.tex`, a small document that tests the shared
environments. Its two injectivity objects correspond to `lean/ATG/Fixture.lean`.
Its other sample declarations carry visible pending notices.

Install Tectonic 0.17.0 and run from the repository root:

```sh
./scripts/build-book.sh
```

Tectonic runs LaTeX, BibTeX and the necessary reference passes. The manuscript uses `\input` for chapters so BibTeX runs on the complete document rather than incomplete chapter auxiliary files. The fixture cites its own `fixtures/references.bib`. For each document the build requires a nonempty `.aux`, `.blg`, `.log` and `.pdf`. It fails on any BibTeX warning or error, such as an undefined string that empties a field, and on any character missing from the selected font, even if Tectonic exits successfully. Tectonic's `warning: file:line` output locates a missing character. Run `python3 scripts/test-bibliography.py` and `python3 scripts/test-build-diagnostics.py` to exercise clean and broken builds in temporary copies. The logs of the builds that run Tectonic are kept in `book/build/regression/`, in numbered folders for each test, and CI uploads them with the other diagnostics. Output is
`book/build/main.pdf` and `book/build/scaffold.pdf`, with `.log` and `.blg`
diagnostics in the same ignored directory. The script clears prior outputs first and rejects unresolved
references and citations and multiply defined labels. Draft builds report gaps in the log. Every gap blocks publication.

The fonts and packages come from a TeX bundle, the file `tlextras-2022.0r0.tar`.
`scripts/tex-bundle.json` records its address and its content digest, and
`scripts/tectonic.py` runs Tectonic with that address. After each run it compares
the digest that Tectonic recorded for the bundle with the one in the file, and
fails if they differ. `build-book.sh`, the correspondence tests and the release
script all run Tectonic this way. To change the bundle, edit `tex-bundle.json`.

- Tectonic's default address, `default_bundle_v33.tar`, only redirects to this
  file, and the redirect can change. In 2022 `default_bundle_v32.tar` was moved
  to a newer file. The maintainers say that a
  [published bundle file does not change](https://github.com/tectonic-typesetting/tectonic/issues/948#issuecomment-1287515835).
- Tectonic takes the digest from the `SHA256SUM` file inside the bundle. It does
  not compute it, and it
  [accepts a new digest without a warning](https://github.com/tectonic-typesetting/tectonic/blob/tectonic%400.17.0/crates/bundles/src/cache.rs).
  Our check therefore notices a different bundle: at once in CI, and within seven
  days on a computer that has the old one in its cache. It would not notice a file
  that was damaged or altered while `SHA256SUM` stayed the same.
- Checking every byte would mean downloading the whole bundle, 2,881,562,112
  bytes, in every job, while a build with an empty cache kept about 400 files, 22 MB.
  We downloaded it once, on 24 December 2026. Its SHA-256 was
  `425685e124746c15ba9bb8e0596bdaad98fce886afa347fbcf9ec0e9acd7fe79`, and all
  439 files in one local cache matched it.

According to `pdffonts`, both PDFs embed Latin Modern Roman and Mono for prose and
identifiers, and Computer Modern faces for formulas. The manuscript also uses `MSBM`
for formulas and `CMSS` for a few labels.

A first build needs network access. Tectonic keeps the files it has used in a
local cache, and asks for the bundle's digest again after seven days. GitHub
Actions does not save that cache, so each job fetches the files and the digest
again. The workflow checks the SHA-256 of the Tectonic 0.17.0 download and keeps
the PDF and logs. See also the
[Tectonic command line reference](https://github.com/tectonic-typesetting/tectonic/blob/tectonic%400.17.0/docs/src/ref/v1cli.md).

`atg.sty` provides numbered object, exercise, exercise part and solution
environments, an unnumbered prose assertion environment,
`\objectidentity{id}{declaration}` for visible stable IDs and exact Lean names,
and `\draftgap{reason}{issue-number}` for missing work and its tracking issue.
Use a positive GitHub issue number for every draft notice. Put a notice for a
numbered object after its identity. A notice in surrounding prose also blocks
publication.
Use `\ref{id}` to reference the automatically created label. Link each
solution to its exercise or part with `\solutionfor{exercise-id}`. `review` marks a skippable
prerequisite review. Place a `sectionexercises` environment at the end of each
section. The fixture demonstrates references and a BibTeX citation. Replace
fixture names and pending notices only with verified manuscript material.

The final LaTeX pass records the printed number, stable ID, Lean declaration,
draft issue, exercise link and source line for each tracked object. The build
checks ID uniqueness and solution links in each document and writes the names from
both to `book/build/lean-names.txt`.
To check those exact names and their axioms locally, run this after the LaTeX
build.

```sh
lean/check-axioms.sh book/build/lean-names.txt
```

If Lean reports a missing declaration or a forbidden axiom, look the name up in
`book/build/lean-names-sources.tsv`. It lists every object that uses each name,
with its stable ID, printed number, source line and draft status. Names used only
by pending objects appear there as `pending` and are not sent to Lean.

```sh
grep -F 'ATG.Fixture.injective_comp' book/build/lean-names-sources.tsv
```

For a publishable manuscript, add `--release` when invoking
`scripts/check-correspondence.py` on its auxiliary file to reject draft gaps.

### Gap report

CI compares the draft gaps with those of the parent commit, which for a pull
request is the tip of the base branch. The report names that commit. If its book
does not build, the report says that the base is unavailable, and the check
still passes. CI writes
`gap-report.md` and `gap-report.json`, which are attached to the run as
`gap-report` and shown on its summary page. To make the report locally after
building the book:

```sh
lean/check-axioms.sh book/build/lean-names.txt > book/build/lean-audit.txt
python3 scripts/gap-report.py --audit book/build/lean-audit.txt
```

Add `--check-issues` to look up each tracking issue with the `gh` command, and
`--base DIR` to compare with another copy of the repository whose book has been
built. Put its commit in `DIR/built-commit.txt`. To compare the companions, run
`python3 scripts/lean-declarations.py LEAN_DIR LIST` for each copy and pass the two
lists with `--lean` and `--lean-base`. Run `python3 scripts/test-gap-report.py` to test the report.

- **Added and resolved gaps** are listed separately for the manuscript and the
  fixture. Neither fails the check. A gap is matched by stable ID and issue, or
  by its wording and issue if it is in prose, so rewording a prose notice lists
  it as both added and resolved.
- **Removed objects** are stable IDs that the base has and this version lacks.
  Deleting a pending object does not count as resolving its gap.
- **Removed Lean modules and declarations** are names that the base companion has
  and this version lacks. A renamed declaration is listed under its old name, and
  one that only moved to another module is not listed. Private and generated
  names are left out. CI builds the base companion for this. If that fails, or if
  the Lean toolchain or `lake-manifest.json` differs, the report says that the base is
  unavailable.
- **Tracking issues** of manuscript gaps must exist and be open, or the check
  fails. Remove the notice before closing its issue. Reviewers must check that
  the issue, whose title is shown, covers the missing work. The fixture's
  notices are permanent samples and are not looked up.
- **Object status** is `pending` if the object has a notice, and otherwise
  `compiled`, meaning that its Lean declaration passed the audit. Neither says
  that anyone has compared the text with the declaration.

### Exercise parts and prose claims

Mark each individual part with `exercisepart`, nested directly inside an
identified `exercise` after its `\objectidentity`, and give it its own
`\objectidentity`. Link a separate `solution` to that part using
`\solutionfor{part-id}`. The parent exercise also needs one linked solution. It
can summarize and link to the solutions of the parts. A draft gap inside a part
marks only that part. A gap elsewhere in the exercise, including after a part,
marks the exercise. Moving the parent renumbers the parts and preserves their
IDs.

Mark each mathematical assertion in prose with `proseassertion`. Put
`\objectidentity` first. The ID and Lean name are printed in brackets after the
claim, within the paragraph, and a draft gap inside the environment is printed
inline. A reference to a prose assertion displays its stable ID.

```latex
\begin{proseassertion}
\objectidentity{claim:composition}{ATG.Fixture.injective_comp}
The composition of injective functions is injective.
\end{proseassertion}
```

### Where failures are reported

The registry check starts each error and pending notice with `file:line`, the
kind, the stable ID and the printed number. Paths are relative to the
directory of the main TeX file (`book/` for the manuscript, `fixtures/` for the fixture) and work for
`\include` and `\input` files. The line is that of the `\objectidentity`, or
of the `\draftgap` for a gap. When a whole object is read
as the argument of another command, TeX reports the line where that argument
ends. Misused environments and missing identities stop LaTeX itself, which
reports its own file and line.

The checker validates marked records. Inspect the manuscript for unmarked
claims and parts during review. The registry checks name syntax and
`lean/check-axioms.sh` resolves the names and audits their axioms. Reviewers
compare the written statements and proof steps with their Lean counterparts.
