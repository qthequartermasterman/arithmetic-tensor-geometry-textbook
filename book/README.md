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

The build pins Tectonic 0.17.0's v33 TeX bundle by passing
`--bundle https://relay.fullyjustified.net/default_bundle_v33.tar`. Tectonic
0.17.0 accepts a bundle URL, and this is its versioned default bundle URL. It
redirects to `tlextras-2022.0r0.tar`; Tectonic's maintainers state that
published bundles are immutable. `pdffonts` on both generated PDFs reports
embedded Latin Modern Roman and Mono faces for prose and identifiers, and
Computer Modern math faces (`CMR`, `CMMI`, `CMSY`, `CMEX`) plus `MSBM` for
formulae. There is no separate digest option in Tectonic's CLI, so the
immutable versioned URL is the pin. This is the same bundle selected by the
default configuration, so it adds no extra build pass or bundle download.

A first build requires network access to fetch uncached bundle resources.
Tectonic caches resources locally by bundle-content digest; its prefetch
manifest is keyed by bundle URL. GitHub Actions does not restore or save that
local cache, so a fresh runner fetches the resources it needs. The workflow
pins the Tectonic 0.17.0 executable and retains the PDF and logs. See the upstream
[CLI documentation](https://github.com/tectonic-typesetting/tectonic/blob/tectonic%400.17.0/docs/src/ref/v1cli.md),
[bundle release discussion](https://github.com/tectonic-typesetting/tectonic/issues/948),
[bundle specification](https://github.com/tectonic-typesetting/tectonic/blob/tectonic%400.17.0/bundles/bundles/README.md),
and [cache implementation](https://github.com/tectonic-typesetting/tectonic/blob/tectonic%400.17.0/crates/bundles/src/cache.rs).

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

### Integrating chapter drafts

PRs #32 and #36 also edit `main.tex`. When integrating them with this build,
use `\input` for their chapter and solution files as well, preserving Chapter 2
before Chapter 3 and the corresponding solution order. Do not restore the
chapter-level `\include` calls: they cause Tectonic to run BibTeX on incomplete
auxiliary files. Preserve the existing stable IDs and Lean names, then rebuild
and run the bibliography and correspondence checks on the combined manuscript.
