# Book build fixture

The first build target is `fixtures/scaffold.tex`. Its two injectivity objects
correspond to `lean/ATG/Fixture.lean`. The remaining sample declarations carry
visible pending notices.

Install Tectonic 0.17.0 and run from the repository root:

```sh
./scripts/build-book.sh
```

Tectonic runs LaTeX, BibTeX and the necessary reference passes. Output is
`book/build/scaffold.pdf`, with `.log` and `.blg` diagnostics in the same
ignored directory. The script clears prior outputs first and rejects unresolved
references and citations and multiply defined labels. Draft builds report gaps in the log. Every gap blocks publication.

This build uses Tectonic's default v33 TeX bundle and its Latin Modern fonts.
A first build requires network access to fetch uncached bundle resources.
Tectonic 0.17.0 and the bundle version document the tested setup, but the bundle
still needs a content digest to make exact bundle retrieval reproducible.
GitHub Actions installs that Tectonic release and retains the PDF and logs.

`atg.sty` provides numbered object, exercise and solution environments,
`\objectidentity{id}{declaration}` for visible stable IDs and exact Lean names,
and `\draftgap{reason}{issue-number}` for missing work and its tracking issue.
Use a positive GitHub issue number for every draft notice. Put a notice for a
numbered object after its identity. A notice in surrounding prose also blocks
publication.
Use `\ref{id}` to reference the automatically created label. Link each
solution to its exercise with `\solutionfor{exercise-id}`. `review` marks a skippable
prerequisite review. Place a `sectionexercises` environment at the end of each
section. The fixture demonstrates references and a BibTeX citation. Replace
fixture names and pending notices only with verified manuscript material.

The final LaTeX pass records the printed number, stable ID, Lean declaration,
draft issue and exercise link for each numbered object. The build checks ID
uniqueness and solution links and writes `book/build/lean-names.txt`. To check
those exact names and their axioms locally, run this after the LaTeX build.

```sh
lean/check-axioms.sh book/build/lean-names.txt
```

For a publishable manuscript, add `--release` when invoking
`scripts/check-correspondence.py` on its auxiliary file to reject draft gaps.
The fixture deliberately has pending entries. The registry currently covers its
three numbered environments. Additional item types, including formal claims in
prose and individual exercise parts, need the same treatment as they are added.
Review still compares the written statements and proof steps with their Lean
counterparts.
