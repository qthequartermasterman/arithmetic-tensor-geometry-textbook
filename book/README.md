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
Issue [#6](https://github.com/qthequartermasterman/arithmetic-tensor-geometry-textbook/issues/6)
tracks automatic checks of coverage and declaration resolution.

`atg.sty` provides numbered object, exercise and solution environments,
`\objectidentity` for visible stable IDs and qualified Lean names, and
`\draftgap` for missing work and its tracking issue. `review` marks a skippable
prerequisite review. Place a `sectionexercises` environment at the end of each
section. The fixture demonstrates references and a BibTeX citation. Replace
fixture names and pending notices only with verified manuscript material.
