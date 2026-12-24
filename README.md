# Arithmetic Tensor Geometry

An advanced undergraduate textbook in development, with a LaTeX manuscript
and a planned Lean 4 companion.

How much does it cost to share an index among several points in the plane?
What changes if an approximation can include both a small numerical error and
an error divisible by a large power of two? Questions like these motivate
[arithmetic tensor geometry](https://github.com/openai/math/tree/main/preprints/Arithmetic-tensor-geometry-December-11-2026).

The book aims to help readers reconstruct the central proofs and understand
how they enter recent work in computational complexity and number theory.
The initial target is a one-semester course. Applications will follow the
tools they depend on.

**Project status — foundations.** The initial survey and semester plan are
under review. The LaTeX and Lean builds currently exercise infrastructure
fixtures. The first manuscript section will follow the source review.

## For readers

We assume experience with proofs, linear algebra, abstract algebra, analysis,
discrete mathematics and introductory algorithms. Specialized background will
be introduced or reviewed where it becomes useful. No Lean experience is needed.

Each section will start from a motivating question and end with graded exercises.
Every mathematical object will carry a stable identifier and a Lean declaration
name. A reader will be able to find the corresponding proof even if section
numbers change. Written and formal proofs, including exercise solutions, must
follow the same mathematical argument.

## Development roadmap

| Milestone | Tracked work |
| --- | --- |
| Establish the course | [Survey sources and Lean coverage](https://github.com/qthequartermasterman/arithmetic-tensor-geometry-textbook/issues/1) · [Plan the semester](https://github.com/qthequartermasterman/arithmetic-tensor-geometry-textbook/issues/2) |
| Build the manuscript and companion | [LaTeX and BibTeX](https://github.com/qthequartermasterman/arithmetic-tensor-geometry-textbook/issues/3) · [Lean dependencies](https://github.com/qthequartermasterman/arithmetic-tensor-geometry-textbook/issues/4) · [GitHub Actions](https://github.com/qthequartermasterman/arithmetic-tensor-geometry-textbook/issues/5) |
| Verify and distribute | [Coverage and axiom checks](https://github.com/qthequartermasterman/arithmetic-tensor-geometry-textbook/issues/6) · [Versioned releases](https://github.com/qthequartermasterman/arithmetic-tensor-geometry-textbook/issues/7) |
| Test the teaching approach | [Review skills](https://github.com/qthequartermasterman/arithmetic-tensor-geometry-textbook/issues/12) · [Reader instructions](https://github.com/qthequartermasterman/arithmetic-tensor-geometry-textbook/issues/13) · [Pilot section](https://github.com/qthequartermasterman/arithmetic-tensor-geometry-textbook/issues/14) |

See the [project specification](docs/project-specification.md) for the audience,
teaching approach, source policy and verification requirements. The
[issue tracker](https://github.com/qthequartermasterman/arithmetic-tensor-geometry-textbook/issues)
also covers longer-term navigation and web features.

The [initial source survey](docs/source-survey.md) records revisions and formal
coverage. The [semester plan](docs/semester-plan.md) proposes a route through
the central proofs and their applications.

## Building locally

Run these commands from the repository root after installing the tools described
in the [LaTeX instructions](book/README.md) and [Lean instructions](lean/README.md).
The first downloads precompiled Mathlib files and needs about 8 GiB of disk
space. Run it once per checkout, and again when the Mathlib version changes.

```sh
(cd lean && lake exe cache get)
bash scripts/build-book.sh
lean/check-axioms.sh book/build/lean-names.txt
```

The PDF is written to `book/build/scaffold.pdf`. GitHub Actions runs both
builds on pull requests and pushes to `main`. A third check resolves the
exact names printed in the PDF and audits their Lean axioms. The PDF artifact
is available on successful workflow runs.

The [release preview](docs/release-preview.md) builds a local draft of the
release files from one commit without publishing anything.

## Contributing

Use a focused branch and pull request. Read the [repository instructions](AGENTS.md)
and the guidance for the [manuscript](book/AGENTS.md) and [Lean companion](lean/AGENTS.md).
Include sources, checks performed and any unresolved gaps in the review.

Draft releases will use 0.x.y versions. Version 1.0.0 will be the first
publishable edition, with matching sources and PDFs on GitHub. Explicitly
marked verification gaps are permitted in drafts and block publication.

### Textbook review passes

Ask a skill-enabled agent for one pass at a time, for example: “Use
`review-lean-correspondence` to review this PR against its base. Include
affected manuscript IDs, Lean declarations, and any unverified checks.”
The [repository skills](.github/skills) cover mathematics and source fidelity,
Lean correspondence, undergraduate accessibility, exercises, and typesetting.
Give each reviewer the diff and relevant sources; for typesetting, also
provide the PDF and logs for the reviewed revision. Keep the reports separate.
These passes supplement the LaTeX, Lean, and correspondence jobs in CI;
they do not replace them.

#### Review smoke test

The [review fixture](tests/review-fixture) is intentionally flawed and excluded
from the textbook and companion builds. To repeat the smoke test, give the two
sample files to five fresh reviewers, one per skill, before showing them the
findings below. From the repository root, render the sample twice to settle
references, then check its self-contained Lean file with the pinned toolchain:

```sh
fixture="$PWD/tests/review-fixture"
out=$(mktemp -d)
pdflatex -halt-on-error -interaction=nonstopmode -output-directory="$out" \
  "$fixture/review-sample.tex" &&
pdflatex -halt-on-error -interaction=nonstopmode -output-directory="$out" \
  "$fixture/review-sample.tex" &&
pdftoppm -gray -png "$out/review-sample.pdf" "$out/sample-gray" &&
(cd "$PWD/lean" && lean "$fixture/ReviewFixture.lean")
```

In the initial smoke test ([#12](https://github.com/qthequartermasterman/arithmetic-tensor-geometry-textbook/issues/12)),
Lean 4.34.1 compiled the sample and both pdfLaTeX passes produced a PDF.
The intentionally unresolved reference still emitted a warning; the project
book build treats such warnings as failures. The five passes found:

| Pass | Stable ID or location | Severity / kind | Evidence and proposed remedy |
| --- | --- | --- | --- |
| Mathematics | `sample:cancel` | Blocker / correctness and source fidelity | With `a = 0`, `b = 0`, and `c = 1`, the products agree but the factors do not. `Nat.add_comm` is addition commutativity. Require a positive multiplier and cite `Nat.mul_left_cancel` from the pinned Lean source. |
| Lean correspondence | `sample:add-zero` | Major / proof mismatch | The manuscript teaches induction; `ReviewFixture.add_zero` invokes `Nat.add_zero` directly. Formalize the taught steps instead. Part (a)'s solution, which applies the identity on both sides, was a matching comparison. |
| Undergraduate accessibility | Opening paragraph; `sample:cancel` | Major / audience judgment | Localization is assumed without an introduction, and cancellation is stated without a motivating question. Replace the opening with a concrete cancellation problem at the reader's level. |
| Exercises | `sample:addition-b`; `sample:addition` | Major / coverage; minor / difficulty judgment | Part (b) has neither a written nor a Lean solution. Supply both; rate the direct computations as practice rather than an extended challenge. |
| Typesetting | `sample:cancel` (p. 1), `fig:cases` (p. 2), diagram heading (p. 1) | Major / reference and accessibility defects; minor / layout judgment | `Figure ??` points to an undefined label. Correct or remove the reference. The color-only caption cannot identify the gray swatches; label the cases directly. Remove the forced page break that separates the heading from the figure. |

## License

Original project material is available under the [MIT License](LICENSE).
Third-party materials retain their respective licenses. This is an independent
textbook project.
