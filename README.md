# Arithmetic Tensor Geometry

An advanced undergraduate textbook in development, with a LaTeX manuscript
and a planned Lean 4 companion.

How much does it cost to share an index among several points in the plane?
What changes if an approximation can include both a small numerical error and
an error divisible by a large power of two? Questions like these motivate
[arithmetic tensor geometry](https://github.com/openai/math/tree/main/preprints/Arithmetic-tensor-geometry-December-11-2026).

The book aims to help readers reconstruct the central proofs and understand
how they enter recent work in computational complexity and number theory.
It is one book that classes can take at different speeds, with a substantial
result every few chapters. Applications appear as soon as their tools do.

**Project status — foundations.** The initial survey and chapter plan are
under review. One pilot section, on how much wire a shared label needs, is
drafted with checked solutions to test the format.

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
| Establish the course | [Survey sources and Lean coverage](https://github.com/qthequartermasterman/arithmetic-tensor-geometry-textbook/issues/1) · [Plan the chapters](https://github.com/qthequartermasterman/arithmetic-tensor-geometry-textbook/issues/2) |
| Build the manuscript and companion | [LaTeX and BibTeX](https://github.com/qthequartermasterman/arithmetic-tensor-geometry-textbook/issues/3) · [Lean dependencies](https://github.com/qthequartermasterman/arithmetic-tensor-geometry-textbook/issues/4) · [GitHub Actions](https://github.com/qthequartermasterman/arithmetic-tensor-geometry-textbook/issues/5) |
| Verify and distribute | [Coverage and axiom checks](https://github.com/qthequartermasterman/arithmetic-tensor-geometry-textbook/issues/6) · [Versioned releases](https://github.com/qthequartermasterman/arithmetic-tensor-geometry-textbook/issues/7) |
| Test the teaching approach | [Review skills](https://github.com/qthequartermasterman/arithmetic-tensor-geometry-textbook/issues/12) · [Reader instructions](https://github.com/qthequartermasterman/arithmetic-tensor-geometry-textbook/issues/13) · [Pilot section](https://github.com/qthequartermasterman/arithmetic-tensor-geometry-textbook/issues/14) |

See the [project specification](docs/project-specification.md) for the audience,
teaching approach, source policy and verification requirements. The
[issue tracker](https://github.com/qthequartermasterman/arithmetic-tensor-geometry-textbook/issues)
also covers longer-term navigation and web features.

The [initial source survey](docs/source-survey.md) records revisions and formal
coverage. The [chapter plan](docs/chapter-plan.md) proposes a route through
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

The PDF is written to `book/build/main.pdf`. GitHub Actions runs both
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
The [repository skills](.agents/skills) cover mathematics and source fidelity,
Lean correspondence, undergraduate accessibility, exercises, and typesetting.
Give each reviewer the diff and relevant sources; for typesetting, also
provide the PDF and logs for the reviewed revision. Keep the reports separate.
These passes supplement the LaTeX, Lean, and correspondence jobs in CI;
they do not replace them.

Codex and GitHub Copilot look for skills in `.agents/skills`. Claude Code looks
in `.claude/skills`, which holds a symlink to each one. Edit the files in
`.agents/skills`, and add a matching symlink with each new skill. On Windows,
enable Git's symlink support before cloning.

The [review fixture](tests/review-fixture/README.md) is a deliberately flawed sample for
testing the skills.

## License

Original project material is available under the [MIT License](LICENSE).
Third-party materials retain their respective licenses. This is an independent
textbook project.
