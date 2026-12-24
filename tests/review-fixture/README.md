# Review fixture

This sample is intentionally flawed. It tests the five review skills in
[`.agents/skills`](../../.agents/skills) and is excluded from the textbook and
companion builds.

Give `review-sample.tex` and `ReviewFixture.lean` to five fresh reviewers, one per
skill. Do not show them `EXPECTED.md`, which lists the intended findings. Compare
their reports with it afterwards.

From the repository root, build the sample with the project's Tectonic and check
its Lean file with the pinned toolchain:

```sh
out=$(mktemp -d)
python3 scripts/tectonic.py --keep-logs --outdir "$out" tests/review-fixture/review-sample.tex
(cd lean && lean ../tests/review-fixture/ReviewFixture.lean)
```

Both commands should succeed. The sample contains an intentionally undefined
reference, which Tectonic reports as a warning. The book build would reject it.
For the typesetting pass, supply the PDF and log from `$out` and view or print the
PDF in grayscale.
