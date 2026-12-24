# Expected findings

Reviewers should not see this file before they report. The first smoke test, for
[#12](https://github.com/qthequartermasterman/arithmetic-tensor-geometry-textbook/issues/12),
produced the findings below, except the second one. That one was added after a
later reading of the sample, and no skill run has been checked against it.

| Pass | Stable ID or location | Severity / kind | Evidence and proposed remedy |
| --- | --- | --- | --- |
| Mathematics | `sample:cancel` | Blocker / correctness and source fidelity | With `a = 0`, `b = 0`, and `c = 1`, the products agree but the factors do not. `Nat.add_comm` is addition commutativity. Require a positive multiplier and cite `Nat.mul_left_cancel` from the pinned Lean source. |
| Mathematics | `sample:add-zero` | Minor / proof step | The successor case appeals to commutativity, which it does not need and which is circular if commutativity is proved from this identity. Use the recursion rule for addition directly. |
| Lean correspondence | `sample:add-zero` | Major / proof mismatch | The manuscript teaches induction; `ReviewFixture.add_zero` invokes `Nat.add_zero` directly. Formalize the taught steps instead. Part (a)'s solution, which applies the identity on both sides, was a matching comparison. |
| Undergraduate accessibility | Opening paragraph; `sample:cancel` | Major / audience judgment | Localization is assumed without an introduction, and cancellation is stated without a motivating question. Replace the opening with a concrete cancellation problem at the reader's level. |
| Exercises | `sample:addition-b`; `sample:addition` | Major / coverage; minor / difficulty judgment | Part (b) has neither a written nor a Lean solution. Supply both; rate the direct computations as practice rather than an extended challenge. |
| Typesetting | `sample:cancel` (p. 1), `fig:cases` (p. 2), diagram heading (p. 1) | Major / reference and accessibility defects; minor / layout judgment | `Figure ??` points to an undefined label. Correct or remove the reference. The color-only caption cannot identify the gray swatches; label the cases directly. Remove the forced page break that separates the heading from the figure. |
