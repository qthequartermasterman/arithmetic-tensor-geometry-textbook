---
name: review-mathematics
description: Review textbook pull requests for mathematical correctness and source fidelity, including missing hypotheses, invalid proof steps, and inaccurate attribution.
---

# Mathematical correctness and source fidelity

Read `docs/project-specification.md`, `book/AGENTS.md`, and `lean/AGENTS.md`.
Review changed claims and arguments, including affected downstream uses.
Report only correctness and source-fidelity findings; leave other concerns
to their passes.

1. Compare domains, hypotheses, quantifiers, definitions, and conclusions
   against what the proof uses. Try boundary cases or small counterexamples
   when a hypothesis looks too weak.
2. Check each substantive step, including both directions of equivalences,
   uses of black boxes, and whether examples meet the stated assumptions.
   Identify which inference cannot be justified before flagging a proof gap;
   a valid step that could use more explanation is an exposition issue.
3. Follow citations to the primary source at the recorded revision and exact
   locator. Translate conventions; distinguish original contributions,
   classical results, and textbook adaptations. If a source is unavailable,
   report what remains unverified rather than claiming a mismatch.
4. Propose a local correction, or a visible pending notice and tracking issue
   if the stronger claim cannot yet be justified. Do not silently narrow it.

For each finding report **stable ID or file:line | severity | kind | evidence |
proposed remedy**. Put the most consequential findings first. Use `blocker`
for a false claim or invalid central argument, `major` for a substantive gap,
and `minor` for a local improvement. Distinguish evidenced defects and
judgment calls from build failures; call something a build failure only with
a failing CI job or command and a diagnostic. Report unverified items and
scope limits separately. Do not edit the PR.
