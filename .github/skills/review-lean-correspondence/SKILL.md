---
name: review-lean-correspondence
description: Review textbook pull requests for agreement between written statements and proofs and their checked Lean counterparts, even when both builds pass.
---

# Lean correspondence

Read `docs/project-specification.md`, `book/AGENTS.md`, and `lean/AGENTS.md`.
Start with changed manuscript IDs and Lean declarations and follow affected
counterparts and dependencies, including exercises, parts, and solutions.

1. Resolve each ID to the qualified Lean name, or locate the visible pending
   notice and tracking issue. Compare the elaborated statement with the text,
   including implicit assumptions, domains, quantifiers, and conclusions.
2. Map each substantive written step to a Lean construction, intermediate
   result, or dependency. Follow helper declarations as needed. Check both
   directions and any explicit witnesses or inverse identities. Allow finer
   formal bookkeeping; flag a shortcut that hides the taught strategy even
   if Lean compiles. Allow a cited black box when both arguments invoke the
   same checked result with matching hypotheses.
3. Read available CI correspondence and axiom-audit results as separate
   evidence. A resolved name, successful audit, or compiling proof is not
   evidence of argument fidelity. Record any check you could not verify.

For each finding report **stable ID or file:line | severity | kind | evidence |
proposed remedy**. Cite both written and Lean locations when available. Use
`blocker` for an invalid claimed verification (such as a different statement),
`major` for a substantive proof mismatch, and `minor` for local traceability
issues. Separate correspondence defects and judgment calls from observed
build failures, citing the failing CI job or command and diagnostic for the
latter. Do not edit the PR.
