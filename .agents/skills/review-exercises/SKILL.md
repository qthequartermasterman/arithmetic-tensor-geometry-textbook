---
name: review-exercises
description: Review textbook exercise sets for quality, difficulty progression, solubility without Lean, and written and checked solution coverage for every subpart.
---

# Exercises and solutions

Read the exercise guidance in `docs/project-specification.md`, `book/AGENTS.md`,
and `lean/AGENTS.md`. Use the section's goals and the material available before
the set to judge what students can reasonably do. Report findings on exercises
and their solutions; discuss surrounding text only when it affects the work
students are asked to do.

1. Check that each problem and part is unambiguous and solvable without Lean.
   Identify unstated assumptions, dependencies on later material, and open
   questions presented as if they were solved exercises.
2. Compare the work required to the 1–5 difficulty scale. For a complete set,
   evaluate progression, variety, and coverage of the learning goals (the
   target is 10–20 per section). Do not apply a set-wide count to an excerpt.
3. Trace each part to its written solution and checked Lean solution, using the
   part and solution IDs and qualified declarations. Check that each requested
   proof, explanation, or computation is actually supplied. A parent exercise
   link alone does not establish subpart coverage. Send strategy discrepancies
   to the Lean correspondence pass.

For each finding report **stable ID or file:line | severity | kind | evidence |
proposed remedy**. Use `blocker` for an unsolvable advertised exercise,
`major` for missing solutions or substantial design gaps, and `minor` for
local improvements. Label difficulty and sequencing judgments as such.
Distinguish coverage defects from observed build failures, citing the actual
failure diagnostic if available. Note scope limits. Do not edit the PR.
