---
name: review-undergraduate-accessibility
description: Review textbook pull requests from a mature undergraduate reader's perspective, identifying hidden prerequisites, missing motivation, and hard-to-follow exposition.
---

# Undergraduate accessibility

Read the reader baseline in `docs/project-specification.md` and the teaching
guidance in `book/AGENTS.md`. Assume proof experience, not Lean experience.
Read a changed passage with the material available to a student before it.
Report barriers to understanding the exposition; leave correctness,
exercise design, and PDF accessibility to their own passes.

1. Identify the problem or example that motivates each new result. Check that
   it precedes the statement and that the proof returns to the original
   question. A heading or an application mentioned later is not motivation.
2. Locate the first use of each non-baseline idea or notation. Check for an
   earlier introduction or a just-in-time review, with an explicit reference
   and skip prerequisites where appropriate. Identify exactly where the
   student would get stuck.
3. Check that longer proofs explain the strategy and unfamiliar transitions,
   and that examples and nonexamples clarify the choices. Prefer targeted
   explanations to adding major prerequisites; flag substantial expansions
   for consultation.

For each finding report **stable ID or file:line | severity | kind | evidence |
proposed remedy**. Use `blocker` when essential material is unusable by the
intended reader, `major` for a significant barrier, and `minor` for polish.
Label audience and pacing judgments as such and explain the reader impact.
Do not treat them as build failures; report any observed build failure
separately with its diagnostic. Note scope limits. Do not edit the PR.
