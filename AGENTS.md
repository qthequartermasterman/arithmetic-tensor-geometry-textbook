# Working on Arithmetic Tensor Geometry

Read [the project specification](docs/project-specification.md) first. Follow
[book/AGENTS.md](book/AGENTS.md) for manuscript changes and
[lean/AGENTS.md](lean/AGENTS.md) for the companion. Read both when changing
mathematics or reviewing correspondence. This file applies throughout the repository.

## Before editing

- Check the branch, working tree and relevant issue. Preserve unrelated work.
  Use a focused branch and submit changes through pull request review.
- Use [Conventional Commits](https://www.conventionalcommits.org/en/v1.0.0/)
  for new commits and PR titles. Write subjects as `type(scope): summary`,
  with an optional scope. Use `feat` for additions, `fix` for corrections,
  and types such as `docs`, `test` or `ci` for the work they describe.
  For a squash merge, use a Conventional Commit subject for the final commit.
- The first milestone is a source survey and a teachable semester plan. Complete
  the survey before drafting chapters. Consult the author before adding a major
  prerequisite, extending the course, or committing to a long application proof.
- When delegating, prefer Terra or a less expensive model. Give each worker a
  bounded task, separate file ownership and the relevant sources. The lead
  integrates the work and checks it independently.
- Check primary sources at recorded revisions. Look for corrections and competing
  accounts. Keep BibTeX entries and precise locators with the research notes.
  Check licenses before incorporating third-party material.

## Changing mathematics

1. Identify the motivating problem, the prerequisites and the precise claim.
   Compare hypotheses, conventions and quantifiers with the source and Lean.
2. Give each object a stable ID independent of its printed number. Keep the
   manuscript, qualified Lean declarations, proofs, exercises, solutions and
   references in sync. Preserve IDs when moving material.
3. Map the steps of the written argument to the Lean argument. Review changes
   to either side against the other. Escalate a proposed proof shortcut for
   case-by-case review if it would hide the argument taught in the book.
4. Investigate disagreements. Mark unresolved items visibly pending in the
   draft, with a reason and issue reference. Never fill a gap with a placeholder
   proof or a new axiom. Every pending item blocks publication.

## Before handing off

- Run the available checks for the changes. When configured, run the same
  LaTeX, Lean, mapping and axiom checks as GitHub Actions. Review the built
  pages, references and mathematical correspondence separately. Until builds
  exist, check documentation links, paths and whitespace directly.
- In a pull request, list the relevant issues, affected IDs, exact checks and
  outcomes, unrun checks and remaining gaps. Distinguish source inspection
  from successful local verification. Never claim a build passed unless it ran.
- Request review of correctness, proof correspondence, undergraduate
  accessibility, exercises and typesetting as applicable. Each has a review
  skill in [.agents/skills](.agents/skills). Run one pass at a time and keep
  the reports separate.
- Keep draft releases on 0.x.y. Reserve 1.0.0 for the first publishable edition.
