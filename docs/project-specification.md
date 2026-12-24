# Arithmetic Tensor Geometry · Project specification

## What the book should accomplish

A reader who works through this book should be able to reconstruct the central
proofs of arithmetic tensor geometry (ATG), explain why the key constructions work
and recognize how the theory enters recent results. Plan **one book that
instructors can stop at several points**. A class covers between half a chapter
and one and a half chapters a week, so fourteen weeks must end on a substantial
result at any of those speeds. The [chapter plan](chapter-plan.md) sets the order.
Its route for the fastest classes is still provisional.

Develop the theory through questions that give students a reason to want the next
idea. Spread applications through the book, each as soon as its tools are
available, in sections that an instructor can skip. For example,
a student interested in the extended Riemann hypothesis should be able to identify
which part of an argument uses ATG and which part needs additional number theory.
Distinguish an overview of an application from a complete proof. Consult the
author before changing the main results of the chapter plan, adding a substantial
prerequisite or taking on an application that would require a long detour.

## Readers and prerequisites

Assume mature undergraduates comfortable reading and writing proofs. The working
baseline includes the following subjects.

| Prior study | How to use it |
| --- | --- |
| Calculus through multivariable calculus, one or two terms of real analysis, differential equations, probability and statistics | Use standard techniques. Refresh less familiar estimates and convergence arguments when they first matter. |
| Proof-based linear algebra, discrete mathematics and one or two terms of abstract algebra | Assume familiarity with finite-dimensional spaces, linear maps, groups, rings and fields. Review Galois theory before relying on it. Develop tensor products and multilinear algebra. |
| Introductory computer science and a sophomore algorithms course | Refresh asymptotic notation and basic complexity classes. Develop specialized complexity measures. Keep optional Python examples accessible to a first-course programmer. |

Assume no experience with Lean, formal verification or metamathematics. Put
widely shared foundations in preliminary chapters. Introduce specialized
background close to its first use, with a short description of what a reader
must already know to skip the review. When a peripheral theorem would require
a disproportionate digression, state the precise version used, explain its
role, cite a proof and identify the checked Lean declaration.

## How to teach a section

Use clear, professional prose in the spirit of Axler’s *Linear Algebra Done
Right* and Hartshorne’s *Geometry: Euclid and Beyond*. Springer’s *Undergraduate
Texts in Mathematics* is a benchmark for audience and presentation. This is an
independent project.

1. Open with a question a reader can engage with. Invite a computation, an
   example or a conjecture before resolving the difficulty.
2. Always motivate a result **before** stating it. Explain the obstacle, why
   the conclusion is plausible and what it will let the reader do. Put a
   definition before or after an example according to what is clearer locally.
3. State assumptions precisely. Precede long arguments with a proof strategy.
   Make unfamiliar intermediate steps explicit. Show how the argument answers
   the original question.
4. Reuse instructive examples as the theory develops and introduce new ones
   that test its limits. Highlight misconceptions, failed approaches and
   counterexamples when they illuminate the hypotheses.
5. End every section with exercises. Place any section recap before them.

Give chapters learning objectives, a dependency diagram, a summary, historical
context and further reading. Use diagrams when they explain something the
notation leaves obscure. Design for digital reading and print. Use color only
where it adds information, with labels or patterns that also work in grayscale.

### Exercises and solutions

Aim for **10–20 exercises per section**, with more practice at difficult or
central points. Mix computations, proofs, constructions, counterexamples,
diagnosis of errors and conceptual explanations. Use a consistent difficulty
scale from 1 (direct practice) through 2 (application), 3 (independent proof),
4 (synthesis) and 5 (extended challenge). Include guided projects where useful.
Identify genuinely open questions separately from exercises with known answers.

Every exercise and subpart must be solvable without Lean. Supply a clear formal
statement, a written solution and a checked Lean solution following that argument.
An exercise and solution may share a declaration when its type records the problem
and its proof supplies the solution. Preserve separate references to both. If a
later argument uses an exercise, make that dependency explicit. Decide on hints,
solution placement and optional student files after testing a complete section.

## Evidence and attribution

Before drafting chapters, survey the [OpenAI manuscripts](https://github.com/openai/math/tree/main/preprints),
[Lean catalogue](https://github.com/openai/math/blob/main/lean/formalization.yaml),
underlying proofs, corrections and independent work. Recheck the relevant sources
as each chapter develops. A catalogue entry for an application does not establish
which intermediate statements have been checked.

- Record BibTeX keys, editions, immutable source revisions, precise theorem
  numbers or page locators, relevant declarations and verification evidence.
  Distinguish classical results, the original contributions of each source,
  later refinements and arguments developed for this book.
- Explain changes of notation and give the translation to the original
  conventions. Compare domains, quantifiers, hypotheses, conclusions and
  definitions before identifying two results.
- When sources disagree, record exactly what the checked statement establishes.
  Investigate the discrepancy and keep the stronger or different claim pending
  until resolved. Never silently change a hypothesis to obtain a match.
- Respect licenses and retain required attribution. The repository’s MIT license
  covers original project material. Check permissions separately for third-party
  text, diagrams, code and other materials.

## The formal companion

Lean is primarily a verification resource for reviewers. Readers can use the
book without opening it. The preface should explain how to find a declaration in
the matching edition and reproduce the build. Include selected excerpts only
when they aid understanding. A Lean primer is optional.

### Finding a proof

Every mathematical object has a stable identifier independent of chapter order.
Display that ID and the fully qualified Lean name beside the numbered object.
For a claim within prose, put the reference beside the claim. Cover definitions,
constructions, theorems, lemmas, propositions, corollaries, examples,
counterexamples, mathematical assertions in remarks, exercises, subparts,
solutions and appendices. Identify the precise imported definition when reusing
one. An open question can have a formal statement without claiming a proof.

For example, a future entry might read **Theorem 12.4.3** ·
`thm:restriction-trans` · `ATG.Tensor.restriction_trans`. These names are
illustrative. If it moves to another chapter, its printed number changes while
the stable ID continues to locate the same result. Record the original source
locator separately. For an argument with several declarations, identify the
main declaration and how its supporting lemmas fit together.

### Checking the argument

Prefer pinned Mathlib and OpenAI definitions and results when they match.
Develop educational proofs independently where that best serves the reader.
Use descriptive names, intermediate lemmas and comments explaining non-obvious
choices. Compare both proofs for the same strategy, intermediate results,
constructions and logical dependencies. Routine algebra, coercions and other
formal bookkeeping can be more granular in Lean.

For example, if the text proves both directions of an equivalence by constructing
inverse maps, the reviewer should locate those maps and both inverse identities
in Lean. Merely invoking a library equivalence would leave that argument
unchecked. Discuss such shortcuts individually. An explicitly cited external
result may be invoked directly on both sides.

### Draft and release status

| Status | Required evidence |
| --- | --- |
| Pending | A visible draft notice at the object, the missing work and a tracking issue. Include any planned name as provisional. |
| Compiled | The exact declaration builds against recorded dependencies and passes the axiom audit. Review of the written statement and argument may still be outstanding. |
| Reviewed | The statement, argument, sources and dependencies have also been compared with the manuscript. |

Keep missing work in the draft record. Never use `sorry`, `admit`, a new axiom
or an unproved substitute to make the companion compile. Audit transitive
dependencies, including imported proofs, against the documented standard Lean
foundations. Revisit review status when a proof, statement or dependency changes.
All pending items and incomplete reviews block a publishable edition.

## Development and delivery

Use focused branches and pull requests. Change the manuscript and its formal
counterpart together when possible. Review mathematical correctness, proof
correspondence, accessibility to the target reader, exercises and typesetting
separately. Record actual checks, unresolved decisions and gaps in the review.
Use [Conventional Commits](https://www.conventionalcommits.org/en/v1.0.0/)
for commit subjects and pull request titles so release tooling can classify
changes. Use the same convention for the final commit when squash merging.

The following are requirements for the planned pipeline.

- Pin the toolchains and dependencies and document reproducible local commands.
  On every pull request and push to main, GitHub Actions must independently
  compile the complete LaTeX book with bibliography and the Lean companion
  including all solutions. Retain the review PDF and useful diagnostics.
- Check cross-references, citations, coverage, declaration resolution and
  transitive axioms. Report explicit pending items in draft builds. Review the
  mathematical correspondence by reading both arguments.
- Use semantic versions. Keep drafts on **0.x.y**, including the first full
  draft. Reserve **1.0.0** for the first publishable edition. For each release,
  distribute matching LaTeX and Lean sources and PDF files on GitHub, with
  dependency revisions and known draft gaps. Require successful checks, complete
  review and zero gaps for a publishable release.

The [issue tracker](https://github.com/qthequartermasterman/arithmetic-tensor-geometry-textbook/issues)
records implementation work. Clickable proof links, reverse links, a searchable
index, generated dependency views and a future website are enhancements. Visible
identifiers and precise Lean references are required from the first section.
