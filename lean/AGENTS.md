# Lean companion guidance

Build the Lean 4 companion as a pedagogical counterpart to the textbook for advanced undergraduate readers. Keep names, notation, hypotheses, and organization aligned with the text. Explain non-obvious formalization choices and preserve mathematical meaning when adapting informal language to Lean.

## Traceability

Give every object, definition, example, claim, counterexample, remark, exercise, exercise part, and solution a stable identifier visible in the text. Maintain a correspondence that maps each identifier to a precise, fully qualified Lean declaration. For an item with several formal components, list every relevant declaration and identify its role. Formalize mathematical assertions in remarks. For an open question, encode the statement without asserting a proof. Record the location of the written item and any mismatch or pending work. Do not silently omit an item because it is informal.

## Proofs and dependencies

Prefer faithful reuse of Mathlib or a pinned version of openai/math where appropriate. Develop foundational proofs independently when that makes the mathematics more instructive. Record the exact source and version of external results and the fully qualified Lean declaration used. A legitimately cited external theorem is acceptable when its exact Lean reference and hypotheses have been checked.

The written and Lean proofs must follow the same strategy and agree on intermediate results, constructions, assumptions, and dependencies. Apply this requirement to exercises and their solutions as well. When one proof changes, review its counterpart and the correspondence. Explain any necessary difference explicitly and resolve substantive discrepancies before publication.

Never use `sorry`, `admit`, other placeholders or new axioms in the companion. Track unfinished proofs in the draft record. Audit transitive dependencies for axioms and placeholders, including imported results, and document the findings and any accepted standard foundations. Drafts may mark work explicitly as pending, but every pending item blocks publication. Record actual checks and their outcomes. Do not invent build commands, workflows, tool availability, or verification results.

## Review checklist

- Check every text identifier against its qualified declaration and confirm that the statement, assumptions, and mathematical content match.
- Match each mathematical step to the corresponding construction, lemma or dependency, including in exercise solutions. Allow finer-grained bookkeeping in Lean. Compilation alone does not establish correspondence.
- Check external citations, pinned versions, exact Lean references, and hypotheses against their sources.
- Compile using the project's documented, available procedure and audit transitive dependencies. Record the commands actually run and their results.
- Resolve discrepancies, placeholders, unexplained assumptions, and pending items before publication.
