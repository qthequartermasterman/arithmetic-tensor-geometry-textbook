# Initial source survey

**Initial survey.** Follow-up is tracked in issue [#1](https://github.com/qthequartermasterman/arithmetic-tensor-geometry-textbook/issues/1). The survey records preprint claims and the Lean statements inspected so far. A focused local build and axiom audit covered `flatDiagonalLaw_chart` and `meanWidth_triangle`; see the [Lean build notes](../lean/README.md#focused-upstream-import). Full proof review, and local builds and axiom audits of the other results, remain open.

The [core proof map](core-proof-map.md) records the precise planar estimates and
selected proof dependencies from the later pinned source inspection.

## Editions and evidence

The principal snapshot is OpenAI's repository at commit [`0a7d702ba75db81ba09de7600adeefcd637588c1`](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1), which contains the November 24 and December 11 editions and the formalization notes cited below. These sources record a historical snapshot. A later snapshot [`82134501e62799757b9ca899d24403885c3dd1bf`](https://github.com/openai/math/tree/82134501e62799757b9ca899d24403885c3dd1bf) records a December 14 companion. OpenAI describes its collection as [research outputs at different stages of verification](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/README.md). Bibliography keys below are in `book/references.bib`.

| Source and exact locator | Role and teaching dependency | Formal status to investigate |
| --- | --- | --- |
| `OpenAI2026Euclidean`, Theorems 1.1 and 5.3; [paper](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf), [source introduction](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/intro.tex) | Existence of compatible spectral prices and diagonal normalization. Mean width gives segment length and, in the plane, half the perimeter. Requires asymptotic spectrum, compatibility and substantial geometric construction; do not present this as a consequence of elementary cut-rank calculations alone. | [Family 379](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/379.md) reports finite-dimensional prices over every field. Its mean-width statement has a finite-dimensional convex Euclidean chart in a CAT(0) space and joint convexity assumptions; infinite-dimensional Hilbert extension is outside its stated formal scope. Locate and compare individual declarations and proofs before reuse. |
| `OpenAI2026Arithmetic`, Theorem 1.1, (1.1), Corollary 1.2 and Theorems 5.8, 8.1; [paper](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf) | Theorem 1.1 combines planar spectral functionals with a two-error inequality. Its proof invokes a modular spectral plane and Theorem 8.1, not merely exact geometric prices. The norm error and divisibility error have different hypotheses. A dyadic denominator bound and a congruence bound both matter. | [Family 382](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/382.md) explicitly says its Comparator statements do **not** cover the general tensor bounds or adelic comparison of Hodge filtrations. This does not prove that no relevant supporting lemma exists; locate and inspect any proposed declaration individually. |
| `OpenAI2026Arithmetic`, §1.3 and later adelic comparison | Field trace illustrates why several embeddings and local sizes interact. Number fields, completions, normalized absolute values, trace and product formula are prerequisites; the general theorem goes well beyond a scalar trace example. | Precise theorem-to-declaration matching and assumptions remain pending. The independent reviewer must compare all quantifiers and normalizations. |
| `OpenAI2026Simultaneous`, [December 14 edition](https://github.com/openai/math/blob/82134501e62799757b9ca899d24403885c3dd1bf/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/paper.pdf), abstract | Later companion describes a simultaneous geometric functional and probability laws at primes for all tensors and positive scales. Treat as a subsequent research claim, not an automatic correction or replacement of the December 11 theorem. Exact theorem and dependence comparison pending. | No matching declaration or build checked. |
| `OpenAI2026ERH`, [December 11 paper](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf); [family 384 scope](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/384.md) | Application overview: the paper claims a critical-line result for Dedekind zeta functions. Analytic continuation, zeta functions, explicit estimates and the comparison argument require major additional work. The application statement is not the construction of ATG itself. | Family 384 links the `ExtendedRiemannHypothesis.lean` Comparator statement. A [separate reported kernel and Comparator check](https://github.com/mrubinst/openai-erh-lean-check/blob/main/index.html) is evidence about the checked formal endpoint, not an independent review of every paper proof or of all textbook correspondences. Exact declaration, imports, assumptions and identification with the textbook statement remain pending. |
| `OpenAI2026Matrix`, Theorem 1.1 and §1.3; [paper](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026/paper.pdf); [family 379](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/379.md) | The claimed 9/4 exponent involves the tripod geometry and additional compression arguments, not simply the planar triangle price. Teach matrix multiplication tensors, local restrictions and basic rank bounds as the core application; present the claimed exact exponent as an overview. | Upstream describes a formal square exponent endpoint, for division-free formal polynomial identities over each field, and a division result; it says the finite-size nonscalar gate bound is unformalized. Compare the model and hypotheses before identifying the formal and written claims. The separately inspected declaration appears below. |

Bai's [independent reading notes](https://www.cs.columbia.edu/~baitian/writing/asymptotic-spectrum/2026-12-16-diary-01.html)
provide another exposition of spectral points. Bryant and Tupper's December 21
preprint reformulates key geometric notions in terms of spectral diversities
and gives a three-point expression for the matrix multiplication exponent.
Compare its proof with the manuscript and formal statements before adopting it
as a separate route. [`BryantTupper2026SpectralDiversities`](https://arxiv.org/abs/2612.34058v1).
The [independent arithmetic survey](https://github.com/bmryggdrasil/goldbach-research/blob/main/literature/classic-survey/digests/openai-2026-arithmetic-tensor-geometry.md)
reports selected checks. A complete corrections search remains open.

## First section and arithmetic destination

The proof map records the [proposed first theorem](core-proof-map.md#proposed-theorem-for-the-first-section)
with a [source for each step](core-proof-map.md#source-map-for-the-first-section),
the [arithmetic statements found in Lean](core-proof-map.md#arithmetic-statements-found-in-lean)
and a recommendation on [Theorem 2.1](core-proof-map.md#theorem-21-as-a-first-semester-destination).
Lean files at the pinned revision state versions of Theorems 6.1 and 8.1. No
proof of either was found, so their formal status remains open.

## Earlier foundations

Strassen's asymptotic spectrum supplies the algebraic setting for the spectral
axioms. Cite `Strassen1988Spectrum` when introducing this background.
[Strassen, 1988](https://doi.org/10.1515/crll.1988.384.102).

Bryant and Tupper use normalized mean width of convex hulls to assign a value
to finite point sets. Their construction is relevant to the geometry of the
diagonal valuation. Cite `BryantTupper2014Diversities` when introducing that
geometric quantity and check the normalization in each source.
[Bryant and Tupper, 2014](https://dmtcs.episciences.org/articles/2080).

## Verified source locators

The following declaration names and statements were inspected at the pinned
upstream revision `25d68c071b4859f800ddbe07a3d51f37830104d2`. This records source
inspection. Full builds, transitive axiom audits and proof correspondence
review are separate checks.

| Item | Lean declaration and what the statement establishes |
| --- | --- |
| Diagonal price on a convex chart | `OAI.LinearAlgebra.SpectralBooks.SpectralPlacementPrices.flatDiagonalLaw_chart` takes jointly convex diagonal prices in a CAT(0) metric space, an isometric map on a convex chart in a finite-dimensional real inner product space and a nonempty finite subset of the chart. It identifies the diagonal price of the image with normalized mean width. Its proof supplies monotonicity, intersecting submodularity, chart convexity, pair equality and a triangle upper bound to the abstract flat law. [Lean source](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/SpectralFlatLaw.lean#L98-L112) |
| Square matrix multiplication exponent | `OAI.LinearAlgebra.SpectralBooks.square_exponent` gives `formalOmega F 1 1 1 = (9 : ℝ) / 4` for any field. The proof uses an equality between the formal circuit exponent and the rank model before invoking the exponent result in that model. [Lean source](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/ExactExponent.lean#L10-L12) |
| Dedekind zeta zeros | `OAI.NumberTheory.ERH.extended_riemann_hypothesis` takes an arbitrary number field and proves the formal extended hypothesis via a characterized continuation of its zeta function. Verify the continuation predicate and the strip and zero quantifiers before using the statement in the manuscript. [Lean source](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean#L221-L252) |

See the [semester plan](semester-plan.md) for the order in which these
arguments could be taught. The first proof milestone is a cut-rank lower bound
for an exact wire network. The comparison that allows both real error and
divisibility error is the later target. For the latter, locate a tractable
checked case before committing to its use in the first-semester text.

## License and outstanding work

The upstream repository identifies its [license as Apache-2.0](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/LICENSE). Verify file-specific notices and attribution requirements before reusing code, text or diagrams; this survey paraphrases descriptions. Check primary classical sources and later versions, exact theorem hypotheses, complete proofs, Lean declarations and transitive axioms; add issue references for each unresolved mismatch. Source inventory is not a completed mathematical or pedagogical review.
