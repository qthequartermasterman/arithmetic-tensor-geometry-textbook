# Core source-to-proof map — draft

The [semester plan](semester-plan.md) identifies the teaching goals. This note
maps them to the papers and Lean source at OpenAI revision
[`25d68c071b4859f800ddbe07a3d51f37830104d2`](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2).
The full survey and remaining correspondence are tracked in [issue #1](https://github.com/qthequartermasterman/arithmetic-tensor-geometry-textbook/issues/1).
BibTeX keys refer to [references.bib](../book/references.bib).

## Geometric target

`OpenAI2026Euclidean`, Theorem 1.1, [introduction, lines 28–58](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/intro.tex#L28-L58): for any field and real Hilbert space the paper claims a compatible price for placed tensors. It gives a wire its length and the shared-label tensor on nonempty finite S the price W(S) log₂ q for integer q ≥ 1. On a finite set of positive diameter, the price is W(S) times the logarithm of a spectral point; enlarging the site set preserves the price. For nonzero tensors it also asserts dependence on labeled distances and nonnegative homogeneity. Its normalized mean width is √(2π) times the expected maximum of the Gaussian linear functionals; a segment has its length, and a singleton has width zero. The rows below compare selected parts of the theorem with the Lean source.

| Step | Source-to-formal evidence | Outstanding work |
| --- | --- | --- |
| Construct compatible spectral prices | [Family 379 scope](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/docs/379.md) reports constructions over every field in each finite Euclidean dimension. | One planar construction is `OAI.LinearAlgebra.SpectralBooks.matrix_spectral_plane`, which gives a placement price making every finite tensor price jointly convex. Its proof uses a non-tree wire metric before passing to the plane. Check its connection to the manuscript's construction, compatibility and normalization. [Lean source](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/EveryField.lean#L62-L70). The paper's infinite-dimensional extension is outside the reported formal scope. |
| Identify the diagonal value | [`OAI.LinearAlgebra.SpectralBooks.SpectralPlacementPrices.flatDiagonalLaw_chart`](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/SpectralFlatLaw.lean#L98-L112) states that the price of the binary (two-valued) diagonal equals `meanWidth` for a nonempty finite subset of a convex chart in a finite-dimensional real inner-product space, mapped isometrically on that chart into the ambient space, assuming jointly convex binary diagonal prices and the ambient CAT(0) structure. Its proof supplies monotonicity, intersecting submodularity, joint convexity, pair equality and a triangle upper bound to `flatDiagonalLaw`. | Check the paper's Theorem 5.3 against the exact definitions, all typeclass assumptions, Gaussian normalization, and proof dependencies. The paper's law is W(S) log₂ q for every integer q ≥ 1; locate or prove the step from the binary diagonal to general q. This conditional identification alone does not construct the required prices. |
| Three planar sites | `OAI.LinearAlgebra.SpectralBooks.meanWidth_triangle` proves the Gaussian mean width is half the sum of the three distances, allowing repeated or collinear vertices. It integrates an identity expressing the range of three projections in terms of absolute pairwise differences. [Lean source](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/TriangleWidth.lean#L49-L78). | A written proof following this identity can track the Lean proof. A perimeter argument through directional projection angles would need a separate formal counterpart. |

## Arithmetic target and missing correspondence

`OpenAI2026Arithmetic`, [Theorem 1.1](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L217-L270), asserts compatible ordinary complex spectral functionals on nonempty finite subsets of the plane. For a shared label on nonempty I, the logarithmic value is Δ(I) log₂ d, where Δ is normalized mean width; on a set of positive diameter the functional is Δ(S) log₂ φ_S, with φ_S normalized, restriction-monotone, multiplicative and additive for direct sums with separate blocks at each point. Trivial factors may be added or deleted. The supremum P is over **all compatible systems on the whole plane**, not just a selected homogeneous system.

For a product Y of shared labels on S, every such functional gives w(Y) = Σ Δ(Iν) log₂ dν. If Y = Z + G + L, Z is entrywise in 2⁻ᵇℤ, G is entrywise in 2ᑫℤ, b ≥ 0 and q ≥ 1 are integers, and α = log₂(1 + 3‖L‖F/‖Y‖F), β = b/(b+q), with α+β < 1, the asserted bound is

> (1−α−β)(P(Y)−P(Z)) ≤ (α+β) diam(S) log₂ D_Y + Δ(S) log₂ 3,

where D_Y counts every entry, including zeros. The norm of G is unrestricted; L need not separately be divisible. [Corollary 1.2 and proof](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L278-L300) use bₙ/qₙ → 0 and relative Frobenius error → 0 to obtain lim inf P(Zₙ)/n ≥ w(Y); the subexponential sum-of-restrictions conclusion additionally uses the spectral direct-sum law. Matching Lean declarations for the full estimates remain open.

| Paper dependency | Inspected source and proof role | Formal status |
| --- | --- | --- |
| Modular preorder | [§5, definition and lemma](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L925-L970): for every ε > 0 and positive integer c, all sufficiently large n admit at most 2^(εn) copies, errors respectively divisible by 2^(cn) and bounded entrywise by 2^(−cn), and local dyadic map heights O(n). The height controls numerator magnitude as well as denominators; it is used in composition. | `BelowMod` is a related definition, not a confirmed match. See [the Lean statements found](#arithmetic-statements-found-in-lean). |
| Modular flats, Theorem 5.8 | [Statement and roadmap](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L1276-L1295): a modular spectral d-flat exists for every positive integer d. The paper assumes a first missing dimension, derives cube exclusion, uses the available k-flat to obtain a wire lower bound, then compression and routing to contradict it. [Part III](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L2526-L2575) starts from the modular line and tracks denominator and both precision bounds. | Full induction and its prerequisites have not been reviewed or matched to Lean. |
| High-precision intermediate | [Theorem 6.1](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L1483-L1507) uses an existing modular k-flat: for shared-label products with O(m) bits, a superexponentially accurate approximation with spectral bound cₘ has cₘ ≥ wₘ−o(m). Its two-error variant includes the denominator penalty Δ(S) log₂(2+hₘ), with no magnitude bound on the divisible error. | Statement inspected; proof review pending. A Lean statement exists, but [no proof was found](#arithmetic-statements-found-in-lean). |
| Two-error estimate, Theorem 8.1 | [Statement](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L2000-L2064): assume a modular k-flat; even D ≥ 2, Z in D⁻ᴮℤ and G in D^Qℤ entrywise, B ≥ 0, Q ≥ 1, and θ = 1−α−β > 0. It gives θ(w−Pₖ(Z)) ≤ αK_L+βK_G+Δ(S) h(θ,α,β). Here α = log₂(1 + 3‖L‖F/‖Y‖F), β = B/(B+Q), h is entropy in bits, K_A = max(0,Pₖ(A)−w) for A ≠ 0 and K₀ = 0. The theorem gives a common geometric upper bound χ. The proof uses probe wires, a lattice box and a boundary estimate to separate the two error contributions; see [§8 proof](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L2110-L2165). | Statement and initial proof strategy inspected; detailed proof review pending. A Lean statement exists, but [no proof was found](#arithmetic-statements-found-in-lean). |
| Theorem 8.1 → Theorem 1.1 | [Trace-bound specialization](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L2461-L2484) bounds K_L,K_G by diam(S) log₂ D_Y and entropy by log₂ 3. [Final proof](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L5535-L5555) invokes Theorem 5.8, extension of rational evaluations to complex tensors, compactness and the flat diagonal law. | The [family 382 scope](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/docs/382.md) says its Comparator statements do not cover general tensor bounds. It does not exclude supporting declarations elsewhere. Locate each candidate individually. |

### A matrix intermediate

[Theorem 2.1](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L432-L519) gives a concrete two-error cut-rank theorem. For a shared-label product Y, cut flattening rank r, Y = Z+G+E with Z entrywise dyadic of denominator 2ᵇ, G entrywise divisible by 2ᑫ, b ≥ 0, q ≥ 1, and ‖E‖F ≤ ε‖Y‖F for 0 ≤ ε < 1, its conclusion is

> rank of the cut flattening of Z ≥ (1−ε²)r [q−log₂(1+ε/√(1−ε²))]/(q+b).

The paper selects an identity block with small relative error, takes a nonzero minor, bounds it below by dyadic divisibility and above via singular values. The resulting estimate can be vacuous when the bracket is negative. Its [line-case application](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L2548-L2569) makes it a plausible intermediate pilot. It still needs a written-to-Lean proof and careful undergraduate pacing. [§2 explains](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L520-L582) why integrating cut ranks does not give the required maximum bound for sums; the matrix theorem does not prove Theorem 1.1.

A later [simultaneous adelic companion](https://github.com/openai/math/blob/82134501e62799757b9ca899d24403885c3dd1bf/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/paper.pdf) advertises a simultaneous functional and prime-indexed probability laws; its relation to these specific claims remains unchecked. A separately hosted [revised arithmetic manuscript](https://mathcommunity.github.io/oai-math-revised/papers/Arithmetic-tensor-geometry-December-11-2026/paper.pdf) appears in a narrow search, but its provenance, version and changes relative to the pinned source have not been established. Neither establishes a correction or independent verification. Bai's [reading notes](https://www.cs.columbia.edu/~baitian/writing/asymptotic-spectrum/2026-12-16-diary-01.html) are an independent exposition, not certification of these proofs. A complete corrections search remains pending.

## Proposed exact-network pilot

Work over a field with integer q ≥ 1. Put Δ₃(q) = Σᵢ eᵢ⊗eᵢ⊗eᵢ at the vertices of a unit equilateral triangle. The path network has one q-dimensional wire on each of two edges and dimension 1 on the third, with local linear maps at the three vertices. The middle site copies the common label, giving an exact realization at cost 2 log₂ q. For an arbitrary single wire network on the three sites with positive integral edge dimensions d₁₂, d₂₃, d₁₃ and local maps, prove each singleton flattening has rank at most the product of the dimensions crossing that cut. Since each singleton flattening of Δ₃(q) has rank q, multiplication of the three inequalities gives (d₁₂d₂₃d₁₃)² ≥ q³, hence total unit-edge cost Σ log₂ dᵢⱼ ≥ 3/2 log₂ q. The bound alone does not establish that any network attains it. This exact construction does not cover sums, approximation, or the arithmetic theorem.

### Proposed theorem for the first section

Let K be a field and q ≥ 1 an integer. Join three sites in pairs by edges of
positive integer dimensions d₁₂, d₂₃ and d₁₃, and give each site a linear map
to K^q from the **tensor product** of its two incident edge spaces. For example,
the map at site 1 has domain K^d₁₂ ⊗ K^d₁₃, of dimension d₁₂d₁₃. Suppose the contracted network equals
Δ₃(q). Then q ≤ d₁₂d₁₃, q ≤ d₁₂d₂₃ and q ≤ d₁₃d₂₃, and therefore

> log₂ d₁₂ + log₂ d₂₃ + log₂ d₁₃ ≥ (3/2) log₂ q.

The path network with dimensions q, q and 1 equals Δ₃(q) and costs 2 log₂ q.

The left side is the cost when every edge has length 1. The theorem concerns one
network and exact equality. It does not decide whether any network attains the
lower bound. The author still needs to agree this statement before the section
is drafted.

### Source map for the first section

Paper locators refer to the arithmetic manuscript. Upstream declarations are in
`OAI.LinearAlgebra.SpectralBooks`. They were read at the pinned revision and not
built for this review.

| Step | Source | Upstream Lean | What the book must supply |
| --- | --- | --- | --- |
| Tensors, grouping at a site, restriction | [§1, lines 168–175](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L168-L175) | `SiteTensor.Raw` and `Raw.Restricts` use an arbitrary finite coordinate type at each site and one matrix per site. [Source](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/SiteTensor/Raw.lean#L21-L43) | A coordinate definition, change of basis and small examples. |
| Shared label and wire | [§1, lines 177–187](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L177-L187): a wire is a shared label on two points. | `SiteTensor.Raw.diagonal` allows any finite label type and places it at every site. [Source](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/SiteTensor/Raw.lean#L69-L72) | Unit factors at sites outside the label's support. |
| Flattening and rank under local maps | [§2, lines 435–437](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L435-L437) | `Crossing.cutMatrix`, `cutMatrix_factor_of_restriction` and `cutMatrix_rank_le_of_restriction`, over a field with finite coordinate types. [Source](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/SiteFlattening.lean#L30-L65) | A proof by grouping the sum over crossing labels. |
| Rank of a product | [§2, lines 439–454](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L439-L454), by explicit identity blocks | `cutMatrix_rank_product`: flattening rank is multiplicative, through the Kronecker product. [Source](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/SiteFlatteningProduct.lean#L41-L45) | Not needed for three sites, where the network flattening factors directly. |
| Rank of a wire | Same calculation, any dimension | `Crossing.Wire.cutMatrix_rank_basisTensor`: 1 if the wire does not cross and `2 ^ e.width` if it does. Dimensions are powers of two. [Source](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/WireCutRank.lean#L62-L114) | Arbitrary positive dimensions. |
| Flattenings of Δ₃(q) have rank q | Special case of the calculation above | No separate match identified. | The identity block on columns with two equal labels. |
| Path network | [§3, lines 648–650](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L648-L650): equate the labels at each vertex of a tree. | No separate match identified. | The three local maps and a check of the contraction. |
| Combine three cuts and take logarithms | Developed for this book. The same example has half-perimeter price 3/2 in the paper. | None sought. | The whole step. |

Cut-rank bounds are standard. A classical reference for the general statement
has not been selected. The companion proof is
`ATG.Tensor.ExactNetwork`, described in the [Lean README](../lean/README.md). This
section is tracked in
[issue #14](https://github.com/qthequartermasterman/arithmetic-tensor-geometry-textbook/issues/14), together with the exposition, exercises, solutions and
correspondence review, which do not exist yet.

## Arithmetic statements found in Lean

The scope notes for family 382 cover only its Comparator statements, so the
pinned tree was searched directly. Paths are under
`lean/OAI/NumberTheory/Transcendence/`.

| Lean statement | Relation to the paper | What was found about its proof |
| --- | --- | --- |
| `TensorRate.Copy.High`, commented "6.1 with finite thresholds". [Source](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/TensorRate/Copy/Bounds.lean#L121-L132) | High-precision lower bound, Theorem 6.1 | No instance or proof found. |
| `TensorRate.Copy.Sharp` and `Barrier`, commented "8.1 and the trace estimate". [Source](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/TensorRate/Copy/Bounds.lean#L316-L344) | Two-error estimate, Theorem 8.1, and its trace specialization. `Barrier` assumes `AdmitsRationalPrice`. | No instance or proof found. `Correlation.of_prerequisites` takes `Barrier` as a hypothesis. |
| `TensorRate.Copy.Coordinate`, commented "8.5". [Source](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/TensorRate/Copy/Bounds.lean#L391-L408) | Coordinate consequence of the same estimate | No instance or proof found. |
| `PeriodRelations.TensorCost.Modular`. [Source](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodRelations/TensorCost/Modular.lean#L21-L36) | A planar two-error inequality for a given target and price | `ModularLaw.assemblyStep` derives it for a class of tiles from two hypotheses, `Sound` and `Relay.Principle`. [Source](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodRelations/ModularFlow/Inequality.lean#L233-L237) Whether both are proved was not established. |
| `Tensor.RobustPrice`. [Source](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Tensor/Robust/Spec.lean#L47-L66) | A related asymptotic obstruction with an ℓ¹ error and separate rates for denominators and divisibility | Proved by `RobustPrice.assemblyStep` from a block-obstruction hypothesis, then assembled. [Source](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Tensor/Robust/Final.lean#L422-L424) It is a different statement from Theorem 8.1. |
| `TensorRate.BelowMod`. [Source](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/TensorRate/Modular.lean#L21-L22) | Named for the modular preorder | Defined through `AsymptoticOrder`. Agreement with the paper's two-error definition has not been checked. |

These are formal **statements**. A class or structure records what would have to
be proved, and it does not count as a checked theorem. Matching the definitions
they use to the paper also remains open.

Searches covered the names of these interfaces together with instances,
theorems and constructors mentioning them, and files mentioning both Frobenius
norms and matrix rank, dyadic divisibility or cut-rank bounds. No matrix-level
counterpart of Theorem 2.1 was found. These were text searches, so a result
stated in other terms could have been missed.

## Theorem 2.1 as a first-semester destination

The proof in [lines 432–519](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L432-L519) was read step by step for this map.
No gap was found. Only step 3 has been formalized, and the proof has not been
independently reviewed.

| Step | Argument | Beyond the course baseline |
| --- | --- | --- |
| 1. Exact cut | The flattening of Y consists of N disjoint copies of I_r, after deleting zero rows and columns. | None after the first section. |
| 2. Choose a block | ‖Y‖F² = Nr, so some block has error E₀ with ‖E₀‖F² ≤ ε²r. | Averaging squared entries. |
| 3. Rank with a norm error | On the kernel of B = I_r − E₀, E₀ is the identity. Hence r − rank B ≤ ‖E₀‖F², and s = rank B ≥ (1−ε²)r. | The Frobenius norm in an orthonormal basis. |
| 4. Divisibility | Expand a nonzero s×s minor D of B by rows from Z₀ or G₀. Terms with more than R rows from Z₀ vanish, where R is the flattening rank of Z. When R ≤ s, the rest are multiples of 2^(q(s−R)−bR), so \|D\| is at least that number. | Multilinearity of determinants and minors. |
| 5. Size | \|D\| ≤ (1+ε√(r/s))^s, from a Frobenius bound and the arithmetic–geometric mean inequality for singular values. | Singular values. |
| 6. Combine | Take logarithms and use r/s ≤ 1/(1−ε²). | Separate cases: R > s, and a nonpositive bracket. |

Points a written proof should make explicit:

- The entries lie in the real or complex numbers, unlike the first section, which
  works over any field.
- In step 4 the exponent q(s−j)−bj decreases with the number j of rows from Z₀,
  because q + b > 0. This is why j = R gives the common divisor.
- In step 6 the bound s ≥ (1−ε²)r is used twice, which requires a positive
  bracket. If the bracket is nonpositive, the claim is just R ≥ 0. If R > s, use
  that the fraction is at most 1.
- Step 5 can instead use Hadamard's inequality on the rows, followed by the
  arithmetic–geometric mean inequality. This avoids singular values. It departs
  from the paper's argument, so the choice needs the author's approval and must
  be the same in the text and Lean.

**Recommendation.** Make Theorem 2.1 the arithmetic destination of the first
semester, with the planar two-error theorem as a guided reading. Its proof uses
elementary linear algebra, both kinds of error have a visible role, and it needs
neither spectral functionals nor modular flats. The estimate is five class
hours: one for steps 1–2, one for step 3, one and a half for step 4, one for
steps 5–6 and half an hour for a worked example. That is a judgment from the
length of the argument, not a classroom measurement.

The recommendation depends on a checked Lean proof. Only step 3 has one so far:
`ATG.Tensor.RankStability`, described in the [Lean README](../lean/README.md#rank-under-a-small-error). A
name search of the pinned Mathlib found no determinant form of Hadamard's
inequality. Upstream has `norm_det_le_prod_row_norm` for complex square
matrices. [Source](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/SiegelZeros/EntireFunctions/Hadamard.lean#L18-L19)
The [semester plan](semester-plan.md#arithmetic-checkpoint) gives the checkpoint
and the fallback.

## Evidence and remaining work

The mathematical map is based on the pinned Euclidean introduction, the arithmetic
LaTeX source and selected Lean declarations. The modular definition
`OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.BelowMod` and associated
`ModularLaws` fields are related source leads. Several comparisons are fields of
a typeclass, so their use requires an instance or proof of the relevant
hypothesis. Trace these before identifying them with the paper's modular
preorder. [Lean source](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/TensorRate/Modular.lean#L20-L74).

The focused build imported both `flatDiagonalLaw_chart` and
`meanWidth_triangle` under the matching Lean and Mathlib pins. Lean reported
only `propext`, `Classical.choice` and `Quot.sound` for each. See the
[Lean build notes](../lean/README.md) for the build recipe and size. The detailed arithmetic proof,
subsequent corrections and their written-to-formal correspondence remain
subject to review. The exact-network section and the
Theorem 2.1 destination remain proposals for the author to decide.
