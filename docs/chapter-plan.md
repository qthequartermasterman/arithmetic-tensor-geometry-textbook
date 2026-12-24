# Chapter plan

This is one book, not one book per semester. Instructors choose how far to go.
Expect a class to cover between half a chapter and one and a half chapters a
week, so fourteen weeks reach somewhere from chapter 7 to chapter 21. The plan
therefore puts a substantial result every few chapters, the first by chapter 7.
A class that needs more time can take the [slower semester](#a-slower-semester),
which ends with chapter 4.
The route past chapter 15 is provisional.

This is a working draft. Chapter boundaries, order and pacing will change as
chapters are written and taught. The [source survey](source-survey.md) records
editions and formal coverage. The [proof map](core-proof-map.md) compares the
main theorems with their sources and Lean.

## The question that runs through the first half

**What does it really cost for three people to share a message?**

The three people stand at the corners of a triangle with sides of length one.

| Chapter | What the reader learns about the question |
| --- | --- |
| 1 | A path of two cables costs 2 per bit. No single exact network costs less than 3/2 per bit. |
| 2–3 | The reason is general: a cut limits what any network can carry. |
| 4 | For very long messages, networks come as close to 3/2 as we like. |
| 5 | Could adding networks together beat 3/2? With enough of them, yes: a label with q values is a sum of q tensors that need no cable at all, and a cut shows that q are needed. But cuts do not give the cost 3/2 for a sum, because the summand with the largest rank can change from cut to cut. We need one price that sees the whole triangle. |
| 6 | 3/2 is half the perimeter of the triangle. |
| 7 | That is no accident. Any price system with suitable geometric properties must charge exactly half the perimeter per bit. So a sum of fewer than exponentially many networks cannot beat 3/2 in the long run. |

Each tool should arrive because the previous one was not enough. Chapters 1–6
should never read as a list of prerequisites.

## Chapters

Applications marked ★ are the ones to write first.

| Ch. | Topic | Main result | Application |
| --- | --- | --- | --- |
| 1 | Sharing a label | Cost bound for one exact triangle network | Three people and their cables |
| 2 | Tensors, local maps and networks | Restriction is transitive, and contraction does not depend on the choice of bases | ★ Strassen's seven multiplications |
| 3 | Cuts and rank | Cut bound for any network | Two kinds of three-way quantum entanglement, the GHZ and W states |
| 4 | Many copies | Triangle networks approach 3/2 per bit | From one 2 × 2 identity to a fast algorithm for large matrices |
| 5 | Price systems | Strassen's axioms, and the price of a sum of networks | ★ Cap sets |
| 6 | Perimeter and mean width | Half-perimeter formula in the plane | Measuring length with random lines, and wire-length estimates in chip design |
| 7 | Geometry forces the price | **In the plane, a shared label costs half the perimeter of its convex hull per bit** | The long-run cost for the three people, for sums of subexponentially many networks |
| 8 | Higher dimensions | The same theorem with mean width | Four people at the corners of a tetrahedron |
| 9 | From set families to shared labels | Comparison of independent and shared labels | Sunflowers in small families |
| 10 | Testing equality cheaply | ★ **Sunflower theorem for a fixed number of petals** | The chapter is itself an application |
| 11 | Two kinds of error | **Rank bound with a small error and a divisible error** (Theorem 2.1 of the arithmetic paper) | Certifying a lower bound on rank from rounded data |
| 12–14 | Prices that tolerate errors | **Two-error bound for sums of subexponentially many networks** | One worked approximation, improved in each chapter |
| 15 | Number fields and traces | **Transfer of rank between places** (the rank case, Theorem 16.5, of the arithmetic paper's Theorem 16.4); the planar version is an extension, pending | Why algebraic numbers resist good rational approximation (optional section) |
| 16+ | Independent topics | One per chapter | Matrix multiplication exponent, circuit lower bounds, why price systems exist, the road to the Riemann hypothesis |

The section already in the book covers chapter 1 and introduces parts of 2 and 3
for three sites. Decide whether to split it once chapter 2 is drafted.

### Rules for every chapter

- End with a result worth stopping on.
- Include one core example, small enough to compute by hand. It motivates the
  chapter and is not optional.
- Put the application in a marked section near the end. No later chapter may
  depend on it, so an instructor can skip it.
- After each main result in bold, give a one-page recap: what was proved, what
  was assumed and what comes next. This also serves a review week in a second
  course.
- Label each theorem as **classical**, **recent** or **arranged for this book**,
  with its source and its Lean status.

## Dependencies

Solid arrows are required. The dashed arrow gives motivation only.

```mermaid
flowchart TD
  C1[1 Sharing a label] --> C2[2 Tensors and networks]
  C2 --> C3[3 Cuts and rank]
  C3 --> C4[4 Many copies]
  C4 --> C5[5 Price systems]
  C5 --> C6[6 Perimeter and mean width]
  C6 --> C7[7 Geometry forces the price]
  C7 --> C8[8 Higher dimensions]
  C7 --> C9[9 Set families]
  C9 --> C10[10 Sunflowers]
  C3 --> C11[11 Two kinds of error]
  C7 --> C12[12-14 Error-tolerant prices]
  C11 -.-> C12
  C11 --> C15[15 Number fields]
  C12 -.->|planar extension only| C15
```

The same information in words:

- Chapters 1 to 7 each need the one before.
- Chapters 8 and 9 each need chapter 7, and chapter 10 needs chapter 9.
- Chapter 11 needs chapter 3.
- Chapters 12–14 need chapter 7. Chapter 11 motivates chapter 12 but is not
  required.
- Chapter 15 needs chapter 11. Chapters 12–14 are needed only for the planar
  extension at the end of chapter 15, which is pending.
- The independent topics from chapter 16 on will state their own needs.

Two consequences help with pacing. Chapter 11 can be taught any time after
chapter 3. Chapter 8 can be skipped on the way to sunflowers, whose proof for a
fixed number of petals uses only the plane. Chapter 15's main theorem can
follow chapter 11 directly. The needs of chapters 12–14, and of the planar
extension in chapter 15, are provisional.

## Pacing for instructors

These are **provisional estimates**, based on a fourteen-week semester. Chapter
lengths and the later route will change as the material is written and taught.
The routes below aim for a substantial result at each stopping point, rather
than covering every chapter. They assume the mature-undergraduate baseline in
the [project specification](project-specification.md#readers-and-prerequisites),
but no experience with Lean.

The manuscript does not yet contain prerequisite-review sections. Until they
are written, use this topic list to plan a short instructor-led review or
assign refreshers from students' prior courses. Skip a topic only when students
can already use it.

| If students need review in... | Review before... | Refresh... |
| --- | --- | --- |
| Proof writing and linear algebra | Chapters 1–3 | Reading definitions and quantifiers; direct proof, induction and contradiction; finite-dimensional vector spaces, bases, linear maps, kernels, images and rank. |
| Algebra | Chapter 2; the cap-set application in 5; chapter 15 | Groups, rings and fields for the algebraic examples; finite-field arithmetic for cap sets. For chapter 15, number fields, embeddings, traces, norms, rings of integers and discriminants, which the chapter reviews and cites from Milne's notes; completions, normalized absolute values and the product formula are needed only for transfer at finite places, which the chapter leaves to further reading (see the [source survey](source-survey.md#editions-and-evidence)). Review Galois theory before relying on it, as required by the [project specification](project-specification.md#readers-and-prerequisites). |
| Analysis and Euclidean geometry | Chapter 4; chapters 6–8 | Convergence and asymptotic estimates; Euclidean distance, convex hulls, perimeter and convexity. |
| Discrete mathematics and algorithms | The applications in chapters 2 and 4; selected topics in 16+ | Asymptotic notation, basic complexity classes and the cost of matrix multiplication. |

These are reviews of prerequisites, not extra chapters in the route. The
one-semester routes have no spare weeks for them. If a class needs more than an
occasional review, take the [slower semester](#a-slower-semester) and stop
earlier. On any route, omit marked applications before omitting a dependency or
a main argument. With stronger preparation, shorten or skip reviews after a diagnostic
exercise, and use the optional branches below, but keep the motivating examples
and core proofs.

### One semester

For a mixed-background class, take chapters 1–7, allowing about two weeks per
chapter. This route ends at **Geometry forces the price**: the target is the
planar half-perimeter theorem and its consequence for the long-run cost of
sums of subexponentially many networks. Chapter 7 assumes the existence of a
compatible Euclidean spectral flat, with wire-length normalization and joint
convexity; it does not prove that existence. The chapter plan also calls for
deriving the monotonicity, copying and triangle rules from the tensor axioms
before using them. See [Chapter 7 in detail](#chapter-7-in-detail) for the
exact assumed properties and proof outline. This route leaves out the
higher-dimensional, sunflower and arithmetic results.

A faster, proof-ready class can instead take chapters 1–7, 9 and 10, skipping
chapter 8. The target stopping point is the fixed-petal sunflower theorem.
Chapters 9–10 need chapter 7 but not chapter 8, as the dependency chart shows.
This route still assumes the chapter 7 spectral flat and leaves chapters 8
and 11–15, including the higher-dimensional and arithmetic results, for later.

### A slower semester

A class that needs regular review of proofs or linear algebra can take chapters
1–4 and stop there.

| Weeks | Material | Review to include |
| --- | --- | --- |
| 1–3 | Chapter 1 | Quantifiers, proof by contradiction, matrix rank |
| 4–6 | Chapter 2 | Bases, linear maps and dual spaces |
| 7–9 | Chapter 3 | Rank of a product, kernels and images |
| 10–13 | Chapter 4 | Logarithms, limits, remainders modulo *m* |
| 14 | Recap or student presentations | |

The stopping point is **three halves per bit**: for long messages, networks on
the triangle come as close to 3/2 per bit as we like, and none reaches it. This
answers the opening question for single exact networks.

This route leaves out sums of networks, the price axioms and the half-perimeter
theorem of chapters 5–7, so students do not see why the perimeter sets the price.
Say so at the end, and point to the opening of chapter 5. If time runs short,
skip the optional section on fast multiplication in chapter 4 first, then the
applications in chapters 2 and 3. If a second semester follows, take chapters
5–7 at the same pace.

### Two semesters

In the first semester, take chapters 1–7 and end at the planar theorem. Use the
first week of semester two to revisit the summaries and dependencies for
chapters 1–7: the cut-rank bound, the passage to many copies, the price axioms
and the planar formula. Then take chapters 8–14, moving chapter 11 to any point
after chapter 3 and before chapter 12. Chapter 8 is optional; chapters 9–10
are also a branch that can be skipped if the class wants to focus on the
arithmetic line. The planned endpoint is the two-error bound in chapter 14.

This route assumes the chapter 7 spectral flat and, separately, the existence
of a **modular spectral flat** in chapters 12–14. The latter is not a
consequence of chapter 7; see the [chapter notes](#notes-for-particular-chapters)
for the source statements. Chapter 11 can be treated as a self-contained
stopping result on rank with small and divisible errors. Chapter 15 is
optional here: its main theorem, transfer of rank between places, needs only
chapter 11 and the number-field background reviewed in the chapter, while its
planar extension needs chapters 12–14. Chapters 16+ are independent topics and
are left out.

### Three semesters

Take chapters 1–7 in semester one. At the start of semester two, use a review
week to reconstruct the planar argument and its assumptions; then take
chapters 8–11. Chapter 8 extends the geometry to higher dimensions; chapters
9–10 give the sunflower branch, which can skip chapter 8; chapter 11 needs
only chapter 3 among the earlier chapters. End with whichever of the higher-
dimensional theorem, sunflower theorem or chapter 11's rank bound best fits
the class.

At the start of semester three, review the chosen endpoint and distinguish the
exact price system of chapter 7 from the modular price system still to be
assumed. Then take chapters 12–15. Chapters 12–14 assume the existence of a
modular spectral flat and derive bounds from it. Chapter 15's main theorem
needs only chapter 11 and the number-field background reviewed in the chapter,
so it can also be taught right after chapter 11; chapters 12–14 are needed only
for its planar extension, which is still pending. The
route through these later chapters is especially provisional. Independent
topics in chapter 16 onward are optional additions only when their stated
prerequisites and proofs are ready; the Riemann-hypothesis material is an
overview, not a proof.

For every route, the applications are skippable sections and no later chapter
depends on them. Keep the chapter dependency chart as the authority when
choosing a branch. Revisit these estimates after the book has been taught.

## Chapter 7 in detail

Slower classes end here, so this chapter was checked against the source first.

**Assumed without proof.** The plane carries a compatible system of prices in
which a wire costs its length, and each price is a convex function when all sites
move at once. This is the existence of a *spectral flat*, from
`OpenAI2026Euclidean`: [Theorem 1.2](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/intro.tex#L168-L177)
gives the flat, and the [lemma on homogeneous flat prices](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/ew.tex#L12-L36)
gives convexity. Its proof is far too long for this course. The paper's main
theorem would be the wrong thing to assume, because it already states the price
of a shared label. Nothing needs to be assumed about scaling, and translation is
a step of the proof.

**Proof in the plane.** Write δ(V) for the price per bit of a label shared at a
finite set V, and let K be a convex polygon with corners V.

1. By convexity, extra copies inside K are free, so δ depends only on the hull.
2. Three wires around a triangle give δ ≤ half its perimeter. This is the
   construction from chapter 4. Adding a corner z between neighbors a and b then
   costs at most ½(|az| + |zb| − |ab|). Building K one corner at a time gives
   δ(K) ≤ ½ per(K).
3. Moving all sites together does not change δ, because a convex function on the
   line that is bounded above is constant.
4. Adding a segment raises δ by at least the segment's length.
5. Every sum of edges of K is a difference of two points of K. This is the only
   step that uses the convexity of the polygon. With step 4, applied to half
   edges, it gives δ(½(K − K)) ≥ ½ per(K).
6. The set ½(K − K) is halfway between K and its mirror image −K. By convexity
   δ(½(K − K)) ≤ ½(δ(K) + δ(−K)) ≤ ½ per(K). Equality holds throughout.

Steps 1–4 come from the [paper's proof](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/ew.tex#L38-L245).
The paper uses the mirror image for triangles, then reaches other shapes by
approximating with triangles. That approximation uses signed measures and the
Hahn–Banach theorem. Applying steps 5 and 6 to the polygon itself avoids it in
the plane.

**Checked.** The six steps are proved in Lean as
`price_eq_half_perimeter` in
[ATG.Geometry.PlanarPrice](../lean/README.md#prices-in-the-plane). A
second Claude reviewer, given only the claim and the argument, also found it
correct. No person has reviewed it. The Lean theorem starts from five rules for
prices of point sets. The book must still derive the monotonicity, copying and
triangle rules from the tensor axioms.

**From one network to a sum.** For m networks on the unit triangle that add up to
a label of n bits, the sum rule from chapter 5 gives a largest cost of at least
(3/2)(n − log₂ m). The bound per bit tends to 3/2 when log₂ m is small compared
with n. It says nothing when m reaches 2ⁿ, where cable-free sums exist.

**For the exercises.** The reviewer also found examples showing that two of the
rules cannot be dropped.

- The diameter satisfies every rule except copying, and fails for two
  equilateral triangles sharing a side.
- Write h(θ) for the largest value of ⟨u, x⟩ over x in V, where u points in direction θ.
  The price ½ ∫ h(θ)(1 + cos 3θ) dθ over a full turn charges a unit segment 1 and
  satisfies every rule except the triangle bound. Take the equilateral triangle
  with corners at angles 0, 2π/3 and 4π/3 on the unit circle. It costs about 2.92,
  while −V costs about 2.27. Half the perimeter is about 2.60. The one-sided h is
  essential, since the width h(θ) + h(θ + π) would cancel the extra term.
- Visiting the corners of a square in crossing order shows why the order matters
  in step 5.

Step 2 also uses the paper's copying inequality, whose proof passes to a limit of
tensors. Chapter 4 should introduce such limits.

Chapter 8 is where the approximation argument is needed. It can cite that lemma
or prove it in an optional section.

## Chapter 4 and an open notice in chapter 1

The first section has a draft notice asking how close triangle networks come to
3/2 per bit. The same paper section [sketches the answer](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/ew.tex#L119-L138),
citing Strassen (1987) and Behrend (1946). Give each side of the triangle a wire of size n. Choose a set B of whole numbers
from 1 to n/3 with no three-term progression and at least n^(1−o(1)) members, which
Behrend's theorem provides. The wires carry values i, j and k from 1 to n. The three
sites keep only the pairs with j − i ∈ B, k − j ∈ B and k − i ∈ 2B, where the signs
matter. The first two differences then average to a member of B, so they must be
equal, and any one pair determines the whole pattern. For each i ≤ ⌊n/3⌋ and each b
in B, the pattern (i, i + b, i + 2b) survives. That gives at least ⌊n/3⌋·|B| patterns,
so the sites share a label with q = n^(2−o(1)) values. The wires cost 3 log₂ n in
total and the label carries log₂ q = (2 − o(1)) log₂ n bits. The cost per bit
therefore tends to 3/2.

The size of B matters. A set with one member would give at most n patterns.
The signs matter too. With n = 9, B = {1, 3} and absolute differences, both
(2, 1, 4) and (2, 3, 4) survive with the same outer pair.

A brute-force check confirmed the construction for n = 9, 30, 81 and 243. At those
sizes it costs more than 2 per bit, so the plain path is still cheaper. The
saving appears only for very large n, and the book should say so.

## What is classical and what is recent

| Chapters | Status | Main sources |
| --- | --- | --- |
| 1–3 | Classical linear algebra. The first section's argument is arranged for this book. | `Strassen1969`, `DurVidalCirac2000` |
| 4–5 | Classical | `Strassen1987`, `Strassen1988Spectrum`, `Behrend1946`, `CrootLevPach2017`, `EllenbergGijswijt2017` |
| 6 | Classical | `Schneider2013` |
| 7–8 | Recent | `OpenAI2026Euclidean`, Theorem 5.3 |
| 9–10 | Problem from 1960, recent proof | `ErdosRado1960`, `NaslundSawin2017`, `OpenAI2026Sunflower` |
| 11–14 | Recent | `OpenAI2026Arithmetic`, Theorems 2.1, 8.1 and 1.1 |
| 15 | Classical background, recent application | `OpenAI2026Arithmetic`, §16 (Lemmas 16.2 and 16.3, Theorems 16.4 and 16.5); `MilneANT`; `Liouville1851`, `Thue1909`, `Siegel1921`, `Roth1955`, `Schmidt1980` (not yet opened) |
| 16+ | Mostly recent | See the [source survey](source-survey.md) |

The matrix multiplication exponent shows why credit needs care. Its introduction
credits the upper bound 9/4 over the complex numbers to an earlier OpenAI paper,
the extension to other fields to Lü and to Amanov, van den Berg and Zuiddam, and
claims only the lower bound as new.

The recent results are preprints. No peer-reviewed version is known to us.

## Checked so far

| Part | Read | Still open |
| --- | --- | --- |
| Chapter 1 | Written, with every result in Lean | Draft notices, and review by a person |
| Chapter 7 | The paper's proof, in full. The planar argument is proved in Lean from five rules. | Deriving the copying and triangle rules from tensors, and review by a person |
| Chapters 9–10 | The fixed-petal proof, once | Independent review. Upstream [states the theorem in Lean](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/ComparatorChallenges/Sunflower.lean) and reports a proof, which has not been compared with the written one. |
| Chapter 11 | The proof, in full | Only the small-error rank step is in Lean |
| Chapters 12–14 | Statements and outlines only | Everything else. No matching Lean proof was found for the two-error bound. |
| Chapter 15 | The rank transfer theorem, in full, with explicit constants | The general covering lemma, which is cited; the planar extension; all Lean; review by a person |
| Applications | That the cited works exist | Exact theorem locators and the written arguments |

Every application needs a Lean proof or a visible pending notice, like the rest
of the book. The cap set theorem has a published Lean formalization,
`DahmenHolzlLewis2019`, in an earlier version of Lean.

## Notes for particular chapters

- **Chapter 5.** The cap set proof bounds a relative of tensor rank called slice
  rank. It is not itself one of Strassen's price systems. The chapter must say so.
- **Chapter 6.** Chip designers use half the perimeter of a *bounding box*
  (`KahngLienigMarkovHu2011`), not of the convex hull. Compare the two.
- **Chapter 8.** For a regular tetrahedron with unit edges the price per bit is
  about 1.82, against 3 for a tree of three edges.
- **Chapters 9–10.** The case of three petals avoids one type of test. Consider
  proving it first. The equality test uses finite Fourier sums and Behrend's idea
  from chapter 4.
- **Chapter 11.** The proof divides into a case with only divisible errors, a case
  with only small errors, and the combination. The first two are complete
  theorems, so a class can stop after either. The application certifies that a rank
  is at least some value. It cannot recover the exact rank, since a tiny change can
  raise it. The [proof map](core-proof-map.md#theorem-21-as-the-first-arithmetic-result)
  has the steps.
- **Chapters 12–14.** Three results are involved, and the first is assumed.
  1. [Theorem 5.8](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L1276-L1295) says that a price system tolerating both errors
     exists, a *modular spectral flat*. It is a separate assumption. Chapter 7's
     price system does not provide it.
  2. [Theorem 8.1](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L2000-L2064) assumes such a system and bounds the price of an
     approximation. Its [specialization](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L2461-L2484) leads to Theorem 1.1.
  3. [Corollary 1.2](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L278-L300) turns that into a bound on wires. It uses the
     additivity of prices on direct sums, and needs subexponentially many networks.

  This matches chapter 7: assume that the system exists and prove what it forces.
  Read the full proofs before fixing the number of chapters.
- **Chapter 15.** The main theorem is the rank case of the archimedean transfer
  theorem (Theorem 16.5, specializing Theorem 16.4), with explicit constants.
  For rank, Theorem 2.1 may be used with as many digits after the point as bits
  of divisibility, so the source's condition that their ratio tends to zero is
  not needed. The covering lemma (Lemma 16.3) is cited and proved for the square
  roots of 2 and 5. The planar extension needs Theorem 1.1, the sum rule with
  coefficient Δ(S) and polynomial certificates; it is pending against #90.
- **Chapters 16+.** The Riemann hypothesis should be a map of the argument that
  shows where tensor geometry enters, not a proof.

## Next steps

1. Derive the rules used in chapter 7 from the tensor axioms, on paper and in Lean.
2. Write the chapter 4 construction and use it to resolve the first section's notice.
3. Draft chapters 2 and 3 with Strassen's identity as the first application.
4. Read the proof of Theorem 8.1 and revise chapters 12–14.
