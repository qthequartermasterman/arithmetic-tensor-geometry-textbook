# Proposed one-semester route

Allow fourteen weeks. Make the recurring problem concrete from day one. Several
sites need the same label. How much wire must a network supply if each site is
allowed to process its own indices? By the end, students should be able to
reconstruct a geometric cost argument, explain what breaks when approximation
is allowed and follow the logic of the arithmetic repair in a verified case.

The [source survey](source-survey.md) records the paper editions and the formal
coverage. Use the paper statements to choose a target and the actual Lean
declarations to determine which mathematical arguments are ready to teach.

| Weeks | Opening question and material | What the student should be able to do |
| --- | --- | --- |
| 1–2 | How can a matrix encode a shared label? Develop coefficient tensors, tensor products, change of basis and restriction. Compare coordinates with the universal property. Review rank and dual spaces as needed. | Reconstruct a small tensor from its entries, apply independently chosen maps at each site and prove the formula for composition. |
| 3–4 | Can a network of pairwise wires make a label appear at three sites? Develop contractions, diagonal tensors, flattenings and graph cuts. | Draw the network and prove the cut-rank bound by separating the sum into one term per crossing label assignment. Test the bound on a path, a triangle and a four-site arrangement. |
| 5–6 | What should it mean for a cost to stay meaningful as we repeat the same construction? Develop tensor powers, asymptotic restriction and rank, block direct sums and Strassen's spectral axioms. | Prove elementary monotonicity and product laws for flattening rank on fixed splits. Identify which quantities are spectral points and why some combinations of cut ranks fail additivity. Review exponential rates and subexponential overhead. |
| 7–9 | Can one price a wire by its Euclidean length and also use a single rule for labels shared at more sites? Develop convex hulls, support functions, projections and normalized mean width. | Derive the segment and planar half-perimeter formulas, including degenerate configurations. Track the placement hypotheses in a shared-label pricing argument. Distinguish an identification of the diagonal price from the existence of compatible prices. |
| 10–11 | If a reconstruction has a tiny real error, what can an independent congruence test tell us? Review divisibility and congruences. Introduce dyadic coefficients, binary fractional precision, the Frobenius norm and the two kinds of error. | Work through an exact matrix example and a finite precision example. Explain why numerator size matters and why a norm error alone does not imply coefficientwise divisibility. Read each quantifier and scale in the planar two-error statement. |
| 12–14 | What survives under tensor powers, changing precision and sums of many wire networks? Follow the arithmetic proof from the selected manuscript and compare an application with the exact case. | Reconstruct the key reduction and the wire-cost conclusion for the verified case. Identify what an adelic comparison must add to move from one prime to a number field. Present a short project tying one application back to its precise tensor input. |

## Proof milestones

Use the exact cut-rank bound as the first complete project. Over a field, a
network of wires with index sizes (d_e) gives a flattening of rank at most
the product of the (d_e) across a chosen cut. A shared (q)-valued label
has rank (q) across every split with at least one participating site on each
side. Students can combine the three singleton cuts of a unit equilateral
triangle to prove the corresponding exact single-network wire-cost lower
bound. They can then identify the added work needed for sums and two errors.
This is a proposed educational development to check in Lean.

The geometric target is the shared-label valuation in [Euclidean geometry in
the asymptotic spectrum of tensors][euclidean]. First teach the planar
calculation. Then state the full hypotheses of the available normalized
mean-width proof, including joint convexity and the Euclidean chart. Treat the
construction of compatible spectral prices as its own proof milestone. An
external proof may be cited where it matches a checked Lean declaration and
its use in the course has been reviewed. [OpenAI's Lean scope for Euclidean
tensor geometry][scope379].

The arithmetic target is the dyadic planar wire-cost lower bound in
[Arithmetic tensor geometry][atg]. The paper's Theorem 2.1 gives a possible
intermediate lesson. It follows the two errors through a matrix minor using
divisibility and a singular-value bound. The [core proof map](core-proof-map.md)
records its hypotheses and the additional work needed to go from one cut to
the planar result. Before committing the last three weeks to a specific proof,
verify the intermediate lemmas and their
dependencies. The catalogue's formalized application endpoints do not by
themselves settle the status of the general estimates. If the full argument
needs more time, teach a substantial checked special case, state the remaining
steps explicitly and keep the full proof open in the source map. [OpenAI's
Lean scope for the ATG family][scope382].

### Arithmetic checkpoint

The [proof map](core-proof-map.md#theorem-21-as-a-first-semester-destination)
recommends the paper's Theorem 2.1, a rank bound for one cut with two errors, as
the arithmetic destination of the first semester. It estimates five class hours.
Weeks 10–11 provide about six, assuming three hours a week. The author has not
yet approved this scope.

Before the course commits to it, two conditions should hold:

- The written proof is reviewed and every step has a checked Lean counterpart.
- By the end of week 9, students can compute a small flattening, separate the
  crossing labels from the internal ones, find an identity block and use
  rank–nullity. Introduce the Frobenius norm at the start of week 10, and check
  that students can use it before starting the divisibility step.

Review determinants and minors just before they are used, and singular values
only if the paper's version of the size estimate is kept.

If either condition fails, prove the exact cut and the norm-error rank bound
(steps 1–3 of the map), work one numerical example with a divisible error, and
present Theorem 2.1 as a guided reading with its missing work visibly pending.

In both cases, state clearly that bounds on individual cuts do not give the
planar bound for sums. Weeks 12–14 can then present the planar two-error theorem
as a statement and proof map. Consult the author before attempting its full
proof, which needs spectral functionals and modular flats.

## Applications and prerequisites

- **Computational complexity.** Use matrix multiplication as the first
  application thread. Build the multiplication tensor from the bilinear map
  and prove the algorithm interpretation of a small decomposition. Use the
  exponent result as a guided reading to locate the geometric input. Check
  operation models, the field, the distinction between an asymptotic exponent
  and a statement at each size, and the scope of the Lean proof. [OpenAI's
  Lean scope for Euclidean tensor geometry][scope379].
- **Number theory.** End with one proof map from planar arithmetic estimates
  through comparison across places to the claim about zeros of Dedekind zeta
  functions. Introduce places and zeta functions to the extent required to read
  the statements. A complete proof would require additional instruction in
  number fields and analytic number theory. Discuss that scope after the
  arithmetic checkpoint. [OpenAI's Lean scope for the extended Riemann
  hypothesis][scope384].

Front-load only the tensor tools used throughout. Give just-in-time reviews for
asymptotic rates, convexity, and dyadic arithmetic. Put details involving
completions, complex continuation and broader transcendence applications on an
optional route. Update the pacing after the pilot section and obtain author
input before adding major prerequisites or a second semester.

[euclidean]: https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026
[atg]: https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026
[scope379]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/docs/379.md
[scope382]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/docs/382.md
[scope384]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/docs/384.md
