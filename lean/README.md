# Lean companion

This package builds the fixture and an exact triangle-network pilot. The local definition
`ATG.Fixture.Injective` and theorem `ATG.Fixture.injective_comp` match the
statements and two-step argument in the LaTeX fixture. Their printed IDs are
`fixture:injective` and `fixture:injective-comp`.

## Build

Install [elan](https://github.com/leanprover/elan), then from the repository root:

```sh
cd lean
lake exe cache get
lake build
```

`lean-toolchain` selects Lean 4.34.1. `lakefile.lean` pins Mathlib at
`d13f23b723b8a846827a245b89c10fc7d3f11612`, and `lake-manifest.json` records
that revision and those of its dependencies. `lake exe cache get` clones the
dependencies and downloads precompiled Mathlib files, so that Mathlib is not
compiled locally. On a machine without the pinned toolchain, elan needs network
access to install it. Lake stores generated files under `.lake/`, which is
ignored. The cache client also keeps the compressed downloads outside the
checkout, by default under `~/.cache/mathlib`.

On 23 December 2026, a copy of this directory with no `.lake` and an empty
`MATHLIB_CACHE_DIR` was tested on arm64 macOS with Lean already installed.
`lake exe cache get` downloaded 8,908 files and took about 90 seconds; the
following build and audit took about 20 seconds. Afterwards `.lake/` occupied
7.6 GiB and the compressed cache 448 MiB. Times depend on the network and the
machine. GitHub Actions fetches the same cache before building, without
restoring a prior project build cache.

### CI cache policy

`scripts/install-elan.sh` downloads a fixed elan release and checks its SHA-256.
Elan then installs the toolchain named in `lean-toolchain`. To change the release,
edit its version and checksum together. Elan does not check a checksum for the
toolchain.

The workflows save no GitHub Actions cache, so every Lean job starts without a
`.lake` directory. `lake exe cache get` downloads precompiled Mathlib and
dependency artifacts from Mathlib's remote cache.

At the pinned Mathlib revision, the cache root hash combines `lakefile.lean`, `lean-toolchain`, `lake-manifest.json`, the
Lean compiler hash and a generation counter. Each artifact hash also includes
its package-relative path, source content and imported-file hashes; see the
[pinned cache documentation](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Cache/README.md#file-hashing).
Thus a fresh GitHub runner builds the companion without a restored project
`.lake` cache, but it does use the shared, content-addressed Mathlib cache.
This is not a full Mathlib-from-source build.

The library target includes every `ATG` submodule, including unimported
exercises. This was tested with the earlier dependency-free scaffold on Lean
4.36.0: a temporary, unimported `ATG/Exercises/BuildCheck.lean` containing
`def broken : Nat := "wrong"` made the build fail with a type mismatch, and the
clean rebuild passed after removing it. Lean reports no axiom dependencies for
`ATG.Fixture.injective_comp`. Issue [#6](https://github.com/qthequartermasterman/arithmetic-tensor-geometry-textbook/issues/6)
tracks extending the checks to the manuscript.

## Audit the companion

Run from the repository root, after fetching the Mathlib cache as above.

```sh
lean/check-axioms.sh
bash scripts/build-book.sh
lean/check-axioms.sh book/build/lean-names.txt
```

The first command compiles and audits every declaration defined in an `ATG`
module, including unimported exercise modules and declarations outside the
`ATG` namespace. With a name list it also checks that each exact manuscript
name resolves and audits the declaration, including names from imports.

Run `python3 scripts/test-lean-audit.py` from the repository root to exercise
the audit against isolated temporary projects. A clean control must pass; a
nested unimported broken proof, a missing requested name, a transitive forbidden
axiom, a proof using `sorry`, and an explicitly requested external declaration
with a forbidden dependency must fail with their expected diagnostics. The tests
copy the production audit and Lake target, removing only the Mathlib dependency
for these core-only fixtures. They select the pinned toolchain and compare its
Lean version with the production environment. They do not modify the companion
or its build.

Lean computes transitive axiom dependencies. The accepted foundational axioms
are `propext`, `Classical.choice`, and `Quot.sound`. Any other axiom,
including `sorryAx`, fails the check. An `example` leaves no declaration to
audit, so the script also fails if Lean warns that anything in the companion uses
`sorry`, or if `sorry` or `sorryAx` appears as a whole word in one of its
`.lean` files, even in a comment. GitHub Actions runs the same audit.

### Which files are checked

The audit only sees modules in `ATG.lean` and `ATG/`. A separate check looks for
Lean files anywhere else in the repository, which would be neither built nor
audited:

```sh
python3 scripts/check-lean-scope.py
python3 scripts/test-lean-scope.py
```

It also rejects symbolic links to files or directories in `ATG/`, because the
audit does not follow them, and any other Lean file that is a symbolic link.
Elsewhere, a link must point to files that Git lists in this repository, as the
links to the review skills do. Git submodules are rejected everywhere, because Git
does not list their files. The check ignores files excluded by Git. The
exempt files are listed in the script: `Audit.lean`, `lakefile.lean` and the
review fixture, which contains planted errors. They must still be regular files.
Add an exemption only for a file that is not part of the companion. The second
command tests this check and the audit's handling of empty input. The audit
fails if it finds no `ATG` declarations, or if the name list it is given is
missing, empty or not a regular file. Pending manuscript entries are left out of
the list and do not cause a failure.

These checks do not know what the companion ought to contain. When reviewing a
pull request, check by hand:

- **Removed work.** Read the lists of removed objects, Lean modules and
  declarations in CI's gap report, which [the book's README](../book/README.md#gap-report)
  describes. Removals do not fail the check: deleting a module passes if no
  manuscript entry names its declarations, and so does deleting an exercise
  together with its solution and Lean proof. If the report says that the Lean base
  is unavailable, use
  `git diff --name-status --find-renames origin/main...HEAD -- lean book`.
- **Expected solutions.** Compare the exercises and parts in the manuscript with
  the chapter plan and with `book/build/lean-names-sources.tsv`. That report
  lists only registered entries, and marks the pending ones.

Issue [#6](https://github.com/qthequartermasterman/arithmetic-tensor-geometry-textbook/issues/6)
tracks an inventory that could automate these checks.

## Focused upstream import

The [openai/math repository](https://github.com/openai/math) was inspected at
commit [`25d68c071b4859f800ddbe07a3d51f37830104d2`](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2).
Its [license](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/LICENSE)
is Apache 2.0, with a copy in [`licenses/openai-math-LICENSE`](licenses/openai-math-LICENSE).
The companion does not import the package. Where it adapts upstream code, as in
`ATG.Tensor.Cuts`, `ATG.Geometry.GaussianWidth` and one lemma of
`ATG.Tensor.ManyCopies.SphereSets`, the module header names the source files, the revision
and the changes. The upstream NOTICE at this revision covers only the
`HodgeConjectureCMAbelianVarieties` subtree.

The upstream [Lake configuration](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/lakefile.lean)
sets a fixed Lean 4.34.1 toolchain and declares dependencies for its whole
research library. The companion uses the same Lean version and Mathlib
revision, without depending on the OpenAI package. An earlier attempt to add
OpenAI's whole package reached checkout and timed out. A smaller experiment built the exact import closure of
`OAI.LinearAlgebra.SpectralBooks.SpectralFlatLaw` successfully.

### Reproduce the focused experiment

1. Check out the OpenAI revision above. In a fresh directory copy the 179
   upstream modules reachable from `OAI.LinearAlgebra.SpectralBooks.SpectralFlatLaw`
   by following `OAI.` imports. Keep the directory paths under `OAI/` and
   copy the upstream `lean/lean-toolchain`. In this closure the remaining
   imports come from Mathlib and Lean.
2. Give the fresh directory this Lake configuration. The resolved Mathlib and
   its eight dependencies matched the corresponding revisions in OpenAI's
   pinned manifest.

   ```lean
   import Lake
   open Lake DSL

   package "atg-mean-width-probe" where
     leanOptions := #[⟨`autoImplicit, false⟩]

   require mathlib from git
     "https://github.com/leanprover-community/mathlib4.git" @ "d13f23b723b8a846827a245b89c10fc7d3f11612"

   lean_lib OAI where
     globs := #[.submodules `OAI]
   ```

3. In that directory run the dependency, cache and build commands.

   ```sh
   MATHLIB_NO_CACHE_ON_UPDATE=1 lake update
   lake exe cache get Mathlib
   lake build OAI.LinearAlgebra.SpectralBooks.SpectralFlatLaw
   ```

4. Run `lake env lean Probe.lean` with this probe.

   ```lean
   import OAI.LinearAlgebra.SpectralBooks.SpectralFlatLaw
   import OAI.LinearAlgebra.SpectralBooks.TriangleWidth

   #print axioms OAI.LinearAlgebra.SpectralBooks.SpectralPlacementPrices.flatDiagonalLaw_chart
   #print axioms OAI.LinearAlgebra.SpectralBooks.meanWidth_triangle
   ```

These measurements come from that earlier experiment and have not been
repeated. The build used the Mathlib cache and completed 9,102 Lake jobs on arm64 macOS.
The probe directory occupied about 8.3 GiB after the build. The separate sparse
upstream checkout occupied 3.2 GiB. Both declarations reported only
`propext`, `Classical.choice` and `Quot.sound`. This establishes import and
axiom evidence for those declarations under the tested pins. The [core proof
map](../docs/core-proof-map.md) gives their actual hypotheses and identifies
which arithmetic statements still need formal counterparts.

The focused probe is local, outside the normal CI build, and did not validate
the whole upstream package. Before adapting upstream material, check for
source-level notices and for the licenses of its dependencies.

## Exact triangle-network pilot

`ATG.Tensor.ExactNetwork` formalizes the exact-network pilot proposed in the
[core proof map](../docs/core-proof-map.md). It works over an arbitrary field.
`contract` turns three local maps into a tensor `A → B → C → K` by summing over
the labels on the edges `AB`, `AC`, `BC`; an edge's dimension is its number of
labels. All names below are in the namespace `ATG.Tensor.ExactNetwork`.

| Step of the written argument | Declarations |
| --- | --- |
| Group the sum by the labels crossing the cut at `A` | `flattenA_contract_eq_mul` |
| The cut bounds the flattening rank | `rank_flattenA_contract_le` |
| Same argument at `B` and `C`, after redrawing the network | `flattenB_contract_eq`, `flattenB_contract_eq_mul`, `flattenC_contract_eq`, `rank_flattenB_contract_le`, `rank_flattenC_contract_le` |
| The tensor `Σ eᵢ ⊗ eᵢ ⊗ eᵢ` | `sharedLabel`, `sharedLabel_eq_sum` |
| Each of its flattenings has rank `q` | `rank_flattenA_sharedLabel`, `rank_flattenB_sharedLabel`, `rank_flattenC_sharedLabel` |
| Example: the flattening at `A` for two labels, `example:flattening-two` | `flattenA_sharedLabel_two` |
| Three bounds for an exact realization | `sharedLabel_cut_bound_A`, `sharedLabel_cut_bound_B`, `sharedLabel_cut_bound_C` |
| Multiply them: `q³ ≤ (d_AB d_BC d_AC)²` | `sharedLabel_cube_le_sq` |
| Unit-triangle cost is at least `(3/2) log₂ q`, for `q ≥ 1` | `sharedLabel_cost_lower_bound` |
| Path network with dimensions `q`, `q`, `1` | `pathMapA`, `pathMapB`, `pathMapC`, `pathNetwork_realizes` |
| Its cost is `2 log₂ q` | `pathNetwork_cost` |
| An exact realization saves at most a quarter of that | `path_saving_le_quarter` |

`ATG.Tensor.ExactNetwork` treats one exact network at a time. It does not show that
any network attains `(3/2) log₂ q`. The pilot section in
`book/chapters/sharing-a-label.tex` follows these steps. Its worked example and
exercise solutions are in `ATG.Exercises.ExactNetwork`, which also goes further in
these directions:

- **Side lengths:** `half_perimeter` extends the cost bound from the unit triangle
  to any side lengths that satisfy the triangle inequalities (`ex:half-perimeter`).
- **Sums of networks:** in `sum_rank_larger`, two networks of flattening rank one
  add up to a tensor of flattening rank two (`example:sum-of-networks`).
  `sum_of_two_networks` bounds `q` for a sum of two networks, using the cut at `A`
  (`ex:sum-of-networks`).
- **Errors:** `close_network` gives the same cost bound when every real entry is
  off by less than `1/q` (`ex:close-network`). `two_kinds_of_error` compares a small
  real error with a large divisible one (`example:two-kinds-of-error`).

Neither module proves a cost bound for sums of networks, a bound that allows large
divisible errors, or an asymptotic result.

Independent model reviews of the first draft are recorded on issue #14. The
corrections made in response still need review. Issues
[#4](https://github.com/qthequartermasterman/arithmetic-tensor-geometry-textbook/issues/4)
and [#14](https://github.com/qthequartermasterman/arithmetic-tensor-geometry-textbook/issues/14)
remain open.

The argument is independently written and imports no OpenAI code. The main
Mathlib results it uses, at the pinned revision, are
`Matrix.rank_mul_le_left`, `Matrix.rank_le_card_width`,
`Matrix.rank_le_card_height`, `Matrix.rank_submatrix_le`, `Matrix.rank_one`
and, for the cost bound, `Real.logb_le_logb_of_le`. The audit reports only
`propext`, `Classical.choice` and `Quot.sound`.

## Local maps and contraction

`ATG.Tensor.LocalMaps` and `ATG.Tensor.SeveralWires` formalize results from the
first section of chapter 2
([#30](https://github.com/qthequartermasterman/arithmetic-tensor-geometry-textbook/issues/30)),
over an arbitrary field. Tensors live in
Mathlib's `PiTensorProduct` for restriction and `TensorProduct` for contraction.
All names below are in the namespace `ATG.Tensor.LocalMaps`.

| Stable ID and step | Declarations |
| --- | --- |
| `def:ch2-restriction` | `restriction` |
| `claim:ch2-product-map-simple` | `product_map_simple` |
| `thm:ch2-restriction-trans`: compare on simple tensors, extend because they span, use the composites | `product_map_comp`, `restriction_trans` |
| The shared label, and its agreement with the chapter 1 coordinates | `sharedLabelTensor`, `coefficient_sharedLabelTensor` |
| `ex:ch2-shared-local`: the formula, the collapse to `2 v ⊗ v ⊗ v`, and its cancellation in characteristic two | `shared_label_image`, assembled from `shared_label_image_sum`, `shared_label_collapse`, `shared_label_cancel` |
| `ex:ch2-dual-basis` | `dual_basis_example` |
| `def:ch2-contraction`, and its value on simple tensors | `contraction`, `contraction_simple` |
| The coordinate sum for one wire | `basisContraction`, `basisContraction_simple` |
| `thm:ch2-contraction-basis`: expand `v` in the basis, then extend because simple tensors span | `dual_basis_sum`, `basisContraction_eq`, `contraction_basis_independent` |
| `claim:ch2-isolate-pair` | `isolatePair`, `isolatePair_simple` |
| Contract one pair of several, then all of them in a chosen order | `contractPair`, `contractPair_simple`, `ContractionOrder`, `contractInOrder` |
| `thm:ch2-several-wires`: multiply the scalars, then factor the sum over all labels | `contractInOrder_simple`, `contractInOrder_order`, `pair_label_sum`, `labelTerm`, `contractInOrder_eq_sum`, `several_wires` |
| `prop:ch2-triangle`: expand, evaluate each term, keep matching labels | `siteA`, `siteB`, `siteC`, `gatherTriangle`, `contract_triangle_term`, `triangle_contraction` |
| `prop:ch2-tail-head-basis`: `P⁻¹` at the tail, `P` at the head, then cancel | `tail_head_basis_change` |

`restriction t s` reads "`t` is a restriction of `s`". It allows `d = 0` and
infinite-dimensional spaces, which the manuscript excludes. A `Fintype` index
makes `V` finite dimensional in the contraction results.

`ATG.Exercises.ChapterTwo` has the exercises of the first section. Each theorem has
the name that the manuscript gives, and its proof follows the written solution. Some
need a comment:

| Exercise | Remark |
| --- | --- |
| `ex:ch2-5`, `ex:ch2-6`, `ex:ch2-tail-only` | `newBasis` is the basis `f₁ = e₁ + e₂`, `f₂ = e₂`, built from any basis `e` |
| `ex:ch2-7` | The types of the maps give the direction. The theorem adds that the composites send `s` to `r` |
| `ex:ch2-9` | The sum with the old covectors is right for all `v` and `φ` only if the basis did not change |
| `ex:ch2-two-wires` | `twoWires` is the tensor `X`, with `W = K`. The parts use `contractPair` and `labelTerm` from the text |
| `ex:ch2-composition` | `toMap` turns a tensor into a map, and `contractInner` contracts the inner pair |
| `ex:ch2-shared-label-order` | `flattenFirst` flattens at the first site. The rank of a sum is `rank_add_le` from chapter 1 |

These exercises had an independent correspondence review on
[#83](https://github.com/qthequartermasterman/arithmetic-tensor-geometry-textbook/pull/83#issuecomment-8046077890).
The coordinate construction of tensor products (`def:ch2-coordinate-tensor`) is not
formalized here. The
declarations in `LocalMaps` had an independent correspondence review on
[#38](https://github.com/qthequartermasterman/arithmetic-tensor-geometry-textbook/pull/38#issuecomment-8043934592).
Those in `SeveralWires` had one on
[#55](https://github.com/qthequartermasterman/arithmetic-tensor-geometry-textbook/pull/55#issuecomment-8044667303).

### Seven multiplications

`ATG.Tensor.LocalMaps.Strassen` formalizes the optional section of chapter 2, and
`ATG.Exercises.ChapterTwo.Strassen` solves its exercises, parts included.

| Stable ID and step | Declarations |
| --- | --- |
| `ex:ch2-strassen`: the products and the four expansions | `strassenProducts`, `strassenOutput`, `strassen_formula` |
| The table of `α_r`, `β_r` and `C_r` | `leftForm`, `rightForm`, `outputMatrix`, `strassenProducts_eq`, `strassenOutput_eq_sum`, `mul_eq_sum_products` |
| The tensor `μ_n` in `M* ⊗ M* ⊗ M`, and evaluating it on `A` and `B` | `Factor`, `simpleFactors`, `matrixMultiplication`, `evaluate`, `evaluate_matrixMultiplication` |
| Values on matrix units identify every coefficient | `factorBasis`, `coefficient_eq_evaluate`, `ext_evaluate` |
| The local maps, and the conclusion | `tableMaps`, `map_tableMaps`, `strassen` |

The products `p₁` to `p₇` have the indices 0 to 6 in Lean. The expansions exchange no
factors, so `strassen_formula` holds over every ring, as `ex:ch2-strassen-blocks` asks.
Three exercises ask for a reason, and Lean states what the answer rests on:

- `exercise17`: `1/2` has an image in a field exactly when `2 ≠ 0`. In that case a formula
  whose only denominators are `2` passes from `ℚ` to the field.
- `exercise20`: eight products are enough as well, and eight is not the smallest number.
- `matrix_multiplication_not_three` also shows that the smallest number is from 4 to 7.

No upstream code is copied. No independent correspondence review has taken place.

## Many copies

`ATG.Tensor.ManyCopies` and the three modules below it formalize the first two
sections of the chapter 4 draft
([#50](https://github.com/qthequartermasterman/arithmetic-tensor-geometry-textbook/issues/50),
parts 1 and 2), over an arbitrary field. `SphereSets` constructs large
progression-free sets, `TriangleRate` proves that the rate tends to 3/2, and
`NeverAttained` proves that no network costs exactly 3/2 per bit. They use
`contract` and `sharedLabel` from `ATG.Tensor.ExactNetwork`. All names below are in
the namespace `ATG.Tensor.ManyCopies`.

| Stable ID and step | Declarations |
| --- | --- |
| A network with given dimensions, and its cost | `Realizes`, `cost` |
| `def:least-cost`, `def:rate` | `leastCost`, `rate` |
| `claim:least-cost-exists`: the minimum is attained | `leastCost_isLeast`, `exists_cheapest` |
| `claim:rate-range`: the bounds and the path of chapter 1 | `Realizes.cut_bounds`, `Realizes.cost_ge`, `path_realizes`, `path_cost`, `rate_range` |
| Labels and wire values from any finite sets | `contract_rename`, `realizes_of_labels` |
| A network read from a table: the sites' matrices, the coefficients, the condition for a shared label | `acceptMap`, `contract_accept`, `table_realizes` |
| `example:six-labels`: the table and each site's list | `sixX`, `sixY`, `sixZ`, `six_list_A`, `six_list_B`, `six_list_C` |
| Equal differences, so an accepted pattern is a column | `six_differences`, `six_columns` |
| Each site recovers its label from its pair, so the three labels agree | `six_pairs_injective`, `six_agree` |
| The network and its costs | `six_labels_realizes`, `six_labels` |
| `claim:six-label-rate` | `six_labels_rate` |
| `def:progression-free`, and its agreement with Mathlib | `ProgressionFree`, `progressionFree_iff_threeAPFree` |
| `thm:progression-network`, `claim:progression-rate` | `progression_agree`, `progression_network`, `progression_rate` |
| `def:site-product`, `def:site-power` | `siteProduct`, `sitePower`, `sitePower_succ` |
| `lem:labels-multiply` | `sharedLabel_product` |
| `lem:network-product`: the layered matrices, the contraction, the costs | `layer`, `contract_layer`, `cost_mul`, `contract_product` |
| `lem:fewer-labels`, and its restatement as a chapter 2 restriction | `Realizes.mono`, `leastCost_mono`, `sharedLabel_restriction` |
| `thm:repeat-block`: put cheapest networks in layers, repeat a block, compare with a power of `p` | `Realizes.mul`, `leastCost_mul_le`, `leastCost_pow_le`, `rate_le_of_block` |
| `claim:six-label-blocks` | `six_label_blocks` |
| `thm:behrend-sets`: a large sphere, with no progression | Mathlib's `Behrend.exists_large_sphere`; `sphere_no_progression` |
| Vectors as digits in base `2M`, then remainders | `digits_add`, `two_mul_digits_lt`, `sphereSet`, `card_sphereSet`, `sphereSet_progressionFree`, `behrend_sets` |
| `prop:sphere-block`: the bits of a block, its rate, and the limit of the bound | `sphereBits`, `four_le_sphereBits`, `sphere_network`, `sphere_block`, `sphere_bound_tendsto` |
| `thm:triangle-rate`: choose a block for `ε/2`, keep it fixed, then choose `Q` | `exists_good_block`, `rate_within`, `rate_tendsto` |
| `thm:never-attained`: the wires are equal | `cuts_tight`, `wires_equal` |
| The site matrices `b` and `c` have rank `q` and are invertible | `rank_siteB`, `rank_siteC`, `isUnit_of_rank_eq_card`, `rank_mul_eq_of_full_rank` |
| One slice: it is `b Z cᵀ`, where `Z` is copies of one matrix | `sliceA`, `diagonalCopies`, `sliceA_contract` |
| The rank of the slice on both sides | `rank_sliceA_sharedLabel`, `rank_diagonalCopies` |
| `1 = n · rank X`, so `n = 1`, which contradicts `q ≥ 2` | `card_eq_one_of_square`, `rate_gt` |

`leastCost` is defined as an infimum, and `leastCost_isLeast` shows that it is a
minimum for `q ≥ 1`. Lean sets `log₂ 0 = 0`, so the costs in `contract_product`
add only for nonempty wires. The labels 1 to 6 of the text are 0 to 5 in Lean.

Mathlib has a version of Behrend's theorem. `SphereSets` reuses the steps that agree
with the chapter and proves the others as written: Mathlib shows that a sphere has
no progression by strict convexity, reads digits in base `2M - 1`, and does not pass
to remainders. The module header lists the reused names. One short lemma,
`eq_of_natCast_eq`, is adapted from openai/math (Apache-2.0); otherwise no upstream
code is copied. The module headers name the related proofs there.

`ATG.Exercises.ManyCopies` proves the exercises of the chapter's first two sections.
Each theorem has the name registered in the manuscript, and its proof follows the
written solution. Some theorems need a comment:

| Exercise | Remark |
| --- | --- |
| `ex:modulo-five` | `progressionFree_affine` is the change from `u` to `su + t` |
| `ex:ternary-digits` | `zeroOne k` is the set of vectors with entries `0` and `1`; the text's bound needs `k ≥ 1` |
| `ex:rate-limit` | The limit is stated as the greatest lower bound of the rates `ρ(p)` with `p ≥ 2` |
| `ex:need-sphere` | The parent theorem combines the two parts: for `M ≥ 2`, the vectors need no sphere exactly when `M = 2` |
| `ex:fixed-digit` | The sets are spheres that are as large as `behrend_sets` promises. The conclusion has two parts: each limit is above 3/2, and the limits tend to 3/2 as `M` grows |
| `ex:any-triangle` | `leastSideCost` is an infimum. `sphere_network` provides the block with three equal wires |
| `ex:slice-rank-one` | `rank_mul_of_independent_columns` keeps the rank when `b` need not be square |

The optional section on fast multiplication is in
`ATG.Tensor.ManyCopies.FastMultiplication`, and its ten exercises are in
`ATG.Exercises.ManyCopies.FastMultiplication`. The namespaces are the same as above.

| Manuscript | Lean names |
| --- | --- |
| The identity, without exchanging factors | `strassen_identity` |
| The method, with a record of its products and its number of additions | `Counted`, `Index`, `strassen` |
| `thm:strassen-powers`: blocks, the value, the seven smaller products | `mul_in_blocks`, `strassen_value`, `strassen_products`, `strassen_powers` |
| `example:four-by-four` | `four_by_four` |
| `μ_n` in coordinates, and what it describes | `matrixTensor`, `matrixTensor_describes` |
| Restrictions in coordinates, compared with chapter 2 | `Restricts`, `restriction_iff_restricts` |
| `lem:restriction-product`: copies, sizes, powers of Strassen's restriction | `Restricts.mul`, `matrixTensor_product`, `matrixTensor_two`, `matrixTensor_restricts_pow`, `restriction_product` |
| `claim:multiplication-triangle` | `multiplication_is_triangle` |
| `thm:strassen-cost`: the recurrence, the formula, filling up with zeros, the bound | `strassen_operations`, `strassenCount_add`, `pad_mul`, `corner`, `strassen_cost` |
| `claim:strassen-crossover` | `ordinaryCount`, `strassen_crossover` |

| Exercise | Remark |
| --- | --- |
| `ex:fewer-additions` | `countWith s` is the recurrence of the written solution; the case `s = 18` is Strassen's method |
| `ex:crossover` | `7 · 7^k < 2 · 8^k` is proved by induction from `k = 10`, instead of from `(8/7)^k` |
| `ex:general-identity` | `BlockIdentity` is an identity that holds over every `K`-algebra, and `BlockIdentity.step` uses it for blocks |
| `ex:label-inequality` | `six_pow_le` treats every `r`; Strassen's identity is the case `r = 7` |

The exercises and the section on fast multiplication have not had a correspondence
review. The claims `claim:three-quarter-labels` and `claim:block-search-check` are
not formalized here. Part 1 had an independent correspondence review
on [#54](https://github.com/qthequartermasterman/arithmetic-tensor-geometry-textbook/pull/54).
Part 2 had one on
[#50](https://github.com/qthequartermasterman/arithmetic-tensor-geometry-textbook/issues/50#issuecomment-8044853285).
The proof of `thm:never-attained` was shortened after the review of part 1, and the
new version was reviewed on
[#58](https://github.com/qthequartermasterman/arithmetic-tensor-geometry-textbook/pull/58#issuecomment-8045034698).

## Cuts and rank

`ATG.Tensor.Cuts` and its two submodules formalize the definitions, examples and
results in the text of chapter 3
([#49](https://github.com/qthequartermasterman/arithmetic-tensor-geometry-textbook/issues/49)),
over an arbitrary field. All names below are in the namespace `ATG.Tensor.Cuts`.

| Stable ID and step | Declarations |
| --- | --- |
| `def:ch3-flattening`; the cut rank does not depend on the bases | `flattening`, `cutRank`, `coefficients`, `cutRank_basis_independent` |
| `def:ch3-network`; crossing wires and the crossing product | `Multigraph`, `Arrays`, `network`, `Multigraph.Crosses`, `crossingProduct` |
| The triangle of chapter 1 is a special case | `network_triangle`, `sharedLabel_triangle` |
| `example:ch3-worked-path`: the columns, the matrix, its two terms, the rank | `worked_left_values`, `worked_right_values`, `worked_matrix`, `worked_factorization`, `worked_path` |
| `thm:ch3-cut-bound`: split the wire values into `a`, `g` and `h` | `splitWires`, `split_seenInside`, `split_seenOutside` |
| The columns `L_a` and `R_a`, and `M = Σ_a L_a R_aᵀ` | `leftFactor`, `rightFactor`, `flattening_network` |
| Count the choices of `a` and conclude | `card_crossingValues`, `rank_le_crossing_product` |
| `example:ch3-path` | `four_site_path` |
| `def:ch3-shared-label`, `cor:ch3-shared-label-cuts` | `sharedLabel`, `flattening_sharedLabel_submatrix`, `le_cutRank_sharedLabel`, `sharedLabel_le_crossing_product` |
| `thm:ch3-restriction-rank`: `M' = A_S M A_{V∖S}ᵀ`, then the inverse maps | `coefficients_map`, `flattening_localMatrices`, `rank_map_le`, `exists_inverse_maps`, `rank_restriction_le` |
| `example:ch3-ghz-w` | `ghz`, `w`, `coefficients_ghz`, `coefficients_w`, `ghz_w` |
| `claim:ch3-two-site-rank`: factor the matrix through its rank | `exists_factorization`, `cutRank_eq_pairMatrix`, `tensorRank_two_sites` |
| `def:ch3-tensor-rank`; it cannot rise under local maps | `IsSumOfSimple`, `tensorRank`, `tensorRank_zero`, `tensorRank_map_le` |
| `thm:ch3-ghz-w-rank`: the slices, the determinant, the contradiction | `IsSumOfSimple.cutRank_le`, `sliceW`, `det_slices`, `not_isSumOfSimple_w`, `tensorRank_ghz_w` |
| `thm:ch3-ghz-w-restriction` | `bijective_of_cutRank`, `ghz_w_incomparable` |

Wires in Lean may have no
values, a case the text excludes. The manuscript states the last section over `ℂ`.
The definitions and results in the table had an independent correspondence review on
[#61](https://github.com/qthequartermasterman/arithmetic-tensor-geometry-textbook/pull/61#issuecomment-8045004518).
The proof of `thm:ch3-ghz-w-rank` was then reworded to match Lean.
The claim `claim:ch3-two-site-rank` was proved later and reviewed with the exercises below.

### Chapter 3 exercises

`ATG.Exercises.ChapterThree` and the modules below it solve all exercises of the chapter,
parts included. Each theorem has the name registered in the manuscript, and its proof
follows the written solution.

| Module | Exercises |
| --- | --- |
| `ChapterThree` | Direct uses of the cut bound, the worked example, sums of networks, uncrossing |
| `Constructions` | Connected graphs, trees, attaining the bound, cycles, complete graphs |
| `GHZW` | Slices and local maps of `G` and `W`, a path network for `W`, tensor rank as a restriction |
| `TwoSites` | Equal cut rank on two sites, and why the argument fails on three |
| `Slices` | The slice test |
| `Limits` | `W` as a limit, and cut rank in a limit |
| `ManySites` | The cut ranks and the tensor rank of `W_n` |

The solutions hold over every field, with these exceptions:

- The worked example has rational entries, and its exercises stay over `ℚ`. So does
  `rank_equals_error`.
- `even_tensor` and the example in `slice_test` assume `2 ≠ 0`.
- `exercise20` is about characteristic two.
- The exercises on limits need a normed field, such as `ℂ`.

A tree is a connected graph in which no wire has a second route between its ends. The number
of its wires comes from Mathlib's theorem on trees. `rank_le_iff_minors` proves the fact about
minors that `ex:ch3-cut-limit` lets the reader use. No upstream code is copied.

The exercises and `claim:ch3-two-site-rank` had an independent correspondence review on
[#82](https://github.com/qthequartermasterman/arithmetic-tensor-geometry-textbook/pull/82#issuecomment-8046028200),
and the review of the fixes is
[in the same pull request](https://github.com/qthequartermasterman/arithmetic-tensor-geometry-textbook/pull/82#issuecomment-8046103155).

## Price systems

`ATG.Tensor.PriceSystems` and the three modules below it formalize the start of the
chapter 5 draft
([#66](https://github.com/qthequartermasterman/arithmetic-tensor-geometry-textbook/issues/66),
steps 1 to 5), over an arbitrary field. `LittleCW` has the worked example of a sum whose
networks are cheap although its cut ranks are large. `SpectralPoints` has direct sums and
the axioms, and `FlatteningRanks` proves that the flattening ranks satisfy them. All names
below are in the namespace `ATG.Tensor.PriceSystems`.

| Stable ID and step | Declarations |
| --- | --- |
| `def:sum-of-networks`; the largest cost is attained | `SumOfNetworks`, `SumOfNetworks.tensor`, `SumOfNetworks.largestCost`, `SumOfNetworks.largestCost_isGreatest` |
| `prop:cable-free-sum`: the networks, and their sum | `cableFreeLabel`, `sharedLabel_cable_free_sum` |
| `thm:cuts-for-sums`: flattening is linear, the rank of a sum, the cut bound for each network | `flattenA_tensor`, `flattenB_tensor`, `flattenC_tensor`, `rank_sum_le`, `rank_flattenA_sum_le` |
| `claim:cable-free-needs-q` | `le_sum_crossing`, `cable_free_sum_card` |
| `prop:cut-sum-cost` | `cut_sum_cost_lower` |
| `example:little-cw`: the six terms, the matrix, the three networks | `littleCW`, `little_cw_three` |
| `prop:cuts-cannot-see`: a column of its own for every row, and the symmetry | `rank_flattenA_littleCW`, `littleCW_exchange`, `littleCW_rotate`, `rank_flattenings_littleCW` |
| Collect the terms by the site with the special label; the crossing products | `threeCables`, `sum_readCable`, `threeCables_tensor`, `cuts_cannot_see` |
| `claim:cuts-one-per-bit` | `tendsto_cost_per_bit`, `cut_data_one_per_bit` |
| Restriction in coordinates, and its agreement with chapter 2 | `Restricts`, `restricts_iff_restriction` |
| `def:direct-sum`, for two tensors and for `m` | `directSum`, `directSums`, `directSums_succ` |
| `lem:sum-restriction`: add the copies, then block diagonal maps | `sum_restricts_directSums`, `directSum_mono`, `add_restricts_directSum` |
| `def:spectral-point` | `IsSpectralPoint` |
| `prop:spectral-basics`: shared labels, zero tensors, nonzero tensors | `IsSpectralPoint.sharedLabel_value`, `IsSpectralPoint.zero`, `IsSpectralPoint.one_le`, `spectral_basics` |
| `lem:kronecker-rank`: `M = PQ` with one-sided inverses, then both bounds | `exists_rank_factorization`, `rank_kronecker` |
| `thm:rank-spectral`: monotone by `thm:ch3-restriction-rank` | `cutRank_family`, `rank_flattenA_mono` |
| Two diagonal blocks and zero columns; a Kronecker product; the other two sites | `rank_flattenA_directSum`, `rank_flattenA_siteProduct`, `IsSpectralPoint.exchange`, `IsSpectralPoint.rotate`, `flattenA_rank_isSpectralPoint` |

`rank_flattenA_sum_le` and `flattenA_rank_isSpectralPoint` each state the result for all
three sites. The price `log₂ F(T)` in `def:spectral-point` has no definition here yet.

The local maps in `sum_restricts_directSums`, the list of axioms in `IsSpectralPoint` and
the lemma `rank_fromBlocks_diagonal` are adapted from openai/math (Apache-2.0). The module
headers give the files and the changes.

The rest of the chapter is not formalized here. No independent correspondence review has
been done yet.

## Prices in the plane

`ATG.Geometry.PlanarPrice` proves that geometry forces the price of a shared
label: the corners of a convex polygon cost exactly half its perimeter. The
theorem assumes a price for each finite set of points that satisfies the five
rules in `IsLabelPrice`. It does not prove that tensors have such prices. The
companion does not yet connect these rules to tensors.

| Step | Declaration |
| --- | --- |
| Points inside the convex hull are free | `price_le_of_subset_hull` |
| Upper bound, adding one corner at a time | `price_le_half_path` |
| Moving every point together changes nothing | `price_translate` |
| Adding a segment costs at least its length | `price_add_segment` |
| Around a convex polygon, a linear function rises once and falls once | `variation_le` |
| Sums of edges are differences of points of the polygon | `edge_sum_mem_hull` |
| Comparison with the mirror image, and the result | `price_eq_of_edge_sums`, `price_eq_half_perimeter` |

The first four steps follow the proof of the paper's
[Theorem 5.3](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/ew.tex#L161-L245).
The paper uses the mirror image for triangles and reaches other shapes by
approximation. Here it is applied to the polygon itself, which avoids the
approximation lemma in the plane. `IsConvexPolygon` takes at least three corners
in counterclockwise order, with no three on a line.

## Mean width

`ATG.Geometry.MeanWidth` supports the chapter on perimeter and mean width
([#47](https://github.com/qthequartermasterman/arithmetic-tensor-geometry-textbook/issues/47)).
`meanWidth_eq_half_perimeter` covers every convex polygon. It includes a segment,
whose perimeter counts it twice, and a point. `meanWidth_isLabelPrice` shows that
the five rules in `IsLabelPrice` are consistent, because mean width satisfies them.
It says nothing about prices of tensors. All names below are in the namespace
`ATG.Geometry.MeanWidth` unless another is given.

| Stable ID and step | Declarations |
| --- | --- |
| `def:shadow-length`, `claim:shadow-of-hull` | `width`, `coord_image_hull` |
| `lem:segment-shadows` | `integral_abs_coord` |
| `def:mean-width`, for two points, one point and a smaller set | `meanWidth`, `meanWidth_pair`, `meanWidth_singleton`, `meanWidth_le_of_subset_hull` |
| `lem:tour-shadows`, `claim:tour-bound` | `two_extent_le_steps`, `meanWidth_le_half_tour` |
| `def:convex-circuit`, `lem:no-alternation` | `IsConvexCircuit`, `PlanarPrice.no_alternation` |
| `lem:up-and-down`: add one corner at a time | `PlanarPrice.variation_le`, `steps_eq_two_extent` |
| `thm:half-perimeter`: integrate over directions | `integral_steps`, `meanWidth_eq_half_perimeter` |
| `example:unit-triangle-width`, `example:rectangle-width` | `meanWidth_unit_triangle`, `meanWidth_rectangle` |
| `claim:perimeter-shortest`, `claim:perimeter-monotone` | `perimeter_le_tour`, `perimeter_mono` |
| `thm:averaging-cuts`: one direction, then all | `width_mul_le`, `meanWidth_mul_le_cost` |
| `claim:relay-cut-bound`: an identity matrix in the flattening, also with relays | `Output`, `sharedAmong`, `flattening_sharedAmong_submatrix`, `shared_le_crossing_product` |
| `claim:exact-network-cost`: the averaged cuts with these capacities | `exact_network_cost`; this row and the one above are in `ATG/Geometry/NetworkCost.lean` |
| `prop:mean-width-rules` | `width_submod`, `width_convex`, `meanWidth_isLabelPrice` |
| `claim:gaussian-width` | `GaussianWidth.gaussianWidth_eq_meanWidth` |
| `def:lines-meeting`, `thm:lines-meeting-hull`, `claim:lines-meeting-segment`, `claim:crossings-path` | `linesMeeting`, `linesMeeting_hull`, `linesMeeting_segment`, `crossings_path` |
| `claim:lines-through-point` | `linesMeeting_singleton` |
| `claim:share-of-lines`: lines that meet both polygons | `linesMeetingBoth`, `linesMeetingBoth_of_subset`, `share_of_lines` |
| `def:bounding-box`, `prop:box-above`, `prop:box-below` | `boxHalfPerimeter`, `meanWidth_le_box`, `box_le_mirrored`, `box_le_sqrt_two_mul` |
| `claim:box-rectangle`, `claim:box-diagonal` | `box_rectangle`, `box_diagonal` |

`claim:lines-invariant` is not formalized yet.

`ATG.Exercises.MeanWidth` proves the exercises of all three sections, following the
written solutions. They had an independent correspondence review on
[#74](https://github.com/qthequartermasterman/arithmetic-tensor-geometry-textbook/pull/74#issuecomment-8046028731).

| Exercise | Remark |
| --- | --- |
| `ex:points-on-a-line` | It also shows that leaving out an end point changes the mean width. |
| `ex:mean-width-rotate` | `turned` is the rotation about the origin. |
| `ex:disc-width` | The shadow of a disc is a set, and its length is its Lebesgue measure, because `width` is defined for finite sets. |
| `ex:sum-of-sets` | `V + W` is the set of all sums. |
| `ex:right-triangle` | The bound is stated for any wires whose cuts all have capacity at least `n`. |
| `ex:hexagon` | The center is the origin and one corner is on the first axis. |
| `ex:adding-a-corner` | `insertCorner` is the circuit with the new corner. The upper bounds of rules 3 and 5 meet the growth, so both are equalities. |
| `ex:separating-lines` | `separating` leaves out the lines through a corner, as the measure does not see them. |
| `ex:three-summands` | `sent` is the capacity of one wire across the cut around one corner. |
| `ex:estimate-length` | The average number of crossings is the measure of the lines counted with their crossings, divided by the measure of the lines that meet the square. |
| `ex:random-slope` | The last part says that lines meeting a disc have equal measure for equal ranges of directions. |
| `ex:tour-by-lines` | `two_crossings` counts the steps that a line crosses, and `double_cover` integrates the count in one direction. The proof uses `integral_steps` and `integral_width`, the integrands of `crossings_path` (`claim:crossings-path`) and `linesMeeting_hull` (`thm:lines-meeting-hull`). |
| `ex:chip-lower-bound`, `ex:chip-three-pins`, `ex:chip-four-pins` | `Connects` says that some connected part of the union of the segments contains all the pins. |
| `ex:chip-four-pins` | The four cases of the proof are the four quarters that no wire enters. |

## Rank under a small error

`ATG.Tensor.RankStability` proves the third step of the paper's Theorem 2.1, over
the real or complex numbers: an r × r matrix E with squared Frobenius norm
‖E‖² satisfies rank(1 − E) ≥ r − ‖E‖². The
[proof map](../docs/core-proof-map.md#theorem-21-as-the-first-arithmetic-result)
shows where it fits. The [chapter plan](../docs/chapter-plan.md) teaches the theorem
in chapter 11.

| Step | Declaration |
| --- | --- |
| Squared Frobenius norm, and its agreement with Mathlib's norm | `frobeniusSq`, `frobeniusSq_eq_norm_sq` |
| Bessel's inequality for each row of E | `sum_norm_sq_mulVec_le` |
| E is the identity on the kernel of 1 − E, so the kernel has dimension at most ‖E‖² | `finrank_ker_le` |
| Rank–nullity | `card_sub_frobeniusSq_le_rank` |
| Relative error ε: rank at least (1 − ε²)r | `relative_error_rank` |

The paper extends an orthonormal basis of the kernel to the whole space and
computes ‖E‖² in it. The Lean proof uses only the kernel basis and Bessel's
inequality, which gives the same bound. A written version should follow the Lean
argument, or Lean should be changed to match. The other steps of Theorem 2.1
have no Lean proof yet.
