# Lean companion scaffold

This core-Lean package builds a fixture. The local definition
`ATG.Fixture.Injective` and theorem `ATG.Fixture.injective_comp` match the
statements and two-step argument in the LaTeX fixture. Their printed IDs are
`fixture:injective` and `fixture:injective-comp`.

## Build

Install [elan](https://github.com/leanprover/elan), then from the repository root:

```sh
cd lean
lake build
```

`lean-toolchain` selects Lean 4.36.0. `lake-manifest.json` records the Lake
package resolution. The scaffold has no external package dependencies. Lake
stores generated files under `.lake/`, which is ignored. On a machine without
that toolchain installed, elan needs network access to install it.

Locally, `lake clean && lake build` passed with Lean 4.36.0. The library
target includes every `ATG` submodule, including unimported exercises. A
temporary, unimported `ATG/Exercises/BuildCheck.lean` containing
`def broken : Nat := "wrong"` made the build fail with a type mismatch.
The clean rebuild passed after removing that module. Lean reported no axiom
dependencies for `ATG.Fixture.injective_comp`. Issue [#6](https://github.com/qthequartermasterman/arithmetic-tensor-geometry-textbook/issues/6)
tracks extending the checks to the manuscript.

## Audit the companion

Run from the repository root.

```sh
lean/check-axioms.sh
bash scripts/build-book.sh
lean/check-axioms.sh book/build/lean-names.txt
```

The first command compiles and audits every declaration defined in an `ATG`
module, including unimported exercise modules and declarations outside the
`ATG` namespace. With a name list it also checks that each exact manuscript
name resolves and audits the declaration, including names from imports.
Lean computes transitive axiom dependencies. The accepted foundational axioms
are `propext`, `Classical.choice`, and `Quot.sound`. Any other axiom,
including `sorryAx`, fails the check. GitHub Actions runs the same audit.

## Focused upstream import

The [openai/math repository](https://github.com/openai/math) was inspected at
commit [`25d68c071b4859f800ddbe07a3d51f37830104d2`](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2).
Its [license](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/LICENSE)
is Apache 2.0. Check its terms and any third-party dependency licenses before
redistribution. No upstream material is copied into this scaffold.

The upstream [Lake configuration](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/lakefile.lean)
sets a fixed Lean 4.34.1 toolchain and declares dependencies for its whole
research library. The textbook fixture uses Lean 4.36.0 and has no upstream
dependencies. An earlier attempt to add OpenAI's whole package reached checkout
and timed out. A smaller experiment built the exact import closure of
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

The build used the Mathlib cache and completed 9,102 Lake jobs on arm64 macOS.
The probe directory occupied about 8.3 GiB after the build. The separate sparse
upstream checkout occupied 3.2 GiB. Both declarations reported only
`propext`, `Classical.choice` and `Quot.sound`. This establishes import and
axiom evidence for those declarations under the tested pins. The [core proof
map](../docs/core-proof-map.md) gives their actual hypotheses and identifies
which arithmetic statements still need formal counterparts.

A textbook dependency decision remains open in
[issue #4](https://github.com/qthequartermasterman/arithmetic-tensor-geometry-textbook/issues/4).
The focused probe is local, outside the normal CI build, and did not validate
the whole upstream package. Before incorporating upstream source into this
repository or a release, verify the Apache 2.0 notices and the licenses of
its dependencies.
