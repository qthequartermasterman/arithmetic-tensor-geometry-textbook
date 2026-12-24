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

On this machine, `lake clean && lake build` completed successfully with Lean 4.36.0. The library target includes every `ATG` submodule, including unimported exercises. A temporary, unimported `ATG/Exercises/BuildCheck.lean` containing `def broken : Nat := "wrong"` made `lake build` fail with a type mismatch; it was removed before the clean rebuild. The
build includes `#print axioms ATG.Fixture.injective_comp`, which reported that
the theorem does not depend on any axioms. Issue [#6](https://github.com/qthequartermasterman/arithmetic-tensor-geometry-textbook/issues/6)
tracks automated coverage and transitive axiom checks.

## Upstream evaluation pending

The [openai/math repository](https://github.com/openai/math) was inspected at
commit [`25d68c071b4859f800ddbe07a3d51f37830104d2`](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2).
Its [license](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/LICENSE)
is Apache 2.0. Check its terms and any third-party dependency licenses before
redistribution. No upstream material is copied into this scaffold.

At that revision, its [Lean toolchain](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/lean-toolchain)
selects Lean 4.34.1, while its [Lake configuration](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/lakefile.lean)
sets a fixed toolchain and declares many pinned dependencies, including Mathlib.
Its [README](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/README.md)
recommends compiling small portions. These facts do not establish that the
package is compatible with this scaffold or that any particular declaration is
usable. The upstream dependency and a relevant import have not been built or
audited; their evaluation remains pending. A direct sandboxed `git ls-remote` attempt was
blocked by DNS resolution. With network access approved, a temporary Lake package
requiring the exact Git revision and `lean` subdirectory ran `lake update` for
45 seconds: it began fetching and checking out OAI, but timed out before
resolution completed. No import or upstream build was reached, so no complete
compute or storage requirement can be inferred from this bounded attempt.
Choose compatible pins and check
specific declarations, transitive axioms, and proof correspondence before using
upstream results.
