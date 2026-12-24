import Lake
open Lake DSL

package ArithmeticTensorGeometry where
  version := v!"0.1.0"

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "d13f23b723b8a846827a245b89c10fc7d3f11612"

@[default_target]
lean_lib ATG where
  globs := #[.one `ATG, .submodules `ATG]
