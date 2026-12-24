import Lake
open Lake DSL

package ArithmeticTensorGeometry where
  version := v!"0.1.0"

@[default_target]
lean_lib ATG where
  globs := #[.one `ATG, .submodules `ATG]
