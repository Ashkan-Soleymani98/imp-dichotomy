import Lake
open Lake DSL

package impDichotomy where
  description := "A Lean formalization of the dichotomy for CSP-based ideal membership"
  license := "Apache-2.0"

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.24.0"

@[default_target]
lean_lib ImpDichotomy
