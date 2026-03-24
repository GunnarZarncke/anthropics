import Lake
open Lake DSL

package «anthropics» where

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git"

lean_lib «Anthropics» where

lean_exe «anthropics» where
  root := `Main
