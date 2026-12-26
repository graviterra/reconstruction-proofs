import Lake
open Lake DSL

package GraviterraTwelve where

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.37.1"

lean_lib TetraStereo where
  globs := #[.submodules `TetraStereo]

