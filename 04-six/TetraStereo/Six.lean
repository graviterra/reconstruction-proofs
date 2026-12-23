module
public import TetraStereo.Orbits
public import TetraStereo.Class6
public import TetraStereo.Bounds

/-! Graviterra · Exact values for four probes and six copies. -/
namespace Graviterra.Four
open Graviterra.Uniform

public theorem at_six : J 4 6 = 12 ∧ H 4 6 = 12 := by
  have u := two_missing (by decide +kernel) excluded6
  have l := witnessed.2.2.2.2.2.1
  have j := (upper 4 6).1
  omega

#print axioms at_six
end Graviterra.Four
