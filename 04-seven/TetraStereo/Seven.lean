module
public import TetraStereo.Orbits
public import TetraStereo.Class7
public import TetraStereo.Bounds

/-! Graviterra · Exact values for four probes and seven copies. -/
namespace Graviterra.Four
open Graviterra.Uniform

public theorem at_seven : J 4 7 = 13 ∧ H 4 7 = 13 := by
  have u := one_missing (by decide +kernel) excluded7
  have l := witnessed.2.2.2.2.2.2.1
  have j := (upper 4 7).1
  omega

#print axioms at_seven
end Graviterra.Four
