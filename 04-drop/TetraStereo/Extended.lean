module
public import TetraStereo.Bounds
public import TetraStereo.Check5

/-! Graviterra · The recovery immediately after the first drop. -/
namespace Graviterra.Four
open Graviterra.Uniform

public theorem recovery : J 4 5 = 12 ∧ H 4 5 = 12 := by
  have l := witnessed.2.2.2.2.1
  have u := (upper 4 5).1
  have high := at5
  omega

#print axioms recovery
end Graviterra.Four
