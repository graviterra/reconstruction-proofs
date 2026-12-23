module
public import TetraStereo.Case4
public import TetraStereo.Case17
public import TetraStereo.Case20
public import TetraStereo.Case27
public import TetraStereo.Case40
public import TetraStereo.Case44
public import TetraStereo.Case48
public import TetraStereo.Case58
public import TetraStereo.Case81
public import TetraStereo.Case98
public import TetraStereo.Case106
public import TetraStereo.Case116
@[expose] public section
/-! Graviterra · First reduction in scaled coordinates. -/
namespace Graviterra.Sieve
def subset7 : List Root := [root4, root17, root20, root27, root40, root44, root48, root58, root81, root98, root106, root116]
theorem sieve07 : ∀ s ∈ subset7, Reduced s := by
  intro s h
  simp only [subset7, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact result4
  · exact result17
  · exact result20
  · exact result27
  · exact result40
  · exact result44
  · exact result48
  · exact result58
  · exact result81
  · exact result98
  · exact result106
  · exact result116
end Graviterra.Sieve
