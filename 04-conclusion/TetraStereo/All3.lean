module
public import TetraStereo.Case7
public import TetraStereo.Case11
public import TetraStereo.Case35
public import TetraStereo.Case66
public import TetraStereo.Case73
public import TetraStereo.Case74
public import TetraStereo.Case85
public import TetraStereo.Case94
public import TetraStereo.Case95
public import TetraStereo.Case115
public import TetraStereo.Case124
public import TetraStereo.Case129
@[expose] public section
/-! Graviterra · First reduction in scaled coordinates. -/
namespace Graviterra.Sieve
def subset3 : List Root := [root7, root11, root35, root66, root73, root74, root85, root94, root95, root115, root124, root129]
theorem sieve03 : ∀ s ∈ subset3, Reduced s := by
  intro s h
  simp only [subset3, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact result7
  · exact result11
  · exact result35
  · exact result66
  · exact result73
  · exact result74
  · exact result85
  · exact result94
  · exact result95
  · exact result115
  · exact result124
  · exact result129
end Graviterra.Sieve
