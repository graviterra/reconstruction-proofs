module
public import TetraStereo.Case10
public import TetraStereo.Case34
public import TetraStereo.Case61
public import TetraStereo.Case70
public import TetraStereo.Case72
public import TetraStereo.Case80
public import TetraStereo.Case84
public import TetraStereo.Case92
public import TetraStereo.Case101
public import TetraStereo.Case113
public import TetraStereo.Case123
public import TetraStereo.Case128
@[expose] public section
/-! Graviterra · First reduction in scaled coordinates. -/
namespace Graviterra.Sieve
def subset2 : List Root := [root10, root34, root61, root70, root72, root80, root84, root92, root101, root113, root123, root128]
theorem sieve02 : ∀ s ∈ subset2, Reduced s := by
  intro s h
  simp only [subset2, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact result10
  · exact result34
  · exact result61
  · exact result70
  · exact result72
  · exact result80
  · exact result84
  · exact result92
  · exact result101
  · exact result113
  · exact result123
  · exact result128
end Graviterra.Sieve
