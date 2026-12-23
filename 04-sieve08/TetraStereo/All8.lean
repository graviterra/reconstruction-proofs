module
public import TetraStereo.Case3
public import TetraStereo.Case16
public import TetraStereo.Case18
public import TetraStereo.Case24
public import TetraStereo.Case45
public import TetraStereo.Case49
public import TetraStereo.Case52
public import TetraStereo.Case60
public import TetraStereo.Case64
public import TetraStereo.Case107
public import TetraStereo.Case122
public import TetraStereo.Case134
@[expose] public section
/-! Graviterra · First reduction in scaled coordinates. -/
namespace Graviterra.Sieve
def subset8 : List Root := [root3, root16, root18, root24, root45, root49, root52, root60, root64, root107, root122, root134]
theorem sieve08 : ∀ s ∈ subset8, Reduced s := by
  intro s h
  simp only [subset8, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact result3
  · exact result16
  · exact result18
  · exact result24
  · exact result45
  · exact result49
  · exact result52
  · exact result60
  · exact result64
  · exact result107
  · exact result122
  · exact result134
end Graviterra.Sieve
