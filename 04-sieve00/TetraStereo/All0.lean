module
public import TetraStereo.Case15
public import TetraStereo.Case28
public import TetraStereo.Case56
public import TetraStereo.Case65
public import TetraStereo.Case67
public import TetraStereo.Case78
public import TetraStereo.Case82
public import TetraStereo.Case99
public import TetraStereo.Case103
public import TetraStereo.Case108
public import TetraStereo.Case117
@[expose] public section
/-! Graviterra · First reduction in scaled coordinates. -/
namespace Graviterra.Sieve
def subset0 : List Root := [root15, root28, root56, root65, root67, root78, root82, root99, root103, root108, root117]
theorem sieve00 : ∀ s ∈ subset0, Reduced s := by
  intro s h
  simp only [subset0, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact result15
  · exact result28
  · exact result56
  · exact result65
  · exact result67
  · exact result78
  · exact result82
  · exact result99
  · exact result103
  · exact result108
  · exact result117
end Graviterra.Sieve
