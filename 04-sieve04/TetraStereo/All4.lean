module
public import TetraStereo.Case2
public import TetraStereo.Case5
public import TetraStereo.Case14
public import TetraStereo.Case32
public import TetraStereo.Case38
public import TetraStereo.Case55
public import TetraStereo.Case77
public import TetraStereo.Case90
public import TetraStereo.Case93
public import TetraStereo.Case105
public import TetraStereo.Case126
public import TetraStereo.Case135
@[expose] public section
/-! Graviterra · First reduction in scaled coordinates. -/
namespace Graviterra.Sieve
def subset4 : List Root := [root2, root5, root14, root32, root38, root55, root77, root90, root93, root105, root126, root135]
theorem sieve04 : ∀ s ∈ subset4, Reduced s := by
  intro s h
  simp only [subset4, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact result2
  · exact result5
  · exact result14
  · exact result32
  · exact result38
  · exact result55
  · exact result77
  · exact result90
  · exact result93
  · exact result105
  · exact result126
  · exact result135
end Graviterra.Sieve
