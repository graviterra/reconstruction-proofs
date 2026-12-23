module
public import TetraStereo.Case1
public import TetraStereo.Case9
public import TetraStereo.Case13
public import TetraStereo.Case19
public import TetraStereo.Case21
public import TetraStereo.Case42
public import TetraStereo.Case54
public import TetraStereo.Case59
public import TetraStereo.Case71
public import TetraStereo.Case75
public import TetraStereo.Case118
public import TetraStereo.Case139
@[expose] public section
/-! Graviterra · First reduction in scaled coordinates. -/
namespace Graviterra.Sieve
def subset5 : List Root := [root1, root9, root13, root19, root21, root42, root54, root59, root71, root75, root118, root139]
theorem sieve05 : ∀ s ∈ subset5, Reduced s := by
  intro s h
  simp only [subset5, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact result1
  · exact result9
  · exact result13
  · exact result19
  · exact result21
  · exact result42
  · exact result54
  · exact result59
  · exact result71
  · exact result75
  · exact result118
  · exact result139
end Graviterra.Sieve
