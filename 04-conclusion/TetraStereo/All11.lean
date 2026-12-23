module
public import TetraStereo.Case23
public import TetraStereo.Case37
public import TetraStereo.Case47
public import TetraStereo.Case63
public import TetraStereo.Case89
public import TetraStereo.Case102
public import TetraStereo.Case110
public import TetraStereo.Case114
public import TetraStereo.Case125
public import TetraStereo.Case132
public import TetraStereo.Case138
@[expose] public section
/-! Graviterra · First reduction in scaled coordinates. -/
namespace Graviterra.Sieve
def subset11 : List Root := [root23, root37, root47, root63, root89, root102, root110, root114, root125, root132, root138]
theorem sieve11 : ∀ s ∈ subset11, Reduced s := by
  intro s h
  simp only [subset11, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact result23
  · exact result37
  · exact result47
  · exact result63
  · exact result89
  · exact result102
  · exact result110
  · exact result114
  · exact result125
  · exact result132
  · exact result138
end Graviterra.Sieve
