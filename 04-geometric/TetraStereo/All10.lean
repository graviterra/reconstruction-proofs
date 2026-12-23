module
public import TetraStereo.Case22
public import TetraStereo.Case26
public import TetraStereo.Case31
public import TetraStereo.Case62
public import TetraStereo.Case88
public import TetraStereo.Case97
public import TetraStereo.Case104
public import TetraStereo.Case112
public import TetraStereo.Case121
public import TetraStereo.Case131
public import TetraStereo.Case137
@[expose] public section
/-! Graviterra · First reduction in scaled coordinates. -/
namespace Graviterra.Sieve
def subset10 : List Root := [root22, root26, root31, root62, root88, root97, root104, root112, root121, root131, root137]
theorem sieve10 : ∀ s ∈ subset10, Reduced s := by
  intro s h
  simp only [subset10, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact result22
  · exact result26
  · exact result31
  · exact result62
  · exact result88
  · exact result97
  · exact result104
  · exact result112
  · exact result121
  · exact result131
  · exact result137
end Graviterra.Sieve
