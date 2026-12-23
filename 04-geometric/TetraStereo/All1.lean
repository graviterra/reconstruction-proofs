module
public import TetraStereo.Case0
public import TetraStereo.Case33
public import TetraStereo.Case36
public import TetraStereo.Case51
public import TetraStereo.Case68
public import TetraStereo.Case69
public import TetraStereo.Case76
public import TetraStereo.Case79
public import TetraStereo.Case83
public import TetraStereo.Case100
public import TetraStereo.Case109
public import TetraStereo.Case119
@[expose] public section
/-! Graviterra · First reduction in scaled coordinates. -/
namespace Graviterra.Sieve
def subset1 : List Root := [root0, root33, root36, root51, root68, root69, root76, root79, root83, root100, root109, root119]
theorem sieve01 : ∀ s ∈ subset1, Reduced s := by
  intro s h
  simp only [subset1, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact result0
  · exact result33
  · exact result36
  · exact result51
  · exact result68
  · exact result69
  · exact result76
  · exact result79
  · exact result83
  · exact result100
  · exact result109
  · exact result119
end Graviterra.Sieve
