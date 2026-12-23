module
public import TetraStereo.Case12
public import TetraStereo.Case25
public import TetraStereo.Case29
public import TetraStereo.Case30
public import TetraStereo.Case86
public import TetraStereo.Case87
public import TetraStereo.Case96
public import TetraStereo.Case111
public import TetraStereo.Case120
public import TetraStereo.Case130
public import TetraStereo.Case136
@[expose] public section
/-! Graviterra · First reduction in scaled coordinates. -/
namespace Graviterra.Sieve
def subset9 : List Root := [root12, root25, root29, root30, root86, root87, root96, root111, root120, root130, root136]
theorem sieve09 : ∀ s ∈ subset9, Reduced s := by
  intro s h
  simp only [subset9, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact result12
  · exact result25
  · exact result29
  · exact result30
  · exact result86
  · exact result87
  · exact result96
  · exact result111
  · exact result120
  · exact result130
  · exact result136
end Graviterra.Sieve
