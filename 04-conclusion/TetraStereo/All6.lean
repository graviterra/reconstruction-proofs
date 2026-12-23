module
public import TetraStereo.Case6
public import TetraStereo.Case8
public import TetraStereo.Case39
public import TetraStereo.Case41
public import TetraStereo.Case43
public import TetraStereo.Case46
public import TetraStereo.Case50
public import TetraStereo.Case53
public import TetraStereo.Case57
public import TetraStereo.Case91
public import TetraStereo.Case127
public import TetraStereo.Case133
@[expose] public section
/-! Graviterra · First reduction in scaled coordinates. -/
namespace Graviterra.Sieve
def subset6 : List Root := [root6, root8, root39, root41, root43, root46, root50, root53, root57, root91, root127, root133]
theorem sieve06 : ∀ s ∈ subset6, Reduced s := by
  intro s h
  simp only [subset6, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact result6
  · exact result8
  · exact result39
  · exact result41
  · exact result43
  · exact result46
  · exact result50
  · exact result53
  · exact result57
  · exact result91
  · exact result127
  · exact result133
end Graviterra.Sieve
