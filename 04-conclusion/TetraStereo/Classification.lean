module
public import TetraStereo.SmoothJoin

/-! # Graviterra · Smooth classification from the exact finite certificate -/
@[expose] public section
noncomputable section
namespace Graviterra.Smooth
open Finset
def table (k : Fin 3) := if k.val = 0 then row0.toFinset else if k.val = 1 then row1.toFinset else row2.toFinset
def unit : Q := ⟨1,1,1,1⟩

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
theorem lower {N : ℕ} {w q : Q} {U : Finset Q} (h : Frame N w q U) :
    29 ≤ N ∧ (N ≤ 29 → N = 29 ∧ w = unit ∧ q = top ∧ ∃ k, U = table k) := by
  by_cases le : N ≤ 29
  · obtain ⟨rfl,e⟩ := checked q (top_mem h le) U (reduce h)
    have t := (cap h).2
    have cost30 : wt top = 30 := by rfl
    refine ⟨by omega,fun _ => ⟨by omega,price h (by omega),rfl,?_⟩⟩
    rcases e with e|e|e
    · exact ⟨0,e⟩
    · exact ⟨1,e⟩
    exact ⟨2,e⟩
  exact ⟨by omega,fun l => (le l).elim⟩

#print axioms lower
end Graviterra.Smooth
end
