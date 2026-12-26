module
public import TetraStereo.SmallCubic

@[expose] public noncomputable section
/-! Graviterra · The explicit cubic game and its positive-reward shift. -/
open Finset
open scoped Classical
namespace Graviterra.Absorption.Small.Cubic
open Game

def exampleGame (s : ℚ) : Game (Fin 3) (Fin 3) where
  loop i j := i=j ∧ i ≠ 0
  reward i j := if i=j ∧ i ≠ 0 then 0 else
    ![![0,2,2],![2,0,0],![2,1,0]] i j + s

def left (α : ℝ) : Fin 3 → ℝ := ![1,(2-α)/α,(2-α)/(α-1)]
def right (α : ℝ) : Fin 3 → ℝ := ![1,(2-α)/(α-1),(2-α)/α]

theorem laws {α : ℝ} (lo : 1 < α) (hi : α < 2) (e : α^3-8*α^2+12*α-4=0) (s : ℚ) :
    (exampleGame s).rowEqual (left α) (α+s) ∧
    (exampleGame s).colEqual (right α) (α+s) := by
  have h : 0 < α := zero_lt_one.trans lo
  have a := sub_pos.mpr hi
  have b := sub_pos.mpr lo
  constructor
  · refine ⟨fun i => ?_,fun _ => ⟨0,by simp [exampleGame]⟩,fun j => ?_⟩
    · fin_cases i <;> simp [left] <;> positivity
    · fin_cases j <;> norm_num [Fin.sum_univ_succ,left,gap,exampleGame] <;>
        field_simp <;> first | ring1 | linarith
  · refine ⟨fun j => ?_,fun i => ⟨0,by simp [exampleGame]⟩,fun i => ?_⟩
    · fin_cases j <;> simp [right] <;> positivity
    · fin_cases i <;> norm_num [Fin.sum_univ_succ,right,gap,exampleGame] <;>
        field_simp <;> first | ring1 | linarith

theorem positive : ∀ i j, ¬(exampleGame 1).loop i j → 0 < (exampleGame 1).reward i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [exampleGame]

theorem example_values : ∃ α : ℝ, 1 < α ∧ α < 2 ∧ minpoly ℚ α = p ∧
    (minpoly ℚ α).natDegree = 3 ∧ ∀ s : ℚ,
    (exampleGame s).StrongValue (α+s) ∧ (exampleGame s).Uniform (α+s) ∧
    (exampleGame s).Discounted (α+s) ∧ (exampleGame s).Limit (α+s) := by
  obtain ⟨α,lo,hi,e,m,d⟩ := target
  refine ⟨α,lo,hi,m,d,fun s => ?_⟩
  have h := strong ⟨_,_,laws lo hi e s⟩
  exact ⟨h,h.uniform,h.discounted,has_limit h⟩

end Graviterra.Absorption.Small.Cubic
