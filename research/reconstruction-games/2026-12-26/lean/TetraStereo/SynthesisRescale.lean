module
public import TetraStereo.SynthesisPlay

@[expose] public section
/-! Graviterra · Changing terminal rewards leaves perpetual play at zero. -/
noncomputable section
namespace Graviterra.Absorption.Binary
open Finset Matrix Filter Topology Game Module
open scoped Classical IntermediateField
variable {I : Type} [Fintype I] {G : Game I I}
  {u v : Mix I} {θ ε α : ℝ} {l b : ℚ}


def changeRewards (G : Game I I) (l b : ℚ) : Game I I where
  loop := G.loop
  reward i j := l + b*G.reward i j

omit [Fintype I] in
theorem changed_gap (G : Game I I) (l b : ℚ) (i j : I) :
    (changeRewards G l b).gap ((l:ℝ)+b*θ) i j = (b:ℝ)*G.gap θ i j := by
  by_cases h : G.loop i j <;> simp [Game.gap,changeRewards,h]
  ring

theorem changed_stage (G : Game I I) (l b : ℚ)
    (r : Row I I) (c : Col I I) (k : ℕ) (h : Hist I I) :
    (changeRewards G l b).stage r c k h =
      (l:ℝ)*(changeRewards G 1 0).stage r c k h + (b:ℝ)*G.stage r c k h := by
  induction k generalizing h with
  | zero => simp [stage]
  | succ k ih =>
    rw [stage,stage,stage]
    simp only [joint,mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    by_cases e : G.loop i j
    · rw [ite_eq_left (show (changeRewards G l b).loop i j from e),
        ite_eq_left (show (changeRewards G 1 0).loop i j from e),ite_eq_left e,ih]
      ring
    · simp [changeRewards,e]
      ring

theorem changed_limits (hb : Spectral.Binary G) (l b : ℚ)
    (r : Row I I) (c : Col I I) (h : Hist I I) :
    ∃ z, Tendsto (fun k => (changeRewards G l b).stage r c k h) atTop (𝓝 z) := by
  have ht : Spectral.Binary (changeRewards G 1 0) := by
    intro i j _
    simp [changeRewards]
  obtain ⟨x,hx⟩ := all_limits ht r c h
  obtain ⟨y,hy⟩ := all_limits hb r c h
  simp only [changed_stage G l b]
  exact ⟨_,(hx.const_mul (l:ℝ)).add (hy.const_mul (b:ℝ))⟩

theorem changed_eq (l b : ℚ) (hx : G.rowEqual u.p θ) (hy : G.colEqual v.p θ) :
    (changeRewards G l b).rowEqual u.p ((l:ℝ)+b*θ) ∧
      (changeRewards G l b).colEqual v.p ((l:ℝ)+b*θ) := by
  refine ⟨⟨hx.1,hx.2.1,fun j => ?_⟩,hy.1,hy.2.1,fun i => ?_⟩
  · simp only [changed_gap,mul_left_comm (u.p _) (b:ℝ),← mul_sum,hx.2.2,mul_zero]
  · simp only [changed_gap,mul_left_comm (v.p _) (b:ℝ),← mul_sum,hy.2.2,mul_zero]

theorem changed_field (l b : ℚ) (hb : b ≠ 0) (θ : ℝ) :
    ℚ⟮θ⟯ = ℚ⟮(l:ℝ)+b*θ⟯ := by
  apply le_antisymm <;> rw [IntermediateField.adjoin_simple_le_iff]
  · have h := IntermediateField.mem_adjoin_simple_self ℚ ((l:ℝ)+b*θ)
    have t := div_mem (sub_mem h (show (l:ℝ) ∈ ℚ⟮(l:ℝ)+b*θ⟯ by simp))
      (show (b:ℝ) ∈ ℚ⟮(l:ℝ)+b*θ⟯ by simp)
    rw [add_sub_cancel_left,mul_div_cancel_left₀ _ (by exact_mod_cast hb)] at t
    exact t
  · exact add_mem (by simp) (mul_mem (by simp)
      (IntermediateField.mem_adjoin_simple_self ℚ θ))

variable [Nonempty I]

theorem changed_secure (h : Realizes G u v θ ε) (he : 0 < ε) (hu : ε < 1)
    (l b : ℚ) (hb : b ≠ 0) :
    (center (changeRewards G l b) ((l:ℝ)+b*θ)).rank + 1 = Fintype.card I ∧
    Plays (changeRewards G l b) ((l:ℝ)+b*θ) u v := by
  obtain ⟨a,d⟩ := h.equations he hu
  obtain ⟨x,y⟩ := changed_eq l b a d
  refine secure u v x y (fun z hz => h.right he hu z fun i => ?_)
  have hh := hz i
  simp only [changed_gap,mul_assoc,←mul_sum] at hh
  exact (mul_eq_zero.mp hh).resolve_left (by exact_mod_cast hb)

end Graviterra.Absorption.Binary
