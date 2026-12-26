module
public import TetraStereo.BinarySecure
public import TetraStereo.BellmanSeries
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
@[expose] public noncomputable section
open Module Matrix Finset
open scoped Classical IntermediateField
namespace Graviterra.Absorption.Binary
open Game

open Filter Topology
variable {n p : ℕ} {x : Fin n → ℝ} {α ε : ℝ} [NeZero p]

theorem cloned_field (h : Submodule.span ℚ (Set.range x) = ℚ⟮α⟯.toSubalgebra.toSubmodule) :
    IntermediateField.adjoin ℚ (Set.range (clone p x)) = ℚ⟮α⟯ := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨j,rfl⟩
    have e : x j.1 ∈ ℚ⟮α⟯.toSubalgebra.toSubmodule := by
      rw [← h]
      exact Submodule.subset_span (Set.mem_range_self _)
    exact div_mem (show x j.1 ∈ ℚ⟮α⟯ from e) (natCast_mem _ _)
  · let F := IntermediateField.adjoin ℚ (Set.range (clone p x))
    have e : Submodule.span ℚ (Set.range x) ≤ F.toSubalgebra.toSubmodule := by
      rw [Submodule.span_le]
      rintro _ ⟨j,rfl⟩
      have u : x j / p ∈ F := IntermediateField.subset_adjoin ℚ _
        (Set.mem_range_self (f:=clone p x) (j,0))
      have v := mul_mem u (natCast_mem F p)
      rw [div_mul_cancel₀ _ (by exact_mod_cast NeZero.ne p)] at v
      exact v
    rw [h] at e
    exact fun _ a => e a

theorem near (he : 0 < ε) (h : ∀ i, |(n:ℝ)*x i - 1| < ε/4) (i : Move n p) :
    |(Fintype.card (Move n p) : ℝ)*clone p x i - 1| < ε := by
  have hp : (p:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
  simp only [clone,Move,Fintype.card_prod,Fintype.card_fin,ZMod.card,Nat.cast_mul]
  rw [mul_assoc,mul_div_cancel₀ _ hp]
  exact lt_trans (h _) (by linarith)

variable {I : Type} [Fintype I] {G : Game I I}

theorem fast (u : Mix I) (hx : ∀ a, ∑ b, u.p b * G.waiting a b ≤ ε)
    (v : Mix I) : joint v u G.waiting ≤ ε := by
  calc
    _ = ∑ a, v.p a * ∑ b, u.p b * G.waiting a b := by simp only [joint,mul_assoc,mul_sum]
    _ ≤ ∑ a, v.p a * ε := sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hx a) (v.nonneg _)
    _ = _ := by rw [← sum_mul,v.prob,one_mul]

theorem all_limits (hb : Spectral.Binary G) (r : Row I I) (c : Col I I) (h : Hist I I) :
    ∃ z, Tendsto (fun k => G.stage r c k h) atTop (𝓝 z) := by
  have mono : Monotone (fun k => G.stage r c k h) := by
    apply monotone_nat_of_le_succ
    intro k
    induction k generalizing h with
    | zero =>
      simp only [stage]
      conv_lhs => rw [← joint_const (r h) (c h) 0]
      apply joint_mono
      intro i j
      split
      · exact le_rfl
      · rename_i hh
        rcases hb i j hh with e|e <;> simp [e]
    | succ k ih =>
      conv_lhs => rw [stage]
      conv_rhs => rw [stage]
      apply joint_mono
      intro i j
      split
      · exact ih _
      · exact le_rfl
  exact ⟨_,tendsto_atTop_ciSup mono ⟨G.rewardBound,by
    rintro _ ⟨k,rfl⟩
    exact (le_abs_self _).trans (G.stage_bound r c k h)⟩⟩
end Graviterra.Absorption.Binary
