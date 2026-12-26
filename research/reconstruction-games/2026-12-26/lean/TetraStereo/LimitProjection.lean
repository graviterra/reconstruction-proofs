module
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.Order.Round
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
/-! Graviterra · A finite-dimensional transference bound by projection. -/
@[expose] public noncomputable section
open Finset Module
open scoped RealInnerProductSpace
namespace Graviterra.Transfer
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def separated (H : AddSubgroup E) : Prop :=
  ∃ s : ℝ, 0 < s ∧ ∀ z ∈ H, z ≠ 0 → s ≤ ‖z‖

omit [InnerProductSpace ℝ E] in
theorem shortest {H : AddSubgroup E} (hs : separated H) (ne : ∃ u ∈ H, u ≠ 0) :
    ∃ u ∈ H, u ≠ 0 ∧ ∀ z ∈ H, z ≠ 0 → 2 * ‖u‖ ≤ 3 * ‖z‖ := by
  let S := {r : ℝ | ∃ z ∈ H, z ≠ 0 ∧ ‖z‖ = r}
  obtain ⟨s,hp,hb⟩ := hs
  obtain ⟨v,hv,hv'⟩ := ne
  have h : S.Nonempty := ⟨_,v,hv,hv',rfl⟩
  have hl : s ∈ lowerBounds S := by
    rintro r ⟨z,hz,hz',rfl⟩
    exact hb z hz hz'
  have h1 := hp.trans_le (le_csInf h hl)
  obtain ⟨_,⟨u,hu,hn,rfl⟩,he⟩ := exists_lt_of_csInf_lt h
    (show sInf S < 3*sInf S/2 by linarith)
  refine ⟨u,hu,hn,fun z hz hz' => ?_⟩
  have := csInf_le (s := S) ⟨s,hl⟩ (a := ‖z‖) ⟨z,hz,hz',rfl⟩
  linarith

def plane (V : Submodule ℝ E) (u : E) : Submodule ℝ E where
  carrier := {v | v ∈ V ∧ ⟪v,u⟫ = 0}
  zero_mem' := ⟨V.zero_mem,inner_zero_left _⟩
  add_mem' := fun {v w} hv hw => ⟨V.add_mem hv.1 hw.1,by rw [inner_add_left,hv.2,hw.2,add_zero]⟩
  smul_mem' := fun r _ hv => ⟨V.smul_mem r hv.1,by rw [real_inner_smul_left,hv.2,mul_zero]⟩

def proj (H : AddSubgroup E) (u : E) : AddSubgroup E where
  carrier := {v | ⟪v,u⟫ = 0 ∧ ∃ t : ℝ, v + t • u ∈ H}
  zero_mem' := ⟨inner_zero_left _,0,by simp⟩
  add_mem' := by
    rintro v w ⟨hv,t,ht⟩ ⟨hw,s,hs⟩
    refine ⟨by rw [inner_add_left,hv,hw,add_zero],t+s,?_⟩
    rw [add_smul,add_add_add_comm]
    exact H.add_mem ht hs
  neg_mem' := by
    rintro v ⟨hv,t,ht⟩
    exact ⟨by rw [inner_neg_left,hv,neg_zero],-t,by rw [neg_smul,← neg_add];exact H.neg_mem ht⟩

theorem back {H : AddSubgroup E} {u : E} (hu : u ∈ H)
    (short : ∀ z ∈ H, z ≠ 0 → 2 * ‖u‖ ≤ 3 * ‖z‖)
    {v : E} (hv : v ∈ proj H u) (hne : v ≠ 0) :
    ∃ t : ℝ, v+t • u ∈ H ∧ v+t • u ≠ 0 ∧ ‖v+t • u‖ ≤ 4*‖v‖ := by
  obtain ⟨he,r,hr⟩ := hv
  let t := r-(round r:ℝ)
  have ht : v+t • u ∈ H := by
    unfold t
    rw [sub_smul,← add_sub_assoc, Int.cast_smul_eq_zsmul]
    exact H.sub_mem hr (H.zsmul_mem hu _)
  have hn : v+t • u ≠ 0 := by
    intro e
    have h := congrArg (fun w => ⟪v,w⟫) e
    simp only [inner_add_right,real_inner_smul_right,he,mul_zero,add_zero,inner_zero_right,
      real_inner_self_eq_norm_sq] at h
    exact (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)) h
  have h : ‖t • u‖ ≤ (1/2:ℝ)*‖u‖ := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (abs_sub_round r) (norm_nonneg _)
  exact ⟨t,ht,hn,by linarith [norm_add_le v (t • u), short _ ht hn]⟩

theorem sep_proj {H : AddSubgroup E} {u : E} (hu : u ∈ H) (hs : separated H)
    (short : ∀ z ∈ H, z ≠ 0 → 2 * ‖u‖ ≤ 3 * ‖z‖) : separated (proj H u) := by
  obtain ⟨s,hp,hb⟩ := hs
  refine ⟨s/4,by linarith,fun v hv hn => ?_⟩
  obtain ⟨t,ht,hn',he⟩ := back hu short hv hn
  linarith [hb _ ht hn']
end Graviterra.Transfer

