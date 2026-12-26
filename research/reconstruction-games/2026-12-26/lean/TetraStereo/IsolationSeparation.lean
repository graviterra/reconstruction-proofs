module
public import TetraStereo.GameAlternative
public import TetraStereo.SpectralTwoWeak
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.LinearAlgebra.Dual.Lemmas
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
@[expose] public noncomputable section
open Finset Matrix Module
open scoped Classical
namespace Graviterra.Isolation

variable {I J : Type} [Fintype I] [Fintype J]

def Interior (A : Matrix I J ℝ) := ∃ w, (∀ j, 0 < w j) ∧ A *ᵥ w = 0

private theorem open_orthant : IsOpen {x : J → ℝ | ∀ j, 0 < x j} := by
  simp only [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (continuous_apply j)

omit [Fintype I] in
private theorem orthant_sep (A : Matrix I J ℝ) (h : ¬Interior A) :
    ∃ f : Dual ℝ (I → ℝ), ∀ w : J → ℝ, (∀ j, 0 < w j) → f (A *ᵥ w) < 0 := by
  let K := LinearMap.ker A.mulVecLin
  let S := {x : J → ℝ | ∀ j, 0 < x j}
  have cv : Convex ℝ S := by
    intro x hx y hy a b ha hb e j
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    rcases ha.eq_or_lt with q|q
    · rw [← q,zero_mul,zero_add]
      exact mul_pos (by linarith) (hy j)
    exact add_pos_of_pos_of_nonneg (mul_pos q (hx j)) (mul_nonneg hb (hy j).le)
  have dis : Disjoint S (K : Set (J → ℝ)) :=
    Set.disjoint_left.mpr fun w hw hm => h ⟨w,hw,LinearMap.mem_ker.mp hm⟩
  obtain ⟨f,t,neg,pos⟩ := geometric_hahn_banach_open cv open_orthant K.convex dis
  have t0 : t ≤ 0 := (pos 0 K.zero_mem).trans_eq (map_zero _)
  have van (x) (hx : x ∈ K) : f x = 0 := by
    by_contra ne
    have hs := pos (((t-1)/f x) • x) (K.smul_mem _ hx)
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ ne] at hs
    linarith
  have hr : f.toLinearMap ∈ LinearMap.range A.mulVecLin.dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker]
    exact (Submodule.mem_dualAnnihilator _).mpr fun x hx => van _ hx
  obtain ⟨g,hg⟩ := hr
  refine ⟨g,fun w hw => ?_⟩
  change A.mulVecLin.dualMap g w < 0
  rw [hg]
  exact (neg w hw).trans_le t0

private theorem coefficients (f : Dual ℝ (I → ℝ)) (v : I → ℝ) :
    f v = ∑ i, f (Pi.single i 1) * v i := by
  have e : ∑ i, v i • (Pi.single i 1 : I → ℝ) = v := by
    ext i
    simp [Pi.single_apply]
  conv_lhs => rw [← e]
  rw [map_sum]
  exact sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,mul_comm]

/-- If a balanced table has no positive right null vector, it admits
a nonconstant separating vector with minimum zero and maximum one. -/
theorem normalized_separator [Nonempty I] (A : Matrix I J ℝ)
    (h : ¬Interior A) (zero : ∀ j, ∑ i, A i j = 0) :
    ∃ (z : I → ℝ) (a b : I), z a = 0 ∧ z b = 1 ∧ (∀ i, z i ∈ Set.Icc 0 1) ∧
    ∀ j, ∑ i, z i * A i j ≤ 0 := by
  obtain ⟨f,hf⟩ := orthant_sep A h
  let u (i : I) := f (Pi.single i 1)
  have neg := hf 1 (fun _ => zero_lt_one)
  have hn (j : J) : ∑ i, u i * A i j ≤ 0 := by
    have he : f (A *ᵥ Pi.single j 1) = ∑ i, u i * A i j := by
      rw [coefficients]
      exact sum_congr rfl fun i _ => by simp [u,mulVec,dotProduct,Pi.single_apply]
    rw [← he]
    by_contra! hp
    let t := - f (A *ᵥ 1) / f (A *ᵥ Pi.single j 1)
    have ht : 0 < t := div_pos (neg_pos.mpr neg) hp
    have g := hf (1 + t • Pi.single j 1) (fun i => by
      simp only [Pi.add_apply,Pi.one_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply]
      split <;> linarith)
    rw [mulVec_add,mulVec_smul,map_add,map_smul,smul_eq_mul] at g
    unfold t at g
    rw [div_mul_cancel₀ _ hp.ne'] at g
    linarith
  obtain ⟨a,_,ha⟩ := exists_min_image univ u univ_nonempty
  obtain ⟨b,_,hb⟩ := exists_max_image univ u univ_nonempty
  have hp : 0 < u b-u a := by
    by_contra! le
    have e (i) : u i = u a := by linarith [ha i (mem_univ _),hb i (mem_univ _)]
    rw [coefficients] at neg
    change ∑ i, u i * (A *ᵥ 1) i < 0 at neg
    simp only [e,← mul_sum,mulVec,dotProduct,Pi.one_apply,mul_one] at neg
    rw [sum_comm (f := fun i j => A i j)] at neg
    simp [zero] at neg
  refine ⟨fun i => (u i-u a)/(u b-u a),a,b,by simp,div_self hp.ne',?_,?_⟩
  · intro i
    exact ⟨div_nonneg (sub_nonneg.mpr (ha i (mem_univ _))) hp.le,
      (div_le_one hp).mpr (sub_le_sub (hb i (mem_univ _)) le_rfl)⟩
  · intro j
    simp only [div_mul_eq_mul_div,← sum_div,sub_mul,sum_sub_distrib,← mul_sum,zero,mul_zero,sub_zero]
    exact div_nonpos_of_nonpos_of_nonneg (hn j) hp.le
end Graviterra.Isolation
