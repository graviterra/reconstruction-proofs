module
public import TetraStereo.SpectralEndpoints
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-! # Graviterra. Erasures at full algebraic degree -/
@[expose] public section
noncomputable section
namespace Graviterra.Spectral
open Polynomial Finset Submodule
variable {I : Type*} [Fintype I] [DecidableEq I]

structure Eigen (E : I → Finset I) (z : ℂ) (v : I → ℂ) : Prop where
  ne : v ≠ 0
  eq (i : I) : z*v i = (∑ j, v j) - ∑ j ∈ E i, v j

def col (E : I → Finset I) (j : I) := univ.filter fun i => j ∈ E i

@[simp] theorem col_mem {E : I → Finset I} {i j : I} : i ∈ col E j ↔ j ∈ E i := by
  simp [col]

def active (E : I → Finset I) := univ.filter fun j => col E j ≠ ∅

variable {E : I → Finset I} {z : ℂ} {v : I → ℂ}

omit [DecidableEq I] in
theorem deg_le_rank (h : Eigen E z v) {S : Submodule ℚ ℂ} [Module.Finite ℚ S]
    (hs : ∀ i, z*v i ∈ S) (hz : z ≠ 0) :
    (minpoly ℚ z).natDegree ≤ Module.finrank ℚ S := by
  have hmem (a : ℂ) (ha : a ∈ span ℚ (Set.range v)) : z*a ∈ S := by
    induction ha using span_induction with
    | mem x hx => obtain ⟨i,rfl⟩ := hx; exact hs i
    | zero => simp
    | add _ _ _ _ ha hb => rw [mul_add]; exact S.add_mem ha hb
    | smul c a _ ha => rw [mul_smul_comm]; exact S.smul_mem c ha
  have hstable (i : I) : z*v i ∈ span ℚ (Set.range v) := by
    rw [h.eq]
    exact sub_mem (sum_mem fun j _ => subset_span (Set.mem_range_self j))
      (sum_mem fun j _ => subset_span (Set.mem_range_self j))
  have hclosed (a : ℂ) (ha : a ∈ span ℚ (Set.range v)) : z*a ∈ span ℚ (Set.range v) := by
    induction ha using span_induction with
    | mem x hx => obtain ⟨i,rfl⟩ := hx; exact hstable i
    | zero => simp
    | add _ _ _ _ ha hb => rw [mul_add]; exact add_mem ha hb
    | smul c a _ ha => rw [mul_smul_comm]; exact smul_mem _ c ha
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.mp h.ne
  have hpow (k : ℕ) : z^k*v i ∈ span ℚ (Set.range v) := by
    induction k with
    | zero => simpa using (subset_span (R := ℚ) (Set.mem_range_self (f := v) i))
    | succ k hk => rw [pow_succ',mul_assoc]; exact hclosed _ hk
  let f := LinearMap.mulRight ℚ (z * v i)
  have hinj : Function.Injective f := by
    intro a b he
    exact mul_right_cancel₀ (mul_ne_zero hz hi) he
  have li := (linearIndependent_pow (K := ℚ) z).map' f (LinearMap.ker_eq_bot.mpr hinj)
  have hle := Submodule.finrank_mono (t := S) (s := span ℚ
    (Set.range (f ∘ (fun k : Fin (minpoly ℚ z).natDegree => z^(k:ℕ))))) (by
    apply span_le.mpr
    rintro _ ⟨k,rfl⟩
    change z^(k:ℕ) * (z * v i) ∈ S
    rw [mul_left_comm]
    exact hmem _ (hpow _))
  rwa [finrank_span_eq_card li, Fintype.card_fin] at hle

omit [DecidableEq I] in
theorem Eigen.li (h : Eigen E z v) (hz : z ≠ 0)
    (hd : (minpoly ℚ z).natDegree = Fintype.card I) : LinearIndependent ℚ v := by
  rw [linearIndependent_iff_card_le_finrank_span, ←hd]
  let := Module.Finite.span_of_finite ℚ (Set.finite_range v)
  apply deg_le_rank h _ hz
  intro i
  rw [h.eq]
  exact sub_mem (sum_mem fun j _ => subset_span (Set.mem_range_self j))
    (sum_mem fun j _ => subset_span (Set.mem_range_self j))

theorem Eigen.active_card (h : Eigen E z v) (hz : z ≠ 0)
    (hd : (minpoly ℚ z).natDegree = Fintype.card I) :
    Fintype.card I ≤ (active E).card + 1 := by
  let g : Option (active E) → ℂ := fun o => o.elim (∑ i, v i) fun i => v i.val
  have hm : ∀ i, z*v i ∈ span ℚ (Set.range g) := by
    intro i
    rw [h.eq]
    refine sub_mem (subset_span ⟨none,rfl⟩) (sum_mem fun j hj => ?_)
    have he : col E j ≠ ∅ := Finset.ne_empty_iff_nonempty.mpr ⟨i,col_mem.mpr hj⟩
    exact subset_span ⟨some ⟨j,mem_filter.mpr ⟨mem_univ _,he⟩⟩,rfl⟩
  let := Module.Finite.span_of_finite ℚ (Set.finite_range g)
  have hb := (deg_le_rank h hm hz).trans (finrank_range_le_card g)
  simpa [hd] using hb


def cost (E : I → Finset I) (y : I → ℝ) := ∑ i, ∑ j ∈ E i, y j

def edges (E : I → Finset I) := ∑ i, (E i).card

theorem cost_lower (E : I → Finset I) (y : I → ℝ) {d : ℝ} (hy : ∀ i, d ≤ y i) :
    (∑ j ∈ active E, y j) + ((edges E : ℝ) - (active E).card)*d ≤ cost E y := by
  have sum (g : I → ℝ) : cost E g = ∑ j, ∑ _i ∈ col E j, g j := by
    simp only [cost,col,sum_filter]
    rw [sum_comm]
    simp
  have h : (∑ j ∈ active E, (y j - d)) ≤ cost E (fun j => y j - d) := by
    rw [sum]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (active E))
      (f := fun j => ∑ _i ∈ col E j, (y j - d)) (fun j _ _ => sum_nonneg fun _ _ =>
        sub_nonneg.mpr (hy j)))
    refine sum_le_sum fun j hj => ?_
    obtain ⟨i,hi⟩ := ne_empty_iff_nonempty.mp (mem_filter.mp hj).2
    exact single_le_sum (f := fun _ => y j - d) (fun _ _ => sub_nonneg.mpr (hy j)) hi
  simp only [cost, sum_sub_distrib, sum_const, nsmul_eq_mul, ← sum_mul] at h
  simp only [cost,edges,Nat.cast_sum]
  linarith

def rows (E : I → Finset I) := univ.filter fun i => E i ≠ ∅

theorem row_bound (i : I) (E : I → Finset I) :
    (E i).card + (rows E).card ≤ edges E + 1 := by
  have h : (rows E).card ≤ ∑ k, (if k ∈ rows E then 1 else 0 : ℕ) := by
    simp
  have he : (∑ k, (if k = i then (E i).card else 0 : ℕ)) = (E i).card := by simp
  have ho : (∑ k, (if k = i then 1 else 0 : ℕ)) = 1 := by simp
  have hsum : (∑ k, ((if k = i then (E i).card else 0 : ℕ) + (if k ∈ rows E then 1 else 0))) ≤
      (∑ k, ((E k).card + (if k = i then 1 else 0))) := by
    refine sum_le_sum fun k _ => ?_
    by_cases hk : k=i
    · subst k; simp only [ite_true,eq_self]; split_ifs <;> omega
    · simp only [ite_eq_right hk,zero_add,add_zero]
      split
      · rename_i hkr
        exact Nat.one_le_iff_ne_zero.mpr (card_ne_zero.mpr (ne_empty_iff_nonempty.mp (mem_filter.mp hkr).2))
      · exact Nat.zero_le _
  rw [sum_add_distrib, sum_add_distrib, he, ho] at hsum
  exact (Nat.add_le_add_left h _).trans hsum

theorem Eigen.row_card (h : Eigen E z v) (hz : z ≠ 0)
    (hd : (minpoly ℚ z).natDegree = Fintype.card I) :
    Fintype.card I ≤ (rows E).card+1 := by
  have hi : Function.Injective E := by
    intro i j he
    apply (h.li hz hd).injective
    apply mul_left_cancel₀ hz
    rw [h.eq, h.eq, he]
  by_cases hu : ∃ i, E i = ∅
  · obtain ⟨i,he⟩ := hu
    have hle : (univ : Finset I) ⊆ insert i (rows E) := by
      intro j _
      by_cases hj : E j = ∅
      · exact mem_insert.mpr (Or.inl (hi (hj.trans he.symm)))
      · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, hj⟩)
    simpa using (card_le_card hle).trans (card_insert_le _ _)
  · push Not at hu
    have eq : rows E = univ := by ext i; simp [rows,hu]
    simp [eq]

end Graviterra.Spectral
