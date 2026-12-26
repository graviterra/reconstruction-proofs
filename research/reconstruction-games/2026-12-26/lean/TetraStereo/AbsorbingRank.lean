module
public import TetraStereo.GameExtract
public import Mathlib.LinearAlgebra.Matrix.Rank

/-! Graviterra • absorption-rank and both-sign support obstructions in recursive games. -/
@[expose] public noncomputable section
open Module Matrix Finset
open scoped Classical
namespace Graviterra.Absorption.Game
variable {I J : Type} [Fintype I] [Fintype J] {G : Game I J} {α : ℝ}

def incidence (G : Game I J) : Matrix I J ℚ := Matrix.of G.Q

/-- The row data are images of the rational rows under a single linear map. -/
theorem linQ_rank (B : Matrix I J ℚ) (y : J → ℝ) :
    finrank ℚ (Submodule.span ℚ (Set.range (linQ B y))) ≤ B.rank := by
  let L : (J → ℚ) →ₗ[ℚ] ℝ := {
    toFun := fun x => ∑ j, (x j:ℝ) * y j
    map_add' := by intros; simp [add_mul,sum_add_distrib]
    map_smul' := by intros; simp [Algebra.smul_def,mul_sum,mul_assoc] }
  rw [← Matrix.finrank_span_range_row]
  apply le_trans _ (Submodule.finrank_map_le L _)
  refine Submodule.finrank_mono (Submodule.span_le.mpr ?_)
  rintro _ ⟨i,rfl⟩
  exact ⟨B.row i,Submodule.subset_span (Set.mem_range_self i),rfl⟩

theorem degree_le_rank [Nonempty I] (H : G.Equalizers α) :
    (minpoly ℚ α).natDegree ≤ G.incidence.rank := by
  obtain ⟨x,y,hx,hy⟩ := H
  have hr (i : I) : linQ G.A y i = α * linQ G.Q y i := by
    apply sub_eq_zero.mp
    unfold linQ
    rw [mul_sum,← sum_sub_distrib,← hy.2.2 i]
    exact sum_congr rfl fun j _ => by rw [gap_lin]; ring
  have hl (j : J) : linQ (fun j i => G.A i j) x j = α * linQ (fun j i => G.Q i j) x j := by
    apply sub_eq_zero.mp
    unfold linQ
    rw [mul_sum,← sum_sub_distrib,← hx.2.2 j]
    exact sum_congr rfl fun i _ => by rw [gap_lin]; ring
  have he : 0 < ∑ i, x i * linQ G.Q y i := by
    refine sum_pos (fun i _ => mul_pos (hx.1 i) ?_) univ_nonempty
    obtain ⟨j,hj⟩ := hy.2.1 i
    refine sum_pos' (fun j _ => ?_) ⟨j,mem_univ _,?_⟩
    · simp only [Q]; split <;> simp [(hy.1 _).le]
    · simp [Q,hj,hy.1]
  let := Module.Finite.span_of_finite ℚ (Set.finite_range (linQ G.Q y))
  have h := pencil_degree α G.A G.Q x y hr hl he.ne'
    (Submodule.span ℚ (Set.range (linQ G.Q y))) (fun i => Submodule.subset_span (Set.mem_range_self i))
  exact h.2.trans (linQ_rank G.incidence y)

theorem limit_rank (ha : α ≠ 0) (H : G.Limit α) :
    (minpoly ℚ α).natDegree ≤ G.incidence.rank := by
  obtain ⟨p,q,_,_,he⟩ := extract ha H
  exact (degree_le_rank he).trans (Matrix.rank_submatrix_le G.incidence
    (Subtype.val (p:=p)) (Subtype.val (p:=q)))

theorem row_signs (ha : Irrational α) (H : G.Equalizers α) (i : I) :
    (∃ j, 0 < G.gap α i j) ∧ (∃ j, G.gap α i j < 0) := by
  obtain ⟨_,y,_,hy⟩ := H
  obtain ⟨j,hj⟩ := hy.2.1 i
  have h : y j * G.gap α i j ≠ 0 := by
    refine mul_ne_zero (hy.1 _).ne' ?_
    rw [gap,ite_eq_right hj]
    exact sub_ne_zero.mpr fun e => ha ⟨G.reward i j,e⟩
  constructor
  · by_contra! ht
    exact h ((sum_eq_zero_iff_of_nonpos (fun k _ => mul_nonpos_of_nonneg_of_nonpos
      (hy.1 k).le (ht k))).mp (hy.2.2 i) j (mem_univ _))
  · by_contra! ht
    exact h ((sum_eq_zero_iff_of_nonneg (fun k _ => mul_nonneg
      (hy.1 k).le (ht k))).mp (hy.2.2 i) j (mem_univ _))

theorem sign_core (ha : Irrational α) (H : G.Limit α) :
    ∃ (p : I → Prop) (q : J → Prop),
      (minpoly ℚ α).natDegree ≤ Fintype.card (Subtype p) ∧
      (minpoly ℚ α).natDegree ≤ Fintype.card (Subtype q) ∧
      (∀ i : Subtype p, (∃ j : Subtype q, 0 < G.gap α i j) ∧
        (∃ j : Subtype q, G.gap α i j < 0)) ∧
      (∀ j : Subtype q, (∃ i : Subtype p, 0 < G.gap α i j) ∧
        (∃ i : Subtype p, G.gap α i j < 0)) := by
  obtain ⟨p,q,_,_,he⟩ := extract ha.ne_zero H
  obtain ⟨_,hi,hj⟩ := equalizers_degree _ he
  exact ⟨p,q,hi,hj,row_signs ha he,row_signs ha (swap he)⟩

end Graviterra.Absorption.Game

