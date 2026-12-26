module
public import TetraStereo.ConstructionFinal
public import Mathlib.FieldTheory.Minpoly.Field

/-! Graviterra • uniform degree wrapper, with an arbitrary rational extra root for quadratics. -/
open Matrix Polynomial
namespace Graviterra.Construction
@[expose] public noncomputable section

theorem padded_minpoly (α a : ℝ) (q : ℚ) (hq : (q : ℝ) = a) (ha : Irrational α)
    (halg : IsAlgebraic ℚ α) :
    ∃ p : ℚ[X], p.Monic ∧ p.natDegree = max 3 (minpoly ℚ α).natDegree ∧
      p.Separable ∧ Polynomial.aeval α p = 0 ∧
      ((minpoly ℚ α).natDegree = 2 → Polynomial.aeval a p = 0) := by
  have hi := halg.isIntegral
  have hm := minpoly.monic hi
  have hir := minpoly.irreducible hi
  have hn := (minpoly.two_le_natDegree_iff hi).mpr ha
  by_cases hd : (minpoly ℚ α).natDegree = 2
  · have hcop : IsCoprime (minpoly ℚ α) (X - C q) := by
      rcases hir.isCoprime_or_dvd (X - C q) with hc | hdv
      · exact hc
      · have := Polynomial.natDegree_le_of_dvd hdv (X_sub_C_ne_zero q)
        simp [hd] at this
    refine ⟨minpoly ℚ α * (X - C q),hm.mul (monic_X_sub_C _),?_,
      hir.separable.mul separable_X_sub_C hcop,?_,?_⟩
    · rw [natDegree_mul hm.ne_zero (X_sub_C_ne_zero _),hd,natDegree_X_sub_C]
      rfl
    · simp
    · simp [hq]
  · exact ⟨minpoly ℚ α,hm,by omega,hir.separable,minpoly.aeval ℚ α,fun h => (hd h).elim⟩

theorem exists_degree_masked (α η : ℝ) (hη : 0 < η) (ha : Irrational α)
    (halg : IsAlgebraic ℚ α) {n : ℕ} (hd : max 3 (minpoly ℚ α).natDegree = n+1) :
    ∃ (B : Mat n ℚ) (x y : Vec n ℝ),
      (∀ i j, mask n ℝ i j = 0 → B i j = 0) ∧ Eligible x η ∧ Eligible y η ∧
      cast B *ᵥ y = α • (mask n ℝ *ᵥ y) ∧
      x ᵥ* cast B = α • (x ᵥ* mask n ℝ) := by
  obtain ⟨p,hp,hdeg,hs,hr,_⟩ := padded_minpoly α 0 0 (by simp) ha halg
  exact exists_masked α η (by omega) hη ha p hp (hdeg.trans hd) hs hr

