module
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.IntermediateField.Algebraic

/-! Graviterra · A minimum relative degree proves eventual cyclotomic irreducibility. -/
@[expose] public noncomputable section
open IntermediateField Module Polynomial
open scoped IntermediateField
namespace Graviterra.Cyclotomic
variable (K : IntermediateField ℚ ℝ) [FiniteDimensional ℚ K]

private theorem relative {n : ℕ} {z : ℂ} (hn : 0 < n) (hz : IsPrimitiveRoot z n) :
    ∃ m : ℕ, finrank ℚ K * finrank K K⟮z⟯ = n.totient * m := by
  have h : ℚ⟮z⟯ ≤ K⟮z⟯.restrictScalars ℚ :=
    adjoin_simple_le_iff.mpr (mem_adjoin_simple_self K z)
  have a := finrank_dvd_of_le_right h
  rw [adjoin.finrank ((hz.isIntegral hn).tower_top : IsIntegral ℚ z),
    ← cyclotomic_eq_minpoly_rat hz hn,natDegree_cyclotomic] at a
  rw [finrank_mul_finrank]
  exact a

/-- Minimize relative degree over all primitive roots.
A coprime root must then give the full additional degree. -/
theorem large : ∃ B : ℕ, ∀ p : ℕ, p.Prime → B < p → Irreducible (cyclotomic p K) := by
  classical
  let P := fun m : ℕ => ∃ (n : ℕ) (z : ℂ), 0 < n ∧ IsPrimitiveRoot z n ∧
    finrank ℚ K * finrank K K⟮z⟯ = n.totient * m
  have ex : ∃ m, P m := by
    have h := Complex.isPrimitiveRoot_exp 1 one_ne_zero
    obtain ⟨m,hm⟩ := relative K zero_lt_one h
    exact ⟨m,1,_,zero_lt_one,h,hm⟩
  obtain ⟨n,z,hn,hz,e⟩ := Nat.find_spec ex
  refine ⟨n,fun p hp hnp => ?_⟩
  have hc : n.Coprime p := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hn hnp)).symm
  let w := Complex.exp (2 * (Real.pi:ℂ) * Complex.I / p)
  have hw : IsPrimitiveRoot w p := Complex.isPrimitiveRoot_exp p hp.ne_zero
  have hi : IsIntegral K w := (hw.isIntegral hp.pos).tower_top
  have iz : IsIntegral K z := (hz.isIntegral hn).tower_top
  let := adjoin.finiteDimensional hi
  let := adjoin.finiteDimensional iz
  have hz' := hz.pow_mul_pow_lcm hw hn.ne' hp.ne_zero
  rw [hc.lcm_eq_mul] at hz'
  obtain ⟨r,hr⟩ := relative K (Nat.mul_pos hn hp.pos) hz'
  have lb := Nat.find_min' ex (m := r) ⟨n*p,_,Nat.mul_pos hn hp.pos,hz',hr⟩
  have hzmem : z ∈ K⟮z⟯ ⊔ K⟮w⟯ := (le_sup_left : K⟮z⟯ ≤ K⟮z⟯ ⊔ K⟮w⟯) (mem_adjoin_simple_self K z)
  have hwmem : w ∈ K⟮z⟯ ⊔ K⟮w⟯ := (le_sup_right : K⟮w⟯ ≤ K⟮z⟯ ⊔ K⟮w⟯) (mem_adjoin_simple_self K w)
  have ub := finrank_le_of_le_right (K:=K) (E:= K⟮z⟯ ⊔ K⟮w⟯)
    (adjoin_simple_le_iff.mpr (mul_mem
      (pow_mem hzmem (n / Nat.factorizationLCMLeft n p))
      (pow_mem hwmem (p / Nat.factorizationLCMRight n p))))
  have t : p.totient ≤ finrank K K⟮w⟯ := by
    apply le_of_mul_le_mul_left _ (show 0 < finrank ℚ K * finrank K K⟮z⟯ from
      Nat.mul_pos finrank_pos finrank_pos)
    calc
      _ = (n*p).totient * Nat.find ex := by rw [e,Nat.totient_mul hc,Nat.mul_right_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ lb
      _ = _ := hr.symm
      _ ≤ _ := Nat.mul_le_mul_left _ (ub.trans (finrank_sup_le _ _))
      _ = _ := (Nat.mul_assoc ..).symm
  have : NeZero p := ⟨hp.ne_zero⟩
  have hdiv : minpoly K w ∣ cyclotomic p K := by
    apply minpoly.dvd K w
    rwa [aeval_def,eval₂_eq_eval_map,map_cyclotomic,← IsRoot.def,isRoot_cyclotomic_iff]
  rw [adjoin.finrank hi] at t
  rw [eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hi) (cyclotomic.monic p K)
    hdiv (by rwa [natDegree_cyclotomic])]
  exact minpoly.irreducible hi
end Graviterra.Cyclotomic
