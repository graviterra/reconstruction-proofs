module
public import TetraStereo.SweepRows

/-!
# Graviterra · Integral matrices for the moving polynomial test
Michael J Reale, Ph.D. and ChatGPT Astra (AI)
-/
@[expose] public section
noncomputable section
namespace Graviterra.Sweep
open Finset
open scoped Polynomial
open Polynomial (C X)
variable {d n : ℕ}

private def series (x : Fin (d+1) → ℝ) : ℝ[X] :=
  ∑ j, C (x j) * X ^ j.val

private lemma coefficient (x : Fin (d+1) → ℝ) (j : Fin (d+1)) :
    (series x).coeff j.val = x j := by
  simp only [series, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Fin.val_inj]
  simp

private lemma degree (x : Fin (d+1) → ℝ) : (series x).natDegree ≤ d := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [series, Polynomial.finsetSum_coeff]
  apply sum_eq_zero
  intro i _
  rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right ((i.isLt.trans_le hk).ne')]

private lemma represent (f : ℝ[X]) (hf : f.natDegree ≤ d) :
    ∃ x : Fin (d+1) → ℝ, series x = f := by
  let x : Fin (d+1) → ℝ := fun j => f.coeff j.val
  refine ⟨x, ?_⟩
  ext k
  by_cases h : k < d+1
  · exact coefficient x ⟨k,h⟩
  have lt : d < k := by omega
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((degree x).trans_lt lt),
    Polynomial.coeff_eq_zero_of_natDegree_lt (hf.trans_lt lt)]

private lemma at_node (x : Fin (d+1) → ℝ) (i : ℕ) :
    node i (series x) = ∑ j, (i:ℝ) ^ j.val * x j := by
  change (series x).eval (i:ℝ) = _
  simp only [series, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  exact sum_congr rfl fun j _ => mul_comm _ _

/-- An integral linear combination of node evaluations gives an integer last row.
The monomial coefficient vector identifies the feasible patterns in both models. -/
theorem pack (v : ℕ → ℤ) (L : Test)
    (eq : ∀ f : ℝ[X], L f = ∑ i ∈ range (n+1), (v i : ℝ) * node i f)
    (gen : generic d n L) :
    ∃ a : ℕ → Fin (d+1) → ℤ,
      (∀ T ⊆ Finset.range (n+1), T.card = d+1 → ∀ x, (∀ i ∈ T, value a x i = 0) → x = 0) ∧
      ∀ S, S ∈ pool d n L ↔ S ⊆ Finset.range (n+1) ∧ S.card = d ∧ valid a (n+1) S := by
  let a : ℕ → Fin (d+1) → ℤ := fun i j =>
    if i = n then ∑ t ∈ range (n+1), v t * (t:ℤ) ^ j.val else (i:ℤ) ^ j.val
  have eval (x : Fin (d+1) → ℝ) (i : ℕ) : value a x i = row n L i (series x) := by
    by_cases h : i = n
    · rw [row, ite_eq_left h, eq]
      simp only [value, a, ite_eq_left h, at_node, Int.cast_sum, Int.cast_mul, Int.cast_pow,
        Int.cast_natCast, sum_mul, mul_sum, mul_assoc]
      rw [sum_comm]
    rw [row, ite_eq_right h, at_node]
    simp only [value, a, ite_eq_right h, Int.cast_pow, Int.cast_natCast]
  refine ⟨a, ?_, ?_⟩
  · intro T sub card x van
    have z := independent gen sub card (degree x) fun i hi => (eval x i).symm.trans (van i hi)
    funext i
    rw [← coefficient x i, z, Polynomial.coeff_zero]
    rfl
  · intro S
    rw [mem_pool, and_congr_right_iff]
    intro _
    rw [and_congr_right_iff]
    intro _
    constructor
    · rintro ⟨f, hf, zero, pos⟩
      obtain ⟨x, rfl⟩ := represent f hf
      exact ⟨x, fun i hi => (eval x i).trans (zero i hi),
        fun i hi out => (eval x i).symm ▸ pos i hi out⟩
    · rintro ⟨x, zero, pos⟩
      exact ⟨series x, degree x, fun i hi => (eval x i).symm.trans (zero i hi),
        fun i hi out => (eval x i) ▸ pos i hi out⟩

#print axioms pack
end Graviterra.Sweep
end
