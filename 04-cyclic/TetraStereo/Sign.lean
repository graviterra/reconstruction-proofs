module
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Tactic.Linarith

@[expose] public section
/-!
# Graviterra · Supporting polynomials from the parity of the gaps
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/
namespace Graviterra.Sign

open Finset Polynomial

private theorem zeros (S : Finset ℕ) (t : ℕ) :
    (∏ n ∈ S, ((t:ℝ) - n)) = 0 ↔ t ∈ S := by
  simp [Finset.prod_eq_zero_iff,sub_eq_zero]

private theorem sign_formula (S : Finset ℕ) (t : ℕ) :
    (∏ n ∈ S, ((t:ℝ) - n)) =
      (-1:ℝ) ^ ((S.filter (t < ·)).card % 2) * |∏ n ∈ S, ((t:ℝ) - n)| := by
  have factor (n : ℕ) :
      ((t:ℝ) - n) = (if t < n then (-1:ℝ) else 1) * |(t:ℝ) - n| := by
    by_cases h : t < n
    · have lt : (t:ℝ) < n := by exact_mod_cast h
      simp [h,abs_of_neg (sub_neg.mpr lt)]
    have le : (n:ℝ) ≤ t := by exact_mod_cast (le_of_not_gt h)
    simp [h,abs_of_nonneg (sub_nonneg.mpr le)]
  conv => lhs; arg 2; ext n; rw [factor n]
  rw [prod_mul_distrib,Finset.prod_ite,Finset.abs_prod,←neg_one_pow_eq_pow_mod_two]
  simp

theorem signs {p : ℕ} {S : Finset ℕ}
    (par : ∀ a ∈ Finset.range p, a ∉ S → ∀ b ∈ Finset.range p, b ∉ S →
      (S.filter (a < ·)).card % 2 = (S.filter (b < ·)).card % 2) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ∀ t ∈ Finset.range p, 0 ≤ s * ∏ n ∈ S, ((t:ℝ) - n) := by
  by_cases live : ∃ a ∈ Finset.range p, a ∉ S
  · obtain ⟨a,ha,na⟩ := live
    let s := (-1:ℝ) ^ ((S.filter (a < ·)).card % 2)
    have h : s = 1 ∨ s = -1 := neg_one_pow_eq_or ℝ _
    refine ⟨s,h,fun t ht => ?_⟩
    by_cases mem : t ∈ S
    · rw [(zeros _ _).mpr mem,mul_zero]
    rw [sign_formula S t,←par a ha na t ht mem]
    change 0 ≤ s * (s * _)
    rcases h with h|h <;> simp [h]
  push Not at live
  refine ⟨1,Or.inl rfl,fun t ht => ?_⟩
  rw [(zeros _ _).mpr (live _ ht),mul_zero]

theorem margin {p : ℕ} {S : Finset ℕ} {s : ℝ} (hs : s = 1 ∨ s = -1)
    (nn : ∀ t ∈ Finset.range p, 0 ≤ s * ∏ n ∈ S, ((t:ℝ) - n))
    (i : ℕ) (hi : i ∈ Finset.range p) (miss : i ∉ S) :
    1 ≤ s * ∏ n ∈ S, ((i:ℝ) - n) := by
  have unit : |s| = 1 := by rcases hs with rfl|rfl <;> simp
  rw [←abs_of_nonneg (nn i hi),abs_mul,unit,one_mul,Finset.abs_prod]
  have bound (j) (hj : j ∈ S) : 1 ≤ |(i:ℝ) - j| := by
    rcases lt_or_gt_of_ne (show i ≠ j from fun h => miss (h.symm ▸ hj)) with l|l
    · have h : (i:ℝ) + 1 ≤ j := by exact_mod_cast (show i + 1 ≤ j from l)
      linarith [neg_le_abs ((i:ℝ) - j)]
    have h : (j:ℝ) + 1 ≤ i := by exact_mod_cast (show j + 1 ≤ i from l)
    linarith [le_abs_self ((i:ℝ) - j)]
  exact Finset.one_le_prod₀ bound

theorem polynomial {p : ℕ} {S : Finset ℕ} {s : ℝ} (hs : s = 1 ∨ s = -1)
    (nn : ∀ t ∈ Finset.range p, 0 ≤ s * ∏ n ∈ S, ((t:ℝ) - n)) :
    ∃ f : Polynomial ℝ, f.natDegree = S.card ∧ f.leadingCoeff = s ∧
      (∀ i : ℕ, f.eval (i:ℝ) = 0 ↔ i ∈ S) ∧
      (∀ i : ℕ, f.eval (i:ℝ) = s * ∏ n ∈ S, ((i:ℝ) - n)) ∧
      (∀ i ∈ Finset.range p, i ∉ S → 1 ≤ f.eval (i:ℝ)) := by
  let g := ∏ n ∈ S, (X - C (n:ℝ))
  have deg : g.natDegree = S.card := by
    unfold g
    rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
    simp only [natDegree_X_sub_C,sum_const,smul_eq_mul,mul_one]
  have lead : g.leadingCoeff = 1 :=
    monic_prod_of_monic _ _ (fun n _ => monic_X_sub_C (n:ℝ))
  have value (i : ℕ) : g.eval (i:ℝ) = ∏ n ∈ S, ((i:ℝ) - n) := by
    simp [g,eval_prod]
  have enough (f : Polynomial ℝ) (hd : f.natDegree = S.card) (hl : f.leadingCoeff = s)
      (eq : ∀ i : ℕ, f.eval (i:ℝ) = s * ∏ n ∈ S, ((i:ℝ) - n)) :
      f.natDegree = S.card ∧ f.leadingCoeff = s ∧
      (∀ i : ℕ, f.eval (i:ℝ) = 0 ↔ i ∈ S) ∧
      (∀ i : ℕ, f.eval (i:ℝ) = s * ∏ n ∈ S, ((i:ℝ) - n)) ∧
      (∀ i ∈ Finset.range p, i ∉ S → 1 ≤ f.eval (i:ℝ)) := by
    have ne : s ≠ 0 := by rcases hs with rfl|rfl <;> simp
    exact ⟨hd,hl,fun i => by rw [eq,mul_eq_zero,or_iff_right ne,zeros],
      eq,fun i hi miss => by rw [eq];exact margin hs nn i hi miss⟩
  rcases hs with rfl|rfl
  · exact ⟨g,enough g deg lead (fun i => by simp [value])⟩
  exact ⟨-g,enough (-g) (by simp [deg]) (by simp [lead]) (fun i => by simp [value])⟩

#print axioms signs
#print axioms margin
#print axioms polynomial
end Graviterra.Sign
