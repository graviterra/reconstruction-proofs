module
public import TetraStereo.Cyclic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section
/-!
# Graviterra · Two triangular systems from signed active rows
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/
noncomputable section
namespace Graviterra.Ties
open Finset Graviterra.Cyclic
open scoped Classical
variable {I K : Type} [Fintype K]

def plus (v : K → ℝ) := univ.filter (fun k => 0 < v k)
def minus (v : K → ℝ) := univ.filter (fun k => v k < 0)

lemma width (v : K → ℝ) : (plus v).card + (minus v).card =
    (univ.filter fun k => v k ≠ 0).card := by
  have d : Disjoint (plus v) (minus v) := by
    apply disjoint_left.mpr
    intro k hp hn
    exact (mem_filter.mp hp).2.not_gt (mem_filter.mp hn).2
  rw [←card_union_of_disjoint d]
  congr 1
  ext k
  simp only [plus,minus,mem_union,mem_filter,mem_univ,true_and]
  exact or_comm.trans ne_iff_lt_or_gt.symm

/-- Tightness of all positive coefficients forces a larger objective.
    Reversing the inequalities gives the extra independent evaluation. -/
theorem triangular (extra : Bool) (A : I → K → ℝ) (b : K → ℝ) (v : I → K → ℝ)
    (q : I → ℝ) (Z z : K → ℝ) (qz : ℝ)
    (below : ∀ i k, A i k ≤ b k) (above : extra = true → ∀ k, b k ≤ Z k)
    (active : ∀ i k, v i k ≠ 0 → A i k = b k)
    (rev : extra = true → ∀ k, z k ≠ 0 → Z k = b k)
    (obj : ∀ i j, q j = ∑ k, v i k * A j k)
    (objz : ∀ i, qz = ∑ k, v i k * Z k) (big : extra = true → ∀ i, q i < qz) :
    (∀ i j, q j < q i → ∃ k ∈ plus (v i), v j k = 0) ∧
    (∀ i j, q i < q j → ∃ k ∈ minus (v i), v j k = 0) ∧
    (extra = true → ∀ i, ∃ k ∈ plus (v i), z k = 0) := by
  have hit (i k) : v i k * A i k = v i k * b k := by
    by_cases h : v i k = 0
    · simp [h]
    rw [active i k h]
  refine ⟨?_,?_,?_⟩
  · intro i j lt
    by_contra! h
    apply lt.not_ge
    rw [obj i i,obj i j]
    apply sum_le_sum
    intro k _
    rw [hit]
    rcases le_or_gt (v i k) 0 with le|gt
    · exact mul_le_mul_of_nonpos_left (below j k) le
    rw [active j k (h k (mem_filter.mpr ⟨mem_univ _,gt⟩))]
  · intro i j lt
    by_contra! h
    apply lt.not_ge
    rw [obj i i,obj i j]
    apply sum_le_sum
    intro k _
    rw [hit]
    rcases le_or_gt 0 (v i k) with le|gt
    · exact mul_le_mul_of_nonneg_left (below j k) le
    rw [active j k (h k (mem_filter.mpr ⟨mem_univ _,gt⟩))]
  intro he i
  by_contra! h
  apply (big he i).not_ge
  rw [obj i i,objz i]
  apply sum_le_sum
  intro k _
  rw [hit]
  rcases le_or_gt (v i k) 0 with le|gt
  · exact mul_le_mul_of_nonpos_left (above he k) le
  rw [rev he k (h k (mem_filter.mpr ⟨mem_univ _,gt⟩))]

theorem binomial_split (d p : ℕ) (hd : 2 ≤ d) (hp : d ≤ p) :
    (p-d+d/2).choose (d/2) + (p-d+(d-d/2-1)).choose (d-d/2-1) = F d p := by
  unfold F
  dsimp
  split
  · rw [show p-d+d/2 = p-d/2 by omega,show d-d/2-1 = d/2-1 by omega,
      show p-d+(d/2-1) = p-d/2-1 by omega]
  rw [show p-d+d/2 = p-d/2-1 by omega,show d-d/2-1 = d/2 by omega,
      show p-d+d/2 = p-d/2-1 by omega,two_mul]

end Graviterra.Ties
end

