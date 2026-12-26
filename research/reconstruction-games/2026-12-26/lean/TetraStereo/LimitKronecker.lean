module
public import TetraStereo.LimitLattice
public import Mathlib.Algebra.Order.Round
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
/-! Graviterra · A finite-dimensional transference bound by projection. -/
@[expose] public noncomputable section
open Finset Module
open scoped RealInnerProductSpace
namespace Graviterra.Transfer
variable {I J : Type} [Fintype I] [Fintype J]

open scoped Classical
variable {ε X : ℝ} (Q : I → J → ℝ) (b : I → ℝ)

theorem kronecker (he : 0 < ε) (hx : 0 < X) (hc : compatible Q ε X b) :
    ∃ (z : J → ℤ) (n : I → ℤ), (∀ j, |(z j:ℝ)| ≤ X) ∧
      (∀ i, |b i - (n i + ∑ j, Q i j * z j)| ≤ ε) := by
  obtain ⟨w,hw,h⟩ := box_certificate Q he hx b hc
  have hz (j : J) : ∃ z : ℤ, X * w (.inr j) = (z:ℝ) := by
    obtain ⟨z,hz⟩ := h 0 (fun k => if k=j then 1 else 0)
    rw [product_box] at hz
    simp [discrepancy,apply_ite Int.cast,ite_mul,mul_ite] at hz
    exact ⟨z,hz⟩
  choose z hz using hz
  have hn (i : I) : ∃ n : ℤ, b i - ε * w (.inl i) - ∑ j, Q i j * z j = n := by
    obtain ⟨n,hn⟩ := h (fun k => if k=i then 1 else 0) 0
    rw [product_box] at hn
    simp [discrepancy,apply_ite Int.cast,ite_mul,mul_ite] at hn
    refine ⟨n,?_⟩
    rw [← hn,← sub_add_eq_sub_sub]
    congr 2
    exact sum_congr rfl fun j _ => by rw [← hz];ring
  choose n hn using hn
  have hnorm (a : ℝ) (ha : 0 < a) (i : I ⊕ J) : |a*w i| ≤ a := by
    rw [abs_mul,abs_of_pos ha]
    exact mul_le_of_le_one_right ha.le ((coord w i).trans hw)
  refine ⟨z,n,fun j => by rw [← hz];exact hnorm _ hx _,fun i => ?_⟩
  rw [← hn,show b i - ((b i-ε * w (.inl i) - ∑ j, Q i j * (z j:ℝ)) +
    ∑ j, Q i j * (z j:ℝ)) = ε * w (.inl i) by ring]
  exact hnorm _ he _

def resonance (Q : I → J → ℝ) (b : I → ℝ) :=
  ∀ (u : I → ℤ) (v : J → ℤ), (∀ j, discrepancy Q u v j = 0) →
    ∃ n : ℤ, (∑ i, u i * b i) = n

/-- The norm separation estimate needed from arithmetic, in dimensionless form. -/
def lower (Q : I → J → ℝ) (d : ℕ) (c : ℝ) :=
  ∀ (t : ℝ), 1 ≤ t → ∀ u : I → ℤ, (∀ i, |(u i:ℝ)| ≤ t) →
    ∀ (v : J → ℤ) (j : J), discrepancy Q u v j ≠ 0 →
    c ≤ t^(d-1) * |discrepancy Q u v j|

theorem quantitative {d : ℕ} {c : ℝ} (hc : 0 < c) (hl : lower Q d c) :
    ∃ C : ℝ, 0 < C ∧ ∀ b, resonance Q b → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    ∃ (z : J → ℤ) (n : I → ℤ), (∀ j, |(z j:ℝ)| * ε^(d-1) ≤ C) ∧
      (∀ i, |b i - (n i + ∑ j, Q i j * z j)| ≤ ε) := by
  let R := radius I J
  have hp : 0 < R := radius_pos
  have hR : 1 ≤ R := one_le_pow₀ (by norm_num)
  let C := (R/c) * R^(d-1)
  refine ⟨C,by unfold C;positivity,fun b hb ε he he' => ?_⟩
  let X := (R/c) * (R/ε)^(d-1)
  have hx : 0 < X := by unfold X;positivity
  have h : compatible Q ε X b := by
    intro u v hu hv
    apply hb u v
    intro j
    by_contra hn
    have hu' (i) : |(u i:ℝ)| ≤ R/ε := by
      rw [le_div_iff₀ he,mul_comm]
      simpa [abs_mul,abs_of_pos he] using (hu i).le
    have h1 := hl (R/ε) ((one_le_div he).mpr (he'.trans hR)) u hu' v j hn
    have h2 := mul_le_mul_of_nonneg_left h1 (div_pos hp hc).le
    rw [div_mul_cancel₀ _ hc.ne', ← mul_assoc] at h2
    have h3 := hv j
    rw [abs_mul,abs_of_pos hx] at h3
    exact h3.not_ge h2
  obtain ⟨z,n,hz,hn⟩ := kronecker Q b he hx h
  refine ⟨z,n,fun j => (mul_le_mul_of_nonneg_right (hz j) (pow_nonneg he.le _)).trans ?_,hn⟩
  unfold X C
  rw [div_pow,mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ he.ne')]
end Graviterra.Transfer

