module
public import TetraStereo.LimitArithmetic
public import TetraStereo.GameField
public import Mathlib.Algebra.Order.Round
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
/-! Graviterra · A finite-dimensional transference bound by projection. -/
@[expose] public noncomputable section
open Finset Module
open scoped RealInnerProductSpace
namespace Graviterra.Transfer
open Matrix
open Graviterra.Absorption
open scoped Classical IntermediateField
variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]

theorem lower_field [Nonempty L] {K : IntermediateField ℚ ℝ} (B : Basis L ℚ K)
    (Q : I → J → K) :
    ∃ c : ℝ, 0 < c ∧ lower (fun i j => (Q i j:ℝ)) (Fintype.card L) c := by
  cases isEmpty_or_nonempty J with
  | inl h => exact ⟨1,one_pos,fun _ _ _ _ _ j => isEmptyElim j⟩
  | inr h =>
    let R (i) (j) := (Q i j:ℝ)
    obtain ⟨A,ha,hA⟩ := uniform_bound R
    let a (j : J) (i : Option I) := i.elim (1:K) (fun k => Q k j)
    choose c hc he using fun j => arithmetic B (a j)
    obtain ⟨k,_,hk⟩ := exists_min_image univ c univ_nonempty
    let d := Fintype.card L - 1
    refine ⟨min 1 (c k / (A+1)^d),lt_min one_pos (div_pos (hc k) (by positivity)),
      fun t ht u hu v j hn => ?_⟩
    let z := discrepancy R u v j
    have hp := zero_lt_one.trans_le ht
    by_cases hz : 1 ≤ |z|
    · exact (min_le_left _ _).trans (one_le_mul_of_one_le_of_one_le (one_le_pow₀ ht) hz)
    have hv : |(v j:ℝ)| ≤ (A+1)*t := by
      have h₁ := hA t hp u hu j
      have eq : (v j:ℝ) = (∑ i, (u i:ℝ)*R i j) - z := by simp [z,discrepancy]
      rw [eq]
      exact (abs_sub _ _).trans (by linarith)
    let n (i : Option I) := i.elim (-v j) u
    have h2 (i) : |(n i:ℝ)| ≤ (A+1)*t := by
      cases i with
      | none => simpa [n] using hv
      | some i => exact (hu i).trans (by nlinarith)
    have h3 : (∑ l, (n l:ℝ) * (a j l:ℝ)) = z := by
      simp [Fintype.sum_option,n,a,z,discrepancy,R,sub_eq_neg_add]
    have h4 := he j ((A+1)*t) (by positivity) n h2
    dsimp only at h4
    rw [h3,mul_pow] at h4
    apply (min_le_right _ _).trans
    rw [div_le_iff₀ (by positivity)]
    exact ((hk j (mem_univ _)).trans (h4 hn)).trans (le_of_eq (by dsimp [d,z];ring))

/-- In [1 Q] coordinates, exact compatibility suffices for a bounded
coefficient approximation with dimension determined by the field. -/
theorem integer_images (r : ℝ) (h : IsAlgebraic ℚ r) (Q : I → J → ℚ⟮r⟯) :
    ∃ C : ℝ, 0 < C ∧ ∀ b, resonance (fun i j => (Q i j:ℝ)) b →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ (z : J → ℤ) (n : I → ℤ),
        (∀ j, |(z j:ℝ)| * ε^((minpoly ℚ r).natDegree-1) ≤ C) ∧
        (∀ i, |b i - (n i + ∑ j, (Q i j:ℝ) * z j)| ≤ ε) := by
  let B := IntermediateField.adjoin.powerBasis h.isIntegral
  let : Nonempty (Fin B.dim) := ⟨⟨0,B.dim_pos⟩⟩
  obtain ⟨c,hc,hl⟩ := lower_field B.basis Q
  have he : Fintype.card (Fin B.dim) = (minpoly ℚ r).natDegree :=
    (Fintype.card_fin _).trans (IntermediateField.adjoin.powerBasis_dim h.isIntegral)
  rw [he] at hl
  exact quantitative _ hc hl

end Graviterra.Transfer

