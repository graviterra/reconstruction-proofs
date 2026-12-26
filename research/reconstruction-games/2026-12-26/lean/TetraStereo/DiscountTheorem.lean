module
public import TetraStereo.DiscountBound
public import Mathlib.Order.Filter.FilterProduct
@[expose] public noncomputable section
open Module Matrix Finset Filter Topology Polynomial
open scoped Classical IntermediateField
/-! Graviterra · Rational absorbing games with arbitrary stage rewards. -/
namespace Graviterra.Discount
open Graviterra.Absorption
variable {I J : Type} [Fintype I] [Fintype J]


/-- SMALL, equation (13). A single sequence of discounted matrix saddles suffices.
The stage payoff and the subsequent absorbing reward may be unrelated. -/
theorem stochastic_degree (g : I → J → ℚ) (q : Matrix I J ℚ) (w : I → J → ℚ)
    (hq : ∀ i j, 0 ≤ q i j) (d v : ℕ → ℝ) (x : ℕ → Mix I) (y : ℕ → Mix J)
    (hd : ∀ n, 0 < d n ∧ d n ≤ 1) (hd0 : Tendsto d atTop (𝓝 0))
    (α : ℝ) (hv : Tendsto v atTop (𝓝 α))
    (hc : ∀ n j, 0 ≤ ∑ i, valueMatrix g q w (d n) (v n) i j * (x n).p i)
    (hr : ∀ n i, (∑ j, valueMatrix g q w (d n) (v n) i j * (y n).p j) ≤ 0) :
    IsAlgebraic ℚ α ∧ (minpoly ℚ α).natDegree ≤ Fintype.card I ∧
      (minpoly ℚ α).natDegree ≤ Fintype.card J ∧
      (minpoly ℚ α).natDegree ≤ 1 + q.rank ∧
      (minpoly ℚ α).natDegree ≤ 1 + (Matrix.of fun i j => 1 - q i j).rank := by
  let F := ℚ⟮emb d⟯
  let t : F := ⟨emb d,IntermediateField.mem_adjoin_simple_self _ _⟩
  let M (n) := valueMatrix g q w (d n) (v n)
  have s n := slack (M n) (x n) (y n) (hc n) (hr n)
  have ea (i j) : algebraMap F H (num g q w t i j) = num g q w (emb d) i j := by
    unfold num
    simp only [map_add,map_sub,map_mul,map_one,map_ratCast]
    rfl
  have ed (i j) : algebraMap F H (den q t i j) = den q (emb d) i j := by
    unfold den
    simp only [map_add,map_sub,map_mul,map_one,map_ratCast]
    rfl
  have u i (hi : liftSeq x i ≠ 0) := lift_slack M x y (fun n => (s n).1) i hi
  have z j (hj : liftSeq y j ≠ 0) :=
    lift_slack (fun n j i => M n i j) y x (fun n => (s n).2) j hj
  have em (i : I) (j : J) : emb (fun n => M n i j) =
      num g q w (emb d) i j - emb v * den q (emb d) i j := emb_value g q w d v i j
  obtain ⟨ha,hi,hj,hu,hz⟩ := bound (emb v) (num g q w t) q t (liftSeq x) (liftSeq y)
    (by simp only [ea,ed,← em];exact u) (by simp only [ea,ed,← em];exact z)
    (by simp only [linF,ed];exact den_pos q d x y hq hd)
  have hd' : Near (emb d) 0 := Germ.coe_tendsto.mpr (hd0.mono_left Nat.hyperfilter_le_atTop)
  have hv' : Near (emb v) α := Germ.coe_tendsto.mpr (hv.mono_left Nat.hyperfilter_le_atTop)
  have hne : emb d ≠ 0 := ne_of_gt (Germ.coe_pos.mpr (Eventually.of_forall fun n => (hd n).1))
  obtain ⟨halg,hdeg⟩ := specialize hd' hne hv' ha
  exact ⟨halg,hdeg.trans hi,hdeg.trans hj,hdeg.trans hu,hdeg.trans hz⟩

end Graviterra.Discount

