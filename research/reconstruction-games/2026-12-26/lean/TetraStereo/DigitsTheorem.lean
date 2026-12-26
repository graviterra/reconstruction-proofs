module
public import TetraStereo.DigitsLimit
/-! Graviterra · Integer costs along a ray of score caps. -/
@[expose] public noncomputable section
open Filter Finset Polynomial Topology
open scoped Classical Pointwise
namespace Graviterra.Capped.Digits
open Depth
variable {I J : Type} [Fintype I] [Fintype J] {P N : J → Set I} {p : List ℕ}
variable {b r : ℕ} {f : ℕ → Polynomial ℚ}


theorem shifted {d : ℕ} {c : ℝ} {W : ℝ → ℕ}
    (h : Tendsto (fun n : ℕ => (W n:ℝ)/(n:ℝ)^d) atTop (𝓝 c))
    {q : ℝ → ℕ} (g : Tendsto q atTop atTop)
    (l : Tendsto (fun r => (q r:ℝ)/r) atTop (𝓝 1)) :
    Tendsto (fun r => (W (q r):ℝ)/r^d) atTop (𝓝 c) := by
  have v := (h.comp g).mul (l.pow d)
  rw [one_pow,mul_one] at v
  refine v.congr' ?_
  filter_upwards [g.eventually (eventually_gt_atTop 0)] with r hr
  rw [Function.comp_apply,div_pow,div_mul_div_cancel₀ (by positivity)]

omit [Fintype I] in
theorem interpolate {d : ℕ} {c : ℝ} {W : ℝ → ℕ} (hw : RealPrice P N W)
    (h : Tendsto (fun n : ℕ => (W n:ℝ)/(n:ℝ)^d) atTop (𝓝 c)) :
    Tendsto (fun r : ℝ => (W r:ℝ)/r^d) atTop (𝓝 c) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (shifted h tendsto_nat_floor_atTop tendsto_nat_floor_div_atTop)
    (shifted h tendsto_nat_ceil_atTop tendsto_nat_ceil_div_atTop) ?_ ?_
  · filter_upwards [eventually_ge_atTop 0] with r hr
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
      (hw.mono (Nat.cast_nonneg _) (Nat.floor_le hr))) (pow_nonneg hr _)
  filter_upwards [eventually_ge_atTop 0] with r hr
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
    (hw.mono hr (Nat.le_ceil r))) (pow_nonneg hr _)

/-- ONE §3. Common rational leading term, exact degree of every residue class
and a full real-parameter limit. No external eventual-polynomiality hypothesis. -/
theorem horizon [Nonempty I] (h : Profile P N univ p) (dis : ∀ j, Disjoint (P j) (N j)) :
    ∃ (b : ℕ) (f : ℕ → Polynomial ℚ) (c : ℚ), Quasi P N b f ∧ 0 < c ∧
      (∀ i, i < b → (f i).degree = ↑(p.length-1) ∧ (f i).leadingCoeff = c) ∧
      (∃ W, RealPrice P N W) ∧
      ∀ W, RealPrice P N W →
        Tendsto (fun r : ℝ => (W r:ℝ)/r^(p.length-1)) atTop (𝓝 (c:ℝ)) := by
  obtain ⟨b,f,q⟩ := quasipolynomial h dis
  obtain ⟨W,w⟩ := price_exists h dis
  refine ⟨b,f,(f 0).leadingCoeff,q,?_,fun i hi => ⟨order h dis q hi,le_antisymm (common h dis q hi q.1)
    (common h dis q q.1 hi)⟩,⟨W,w⟩,fun V v => interpolate v (progression h dis q v)⟩
  have nonneg : (0:ℝ) ≤ (f 0).leadingCoeff :=
    ge_of_tendsto (progression h dis q w) (Eventually.of_forall fun _ => by positivity)
  have ne : (f 0).leadingCoeff ≠ 0 := by
    intro eq
    have g := order h dis q q.1
    rw [leadingCoeff_eq_zero.mp eq] at g
    simp at g
  exact lt_of_le_of_ne (by exact_mod_cast nonneg) ne.symm

end Graviterra.Capped.Digits
