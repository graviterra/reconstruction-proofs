module
public import TetraStereo.DigitsDegree
public import Mathlib.Analysis.SpecificLimits.Normed
/-! Graviterra · Integer costs along a ray of score caps. -/
@[expose] public noncomputable section
open Filter Finset Polynomial Topology
open scoped Classical Pointwise
namespace Graviterra.Capped.Digits
open Depth
variable {I J : Type} [Fintype I] [Fintype J] {P N : J → Set I} {p : List ℕ}
variable {b r : ℕ} {f : ℕ → Polynomial ℚ}


omit [Fintype I] in
theorem Exact.le {n m y z : ℕ} (h : Exact P N n y) (g : Exact P N m z)
    (e : n ≤ m) : y ≤ z := by
  obtain ⟨x,hx,w⟩ := (g _).mpr le_rfl
  apply (h _).mp
  refine ⟨x,hx,fun i hi => (w i hi).trans (sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))⟩
  simp only [rowGap]
  split_ifs <;> simp [e]

theorem norm_limit {Q : Polynomial ℚ} {d : ℕ} (h : Q.degree = ↑d) :
    Tendsto (fun x : ℚ => Q.eval x / x^d) atTop (𝓝 Q.leadingCoeff) := by
  have e : Q.degree = (X^d : Polynomial ℚ).degree := by simpa using h
  simpa using div_tendsto_atTop_leadingCoeff_div_of_degree_eq e

theorem scaled_limit {Q : Polynomial ℚ} {d : ℕ} (h : Q.degree = ↑d)
    (hb : 0 < b) (r : ℕ) :
    Tendsto (fun n : ℕ => Q.eval ((n*b+r:ℕ):ℚ) / ((n*b:ℕ):ℚ)^d) atTop
      (𝓝 Q.leadingCoeff) := by
  have hv : Tendsto (fun n : ℕ => ((n*b+r:ℕ):ℚ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (step_inf hb r)
  have hu : Tendsto (fun n : ℕ => ((n*b:ℕ):ℚ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono
      (fun n => Nat.le_mul_of_pos_right n hb) tendsto_id)
  have hu' := tendsto_const_nhds (x:=(r:ℚ)) |>.div_atTop hu
  have he : Tendsto (fun n : ℕ => ((n*b+r:ℕ):ℚ)/((n*b:ℕ):ℚ)) atTop (𝓝 1) := by
    have g := hu'.const_add 1
    rw [add_zero] at g
    refine g.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [Nat.cast_add,add_div,div_self (by positivity)]
  have g := ((norm_limit h).comp hv).mul (he.pow d)
  rw [one_pow,mul_one] at g
  refine g.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Function.comp_apply,div_pow,div_mul_div_cancel₀ (by positivity)]

theorem common [Nonempty I] (h : Profile P N univ p) (dis : ∀ j, Disjoint (P j) (N j))
    (q : Quasi P N b f) {s : ℕ} (hr : r < b) (hs : s < b) :
    (f r).leadingCoeff ≤ (f s).leadingCoeff := by
  apply le_of_tendsto_of_tendsto (scaled_limit (order h dis q hr) q.1 r)
    (scaled_limit (order h dis q hs) q.1 (b+s))
  filter_upwards [q.line r,q.line (b+s)] with n hn hm
  obtain ⟨y,hy,e⟩ := hn
  obtain ⟨w,hw,e'⟩ := hm
  rw [Nat.mod_eq_of_lt hr] at e
  rw [Nat.add_mod_left,Nat.mod_eq_of_lt hs] at e'
  rw [e,e']
  exact div_le_div_of_nonneg_right (by exact_mod_cast hy.le hw (by omega)) (by positivity)

end Graviterra.Capped.Digits
