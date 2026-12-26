module
public import TetraStereo.DigitsLeading
/-! Graviterra · Integer costs along a ray of score caps. -/
@[expose] public noncomputable section
open Filter Finset Polynomial Topology
open scoped Classical Pointwise
namespace Graviterra.Capped.Digits
open Depth
variable {I J : Type} [Fintype I] [Fintype J] {P N : J → Set I} {p : List ℕ}
variable {b r : ℕ} {f : ℕ → Polynomial ℚ}


def RealPrice (P N : J → Set I) (W : ℝ → ℕ) :=
  ∀ r : ℝ, 0 ≤ r → ∀ T, Feasible Set.univ (rowGap P N r) (fun _ => 1) T ↔ W r ≤ T

omit [Fintype I] in
theorem tighten {r s : ℝ} (e : r ≤ s) {T : ℕ}
    (h : Feasible Set.univ (rowGap P N s) (fun _ => 1) T) :
    Feasible Set.univ (rowGap P N r) (fun _ => 1) T := by
  obtain ⟨x,hx,w⟩ := h
  refine ⟨x,hx,fun i hi => (w i hi).trans (sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))⟩
  simp only [rowGap]
  split_ifs <;> simp [e]

theorem price_exists [Nonempty I] (h : Profile P N univ p)
    (dis : ∀ j, Disjoint (P j) (N j)) : ∃ W, RealPrice P N W := by
  have exists_budget (r : ℝ) :
      ∃ T, Feasible Set.univ (rowGap P N r) (fun _ => 1) T :=
    ⟨_,tighten (Nat.le_ceil r) (exponent h dis _).2⟩
  refine ⟨fun r => Nat.find (exists_budget r),fun r _ T => ⟨Nat.find_min' _,?_⟩⟩
  intro he
  obtain ⟨x,c,g⟩ := Nat.find_spec (exists_budget r)
  exact ⟨x,c.trans he,g⟩

omit [Fintype I] in
theorem RealPrice.mono {W : ℝ → ℕ} (w : RealPrice P N W) {r s : ℝ} (hr : 0 ≤ r)
    (e : r ≤ s) : W r ≤ W s := (w _ hr _).mp (tighten e ((w _ (hr.trans e) _).mpr le_rfl))

theorem progression [Nonempty I] (h : Profile P N univ p) (dis : ∀ j, Disjoint (P j) (N j))
    (q : Quasi P N b f) {W : ℝ → ℕ} (w : RealPrice P N W) :
    Tendsto (fun n : ℕ => (W n:ℝ)/(n:ℝ)^(p.length-1)) atTop
      (𝓝 ((f 0).leadingCoeff:ℝ)) := by
  have t (i : Fin b) : Tendsto (fun n : ℕ => (f i.val).eval (n:ℚ)/(n:ℚ)^(p.length-1))
      atTop (𝓝 (f 0).leadingCoeff) := by
    have e := le_antisymm (common h dis q i.isLt q.1) (common h dis q q.1 i.isLt)
    rw [←e]
    exact (norm_limit (order h dis q i.isLt)).comp tendsto_natCast_atTop_atTop
  have u : Tendsto (fun n : ℕ => (f (n%b)).eval (n:ℚ)/(n:ℚ)^(p.length-1))
      atTop (𝓝 (f 0).leadingCoeff) := by
    intro s hs
    change ∀ᶠ n : ℕ in atTop, (f (n%b)).eval (n:ℚ)/(n:ℚ)^(p.length-1) ∈ s
    filter_upwards [eventually_all.mpr (fun i => (t i).eventually hs)] with n hn
    exact hn ⟨n%b,Nat.mod_lt _ q.1⟩
  refine ((Rat.continuous_coe_real.tendsto _).comp u).congr' ?_
  filter_upwards [q.2] with n hn
  obtain ⟨y,hy,e⟩ := hn
  have hn' : Exact P N n (W n) := w _ (by positivity)
  have eq : y = W n := le_antisymm (hy.le hn' le_rfl) (hn'.le hy le_rfl)
  simp only [Function.comp_apply,e,eq,Rat.cast_div,Rat.cast_pow,Rat.cast_natCast]

end Graviterra.Capped.Digits
