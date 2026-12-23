module
public import TetraStereo.Layers
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section
/-!
# Graviterra · The uniform finite-budget theorem
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

Parameters in the support and cube bounds depend only on the desired
error. The estimates are then simultaneous over all positive budgets.
-/

noncomputable section
namespace Graviterra.Uniform
open Filter
open scoped Topology

namespace Layers
variable {d n N L t C u : ℕ} {c γ δ : ℝ}

lemma error_eventually (L C : ℕ) (hδ : 0 < δ) :
    ∀ᶠ d : ℕ in atTop, ∀ n : ℕ, 2*L < n → δ*((d:ℝ)-n+1) < n →
      (B d L : ℝ) * Real.exp (-(((n-L:ℕ):ℝ) / 2^(L+C))) ≤ δ := by
  let a := δ / (2*(δ+1)*2^(L+C))
  have pa : 0 < a := by unfold a; positivity
  have rate : Real.exp (-a) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos pa)
  have limit := tendsto_pow_const_mul_const_pow_of_lt_one L (Real.exp_pos _).le rate
  have enough := limit.eventually (gt_mem_nhds (show 0 < δ / (L+1:ℝ) by positivity))
  filter_upwards [enough,eventually_ge_atTop 1] with d h hd
  intro n wide condition
  have bound : a*d ≤ ((n-L:ℕ):ℝ) / 2^(L+C) := by
    rw [Nat.cast_sub (by omega : L ≤ n)]
    have more : 2*(L:ℝ) < n := by exact_mod_cast wide
    unfold a
    field_simp
    nlinarith
  have le := Real.exp_le_exp.mpr (neg_le_neg bound)
  rw [mul_comm a, ← mul_neg, Real.exp_natCast_mul] at le
  have b : (B d L : ℝ) ≤ (L+1:ℝ) * (d:ℝ)^L := by exact_mod_cast Fair.size_bound d L hd
  apply le_trans (mul_le_mul b le (Real.exp_pos _).le (by positivity))
  rw [mul_assoc,mul_comm]
  exact ((lt_div_iff₀ (by positivity : 0 < (L+1:ℝ))).mp h).le

lemma near_gap (hc : 0 ≤ c) (hγ : c < γ) (h1 : γ < 1)
    (ht : 4*((2*u:ℕ)+t:ℝ) ≤ (γ-c)*d)
    (hn : n ≤ d) (close : γ*((d:ℝ)-n+1) < n) :
    c*((d:ℝ)-n+↑(2*u:ℕ)+t+1) ≤ (n:ℝ)-↑(2*u:ℕ)-t ∧ t+2*u ≤ n := by
  let z : ℝ := ((2*u:ℕ) : ℝ)+t
  have nz : 0 ≤ z := by unfold z; positivity
  have good : (1+γ)*(1+c) ≤ 4 := by nlinarith
  have l : (1+γ)*(1+c)*z ≤ (γ-c)*(d+1) :=
    (mul_le_mul_of_nonneg_right good nz).trans (ht.trans (by linarith))
  have e := mul_lt_mul_of_pos_left close (show 0 < 1+c by linarith)
  have f : c*((d:ℝ)-n+z+1) ≤ (n:ℝ)-z := by
    apply le_of_mul_le_mul_left _ (show 0 < 1+γ by linarith)
    linarith only [l,e]
  have nd : (n:ℝ) ≤ d := Nat.cast_le.mpr hn
  have small := mul_nonneg hc (show 0 ≤ (d:ℝ)-n+z+1 by linarith)
  unfold z at f small
  refine ⟨by linarith,?_⟩
  exact_mod_cast (show (t:ℝ) + ((2*u:ℕ):ℝ) ≤ n by linarith)

lemma choose_params (hδ : 0 < δ) :
    ∃ (u t : ℕ) (c γ : ℝ) (L : ℕ),
      1/(2:ℝ)^(u+1) ≤ δ ∧ 0 < t ∧ 2 * ((2*u:ℕ):ℝ) ≤ δ*t ∧
      0 ≤ c ∧ c < γ ∧ γ < 1 ∧ 2*(t:ℝ)*(1-c) ≤ 1 ∧ γ^L ≤ δ := by
  obtain ⟨u,hu⟩ := exists_pow_lt_of_lt_one hδ (show (1:ℝ)/2 < 1 by norm_num)
  obtain ⟨t,ht⟩ := exists_nat_gt ((2*((2*u:ℕ):ℝ))/δ)
  have tp : 0 < (t:ℝ) := lt_of_le_of_lt (by positivity) ht
  have tn : 0 < t := by exact_mod_cast tp
  have t1 : 1 ≤ (t:ℝ) := by exact_mod_cast (show 1 ≤ t from tn)
  let c := 1-1/(2*(t:ℝ))
  have cp : 0 ≤ c := sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith))
  have c1 : c < 1 := sub_lt_self _ (by positivity)
  let γ := (1+c)/2
  have cg : c < γ := by unfold γ; linarith
  have ge : γ < 1 := by unfold γ; linarith
  obtain ⟨L,hL⟩ := exists_pow_lt_of_lt_one hδ ge
  refine ⟨u,t,c,γ,L,?_,tn,?_,cp,cg,ge,?_,hL.le⟩
  · rw [div_pow,one_pow] at hu
    exact (div_le_div_of_nonneg_left zero_le_one (by positivity)
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.le_succ u))).trans hu.le
  · rw [mul_comm δ]
    exact ((div_lt_iff₀ hδ).mp ht).le
  unfold c
  field_simp
  linarith

theorem simultaneous (hδ : 0 < δ) :
    ∀ᶠ d : ℕ in atTop, ∀ N : ℕ, 0 < N →
      (1-3*δ)*B d N ≤ (J d N : ℝ) := by
  obtain ⟨u,t,c,γ,L,decay,tp,enough,hc,hγ,h1,loss,tiny⟩ := choose_params hδ
  let C := u+1
  let K := 2*L+C+1
  have gap : 0 < γ-c := sub_pos.mpr hγ
  have far (r : ℝ) : ∀ᶠ d : ℕ in atTop, r ≤ (d:ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop r)
  filter_upwards [eventually_ge_atTop 2,error_eventually L C hδ,
      far (4*((2*u:ℕ)+t:ℝ)/(γ-c)),far ((2:ℝ)^u/δ),far (((K:ℝ)*(1+δ))/δ)]
    with d hd err scale cost large
  intro N pos
  let n := min d N
  have hn : n ≤ d := min_le_left _ _
  have nN : n ≤ N := min_le_right _ _
  have pn : 0 < n := by unfold n; omega
  by_cases central : γ*((d:ℝ)-n+1) < n
  · have sc : 4*((2*u:ℕ)+t:ℝ) ≤ (γ-c)*d := by
      rw [mul_comm (γ-c)]
      exact (div_le_iff₀ gap).mp scale
    have co : (2:ℝ)^u ≤ δ*d := by rw [mul_comm δ]; exact (div_le_iff₀ hδ).mp cost
    obtain ⟨bound,ht⟩ := near_gap hc hγ h1 sc hn central
    have equal : B d n = B d N := by simp [B,n]
    exact near u hd hn nN equal hc (hγ.trans h1).le bound ht loss tp decay enough co
  have ordinary : (n:ℝ) ≤ γ*((d:ℝ)-n+1) := le_of_not_gt central
  have strict : n < d := by
    by_contra! opposite
    have eq : (n:ℝ) = d := by exact_mod_cast le_antisymm hn opposite
    have dd : (2:ℝ) ≤ d := by exact_mod_cast hd
    rw [eq] at ordinary
    linarith
  have co : n = N := min_eq_right (by unfold n at strict; omega)
  rw [co] at ordinary strict
  by_cases small : (N:ℝ) ≤ δ*((d:ℝ)-N+1)
  · exact (mul_le_mul_of_nonneg_right (by linarith : 1-3*δ ≤ 1-δ) (Nat.cast_nonneg _)).trans
      (sparse strict pos hδ.le small)
  have big : K ≤ N := by
    have h : (K:ℝ)*(1+δ) ≤ d*δ := (div_le_iff₀ hδ).mp large
    have le : (K:ℝ) ≤ N := by
      apply le_of_mul_le_mul_right _ (show 0 < 1+δ by linarith)
      linarith
    exact_mod_cast le
  have wide : 2*L < N := by unfold K at big; omega
  exact middle strict (hc.trans hγ.le) ordinary wide (C := C)
    (by unfold K at big; omega) tiny decay (err N wide (lt_of_not_ge small))

end Layers

/-- The two ratios converge to one uniformly over every positive
integer budget. The single threshold for d works for all N. -/
theorem uniform (ε : ℝ) (pos : 0 < ε) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ N : ℕ, 0 < N →
      0 < P d N ∧
      |(J d N : ℝ) / P d N - 1| < ε ∧
      |(H d N : ℝ) / P d N - 1| < ε := by
  let δ := min (ε/4) (1/4)
  have hp : 0 < δ := lt_min (by positivity) (by norm_num)
  have hl : δ ≤ ε/4 := min_le_left _ _
  have hs : δ ≤ 1/4 := min_le_right _ _
  have h := (Layers.simultaneous hp).and (eventually_ge_atTop 1)
  obtain ⟨d₀,hd₀⟩ := eventually_atTop.1 h
  refine ⟨d₀,?_⟩
  intro d hd N hN
  obtain ⟨best,big⟩ := hd₀ d hd
  have sz := Layers.at_least d hN
  have wt := Layers.tail d N
  have p : 0 < P d N := by omega
  have pp : 0 < (P d N : ℝ) := Nat.cast_pos.mpr p
  have db : (P d N : ℝ) ≤ B d N := by exact_mod_cast (by omega : P d N ≤ B d N)
  have lo := (mul_le_mul_of_nonneg_left db (show 0 ≤ 1-3*δ by linarith)).trans (best N hN)
  have jh : (J d N : ℝ) ≤ H d N := Nat.cast_le.mpr (upper d N).1
  have up : (H d N : ℝ) ≤ P d N := Nat.cast_le.mpr (upper d N).2
  have both (x : ℝ) (hx : (J d N : ℝ) ≤ x) (hx' : x ≤ H d N) :
      |x / P d N - 1| < ε := by
    have top := (div_le_one pp).mpr (hx'.trans up)
    have bottom := (le_div_iff₀ pp).mpr (lo.trans hx)
    rw [abs_lt]
    constructor <;> linarith
  exact ⟨p,both _ le_rfl jh,both _ jh le_rfl⟩


/-- Once the budget reaches the dimension, the deficit from 2^d
is bounded by the sum of two powers at the half dimension. -/
theorem exponential (d N : ℕ) (hd : 2 ≤ d) (budget : d ≤ N) :
    2^d - 2^(d/2) - 2^((d+1)/2-1) + 1 ≤ J d N := by
  let r := (d+1)/2
  have h := cube d N r hd (by unfold r; omega) (by unfold r; omega)
  have b : B (d-(2*r-1)) (N-(2*r-2)) = 2^(d-(2*r-1)) := by
    unfold B
    rw [min_eq_left (by unfold r; omega),Nat.sum_range_choose]
  rw [b,mul_assoc,← pow_add,show r-1+(d-(2*r-1)) = d/2 by unfold r; omega,
    Nat.sub_mul,one_mul,← pow_add,show r+d/2=d by unfold r; omega] at h
  exact h

end Graviterra.Uniform
