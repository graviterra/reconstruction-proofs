module
public import TetraStereo.Limit
public import Mathlib.Probability.CentralLimitTheorem
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.CDF
public import Mathlib.Analysis.SpecialFunctions.Choose
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.LevyConvergence

@[expose] public section
/-!
# Graviterra · The finite-budget transition
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

The binomial random variable is centered at n/2, then rescaled by
2/√n. Translating by the moving threshold keeps the test set fixed.
-/

noncomputable section
namespace Graviterra.Uniform
namespace Profile
open Filter Finset MeasureTheory ProbabilityTheory
open scoped Real Topology

def half : Set.Icc (0:ℝ) 1 := ⟨1/2,by norm_num,by norm_num⟩
def walk (n k : ℕ) : ℝ := 2*k-n
def center (n k : ℕ) : ℝ := (√n)⁻¹ * walk n k
def coin (n : ℕ) : Measure ℕ := binomial n half
instance (n : ℕ) : IsProbabilityMeasure (coin n) := by unfold coin; infer_instance

lemma upto (n : ℕ) : Finset.Iic n = range (n+1) := by
  ext; simp

lemma mean : (∫ k, walk 1 k ∂coin 1) = 0 := by
  rw [coin,integral_binomial,upto]
  norm_num [sum_range_succ,walk,half]

lemma square : (∫ k, (walk 1 ^ 2) k ∂coin 1) = 1 := by
  rw [coin,integral_binomial,upto]
  norm_num [sum_range_succ,walk,half]

lemma cf (n : ℕ) (t : ℝ) :
    charFun ((coin n).map (walk n)) t =
      ((1/2:ℂ)*Complex.exp (t*Complex.I)+(1/2:ℂ)*Complex.exp (-(t*Complex.I)))^n := by
  rw [charFun_apply_real, integral_map (by fun_prop) (by fun_prop),coin,integral_binomial,
    upto,add_pow]
  refine sum_congr rfl ?_
  intro k hk
  have le := Nat.le_of_lt_succ (mem_range.mp hk)
  rw [Complex.real_smul,mul_pow,mul_pow,← Complex.exp_natCast_mul,← Complex.exp_natCast_mul]
  have e : (t:ℂ) * ↑(walk n k) * Complex.I =
      k * (t * Complex.I) + (n-k:ℕ) * (-(t * Complex.I)) := by
    unfold walk
    push_cast [Nat.cast_sub le]
    ring
  rw [e,Complex.exp_add]
  have sub : 1 - (half : ℝ) = 1/2 := by norm_num [half]
  rw [sub,show (half : ℝ) = 1/2 by rfl]
  push_cast
  ring

def bell (n : ℕ) : ProbabilityMeasure ℝ := ⟨(coin n).map (center n),inferInstance⟩
def normal : ProbabilityMeasure ℝ := ⟨gaussianReal 0 1,inferInstance⟩

lemma distribution : Tendsto bell atTop (𝓝 normal) := by
  refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr fun t => ?_
  have h := tendsto_charFun_inv_sqrt_mul_pow (X := walk 1) (P := coin 1)
    (by fun_prop) mean square t
  change Tendsto (fun n => charFun ((coin n).map (center n)) t) atTop
    (𝓝 (charFun (gaussianReal 0 1) t))
  have e (n : ℕ) :
      charFun ((coin n).map (center n)) t =
      charFun ((coin 1).map (walk 1)) ((√n)⁻¹*t) ^ n := by
    unfold center
    rw [charFun_map_mul_comp (f := walk n) (by fun_prop),cf,cf,pow_one]
  simpa only [e,charFun_gaussianReal,Complex.ofReal_zero,mul_zero,zero_mul,zero_sub,NNReal.coe_one,
    Complex.ofReal_one,one_mul,neg_div] using h

def shift (μ : ProbabilityMeasure ℝ) (y : ℝ) : ProbabilityMeasure ℝ :=
  ⟨(μ : Measure ℝ).map (· + -y),inferInstance⟩

lemma moving {μ : ℕ → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ}
    {a : ℕ → ℝ} {b : ℝ} (law : Tendsto μ atTop (𝓝 ν))
    (bound : Tendsto a atTop (𝓝 b)) :
    Tendsto (fun n => shift (μ n) (a n)) atTop (𝓝 (shift ν b)) := by
  refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr fun t => ?_
  have cf := ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp law t
  have co : Continuous (fun z : ℝ => Complex.exp ((t * -z:ℝ) * Complex.I)) := by fun_prop
  have h := cf.mul ((co.tendsto b).comp bound)
  simpa [shift,charFun_map_add_const,Function.comp_def] using h

lemma shift_eval (μ : ProbabilityMeasure ℝ) (a : ℝ) :
    (shift μ a : Measure ℝ).real (Set.Iic 0) = (μ : Measure ℝ).real (Set.Iic a) := by
  change ((μ : Measure ℝ).map (· + -a)).real _ = _
  rw [map_measureReal_apply (by fun_prop) measurableSet_Iic]
  congr 1
  ext x
  simp [← sub_eq_add_neg]

lemma weight (n m : ℕ) : (coin n).real (Set.Iic m) = (B n m : ℝ) / 2^n := by
  have e : Set.Iic m = (range (m+1) : Set ℕ) := by ext i; simp
  rw [e,← sum_measureReal_singleton,Layers.whole,Nat.cast_sum,sum_div]
  refine sum_congr rfl ?_
  intro k _
  rw [coin,binomial_real_singleton]
  by_cases h : k ≤ n
  · have sub : 1 - (half : ℝ) = 1/2 := by norm_num [half]
    rw [sub,show (half:ℝ) = 1/2 by rfl,mul_assoc,← pow_add,Nat.add_sub_of_le h,div_pow,one_pow]
    ring
  rw [Nat.choose_eq_zero_of_lt (by omega : n < k)]
  simp

lemma evaluate (n m : ℕ) (pos : 0 < n) :
    ((coin n).map (center n)).real (Set.Iic (center n m)) = (B n m : ℝ) / 2^n := by
  rw [map_measureReal_apply (by fun_prop) measurableSet_Iic,← weight]
  congr 1
  ext x
  have hp : 0 < (√n)⁻¹ := by positivity
  change (√n)⁻¹ * (2*x - (n:ℝ)) ≤ (√n)⁻¹ * (2*m - (n:ℝ)) ↔ x ≤ m
  rw [mul_le_mul_iff_right₀ hp,sub_le_sub_iff_right,mul_le_mul_iff_right₀ (by norm_num : (0:ℝ) < 2)]
  exact Nat.cast_le

lemma gaussian (N : ℕ → ℕ) (s : ℝ)
    (window : Tendsto (fun n => ((N n:ℝ) - n/2) / √n) atTop (𝓝 s)) :
    Tendsto (fun n => (B n (N n) : ℝ) / 2^n) atTop (𝓝 (cdf (gaussianReal 0 1) (2*s))) := by
  have a : Tendsto (fun n => center n (N n)) atTop (𝓝 (2*s)) := by
    refine (window.const_mul 2).congr' (Eventually.of_forall fun n => ?_)
    unfold center walk
    ring
  have weak := moving distribution a
  have nil : (shift normal (2*s) : Measure ℝ) (frontier (Set.Iic 0)) = 0 := by
    change ((gaussianReal 0 1).map (· + -(2*s))) _ = 0
    rw [frontier_Iic,gaussianReal_map_add_const]
    have : NullSingletonClass (gaussianReal (0 + -(2*s)) 1) :=
      nullSingletonClass_gaussianReal one_ne_zero
    exact measure_singleton _
  have conv := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' weak nil
  have real := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp conv
  change Tendsto
    (fun n => (shift (bell n) (center n (N n)) : Measure ℝ).real (Set.Iic 0))
    atTop (𝓝 ((shift normal (2*s) : Measure ℝ).real (Set.Iic 0))) at real
  rw [shift_eval] at real
  rw [cdf_eq_real]
  refine real.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [shift_eval]
  exact evaluate n (N n) hn

lemma ratios (N : ℕ → ℕ) (pos : ∀ᶠ n in atTop, 0 < N n)
    (f : ℕ → ℕ → ℕ) (which : f = J ∨ f = H) :
    Tendsto (fun n => (f n (N n) : ℝ) / P n (N n)) atTop (𝓝 1) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨n₀,h⟩ := uniform ε hε
  filter_upwards [eventually_ge_atTop n₀,pos] with n hn hp
  obtain ⟨_,j,k⟩ := h n hn (N n) hp
  rw [Real.dist_eq]
  rcases which with rfl|rfl
  · exact j
  exact k

lemma transfer (N : ℕ → ℕ) (pos : ∀ᶠ n in atTop, 0 < N n)
    (den : ℕ → ℝ) (a : ℝ) (base : Tendsto (fun n => (P n (N n) : ℝ) / den n) atTop (𝓝 a))
    (f : ℕ → ℕ → ℕ) (which : f = J ∨ f = H) :
    Tendsto (fun n => (f n (N n) : ℝ) / den n) atTop (𝓝 a) := by
  have h := (ratios N pos f which).mul base
  rw [one_mul] at h
  refine h.congr' ?_
  obtain ⟨n₀,ok⟩ := uniform 1 one_pos
  filter_upwards [eventually_ge_atTop n₀,pos] with n hn hp
  have nz : (P n (N n) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (ok n hn (N n) hp).1).ne'
  rw [← mul_div_assoc,div_mul_cancel₀ _ nz]

lemma unshift (N : ℕ → ℕ) (den : ℕ → ℝ) (a : ℝ)
    (base : Tendsto (fun n => (B n (N n) : ℝ) / den n) atTop (𝓝 a))
    (big : Tendsto den atTop atTop) :
    Tendsto (fun n => (P n (N n) : ℝ) / den n) atTop (𝓝 a) := by
  have h := base.sub ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp big)
  rw [sub_zero] at h
  exact h.congr' (Eventually.of_forall fun n => by
    simp [Layers.tail,add_div])

end Profile
open Profile Filter ProbabilityTheory Finset
open scoped Real Topology

/-- In the central window the normalized extrema have the same
transition as a fair binomial random variable. -/
theorem transition (N : ℕ → ℕ) (s : ℝ)
    (window : Tendsto (fun n => ((N n:ℝ) - n/2) / √n) atTop (𝓝 s)) :
    Tendsto (fun n => (J n (N n) : ℝ) / 2^n) atTop (𝓝 (cdf (gaussianReal 0 1) (2*s))) ∧
    Tendsto (fun n => (H n (N n) : ℝ) / 2^n) atTop (𝓝 (cdf (gaussianReal 0 1) (2*s))) := by
  have pos : ∀ᶠ n in atTop, 0 < N n := by
    have squareRoot := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    filter_upwards [window.eventually (lt_mem_nhds (show s-1 < s by linarith)),
      squareRoot.eventually (eventually_gt_atTop (2*(1-s))),eventually_gt_atTop 0] with n hn he hp
    have sq : 0 < √(n:ℝ) := by positivity
    have low := (lt_div_iff₀ sq).mp hn
    change 2*(1-s) < √(n:ℝ) at he
    have high := mul_lt_mul_of_pos_right he sq
    exact Nat.cast_pos.mp (show 0 < (N n : ℝ) by nlinarith [Real.sq_sqrt (Nat.cast_nonneg n)])
  have h := unshift N (fun n => (2:ℝ)^n) _ (gaussian N s window)
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  exact ⟨transfer _ pos _ _ h J (Or.inl rfl),transfer _ pos _ _ h H (Or.inr rfl)⟩

namespace Profile

def previous (d n : ℕ) : ℝ := ∑ j ∈ range n, (B d j : ℝ)

lemma identity (d n : ℕ) (small : n ≤ d) :
    ((d:ℝ)-2*n)*B d n + 2*previous d n = ((d:ℝ)-n)*d.choose n := by
  induction n with
  | zero => simp [B,previous]
  | succ n ih =>
    have hn : n ≤ d := by omega
    specialize ih hn
    have c := Layers.recurrence d n
    rw [Nat.cast_sub hn] at c
    rw [Layers.step]
    unfold previous at *
    rw [sum_range_succ]
    push_cast
    linarith

lemma previous_bound (d n : ℕ) (small : n ≤ d) (c : ℝ) (hc : 0 ≤ c) (one : c < 1)
    (lim : (n:ℝ) ≤ c * (d-n:ℝ)) :
    previous d n ≤ c / (1-c) * B d n := by
  have h : previous d n ≤ ∑ i ∈ range n, c * B d (i+1) := by
    refine sum_le_sum fun i hi => ?_
    have lt := mem_range.mp hi
    have rel : (i:ℝ)+1 ≤ n := by exact_mod_cast lt
    apply Layers.ratio (by omega) hc
    exact rel.trans (lim.trans (mul_le_mul_of_nonneg_left (by linarith) hc))
  rw [← mul_sum] at h
  have eq : (∑ i ∈ range n, (B d (i+1):ℝ)) + (B d 0:ℝ) = previous d n + B d n := by
    rw [← sum_range_succ' (fun i => (B d i:ℝ)) n,sum_range_succ]
    rfl
  have le : (∑ i ∈ range n, (B d (i+1):ℝ)) ≤ previous d n + B d n := by
    linarith [Nat.cast_nonneg (α := ℝ) (B d 0)]
  have result := h.trans (mul_le_mul_of_nonneg_left le hc)
  rw [div_mul_eq_mul_div,le_div_iff₀ (by linarith : 0 < 1-c)]
  linarith

lemma subcritical {N : ℕ → ℕ} {a : ℝ}
    (pos : ∀ᶠ n in atTop, 0 < N n) (ratio : Tendsto (fun d => (N d:ℝ)/d) atTop (𝓝 a))
    (lower : 0 ≤ a) (ha : a < 1/2) :
    Tendsto (fun d => (P d (N d) : ℝ) / d.choose (N d)) atTop (𝓝 ((1-a)/(1-2*a))) := by
  let r := (a+1/2)/2
  have r0 : 0 < r := by unfold r; linarith
  have r1 : r < 1/2 := by unfold r; linarith
  let c := r/(1-r)
  have c0 : 0 < c := div_pos r0 (by linarith)
  have c1 : c < 1 := (div_lt_one (by linarith : 0 < 1-r)).mpr (by linarith)
  have below : ∀ᶠ d in atTop, N d < d ∧ (N d:ℝ) ≤ c*((d:ℝ)-N d) := by
    filter_upwards [ratio.eventually (gt_mem_nhds (show a < r by unfold r; linarith)),
      eventually_gt_atTop 0] with d h hd
    have dp : 0 < (d:ℝ) := by positivity
    have b := (div_lt_iff₀ dp).mp h
    refine ⟨Nat.cast_lt.mp (show (N d:ℝ) < d by nlinarith),?_⟩
    unfold c
    rw [div_mul_eq_mul_div,le_div_iff₀ (by linarith : 0 < 1-r)]
    linarith
  have error : Tendsto (fun d => previous d (N d) / (B d (N d) * (d:ℝ))) atTop (𝓝 0) := by
    have bound : Tendsto (fun d : ℕ => c / (1-c) / (d:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds bound ?_ ?_
    · exact Eventually.of_forall fun d => by unfold previous; positivity
    filter_upwards [below,pos] with d h hp
    have pp : 0 < (B d (N d):ℝ) := Nat.cast_pos.mpr ((Nat.zero_lt_succ _).trans_le (Layers.at_least d hp))
    rw [← div_div]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ pp).mpr (previous_bound _ _ h.1.le c c0.le c1 h.2))
      (Nat.cast_nonneg _)
  have main : Tendsto (fun d => (d.choose (N d) : ℝ) / B d (N d)) atTop
      (𝓝 ((1-2*a)/(1-a))) := by
    have f := ((tendsto_const_nhds (x := (1:ℝ))).sub (ratio.const_mul 2)).add (error.const_mul 2)
    have l := f.div ((tendsto_const_nhds (x := (1:ℝ))).sub ratio) (by linarith)
    rw [mul_zero,add_zero] at l
    refine l.congr' ?_
    filter_upwards [below,pos,eventually_gt_atTop 0] with d h hp hd
    have pp : 0 < (B d (N d):ℝ) := Nat.cast_pos.mpr ((Nat.zero_lt_succ _).trans_le (Layers.at_least d hp))
    have dp : 0 < (d:ℝ) := by positivity
    have lt : (N d:ℝ) < d := Nat.cast_lt.mpr h.1
    have nz : 0 < 1 - (N d:ℝ) / d := sub_pos.mpr ((div_lt_one dp).mpr lt)
    have eq := identity d (N d) h.1.le
    rw [Pi.div_apply,div_eq_div_iff nz.ne' pp.ne']
    field_simp
    linarith only [eq]
  have shifted : Tendsto (fun d => (P d (N d):ℝ) / B d (N d)) atTop (𝓝 1) := by
    apply unshift
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [pos] with d hp
      exact (div_self (Nat.cast_ne_zero.mpr (by have := Layers.at_least d hp; omega))).symm
    apply tendsto_atTop_mono' _ _ tendsto_natCast_atTop_atTop
    filter_upwards [pos] with d hp
    exact Nat.cast_le.mpr (by have := Layers.at_least d hp; omega)
  have h := shifted.div main (div_ne_zero (by linarith) (by linarith))
  rw [one_div,inv_div] at h
  refine h.congr' ?_
  filter_upwards [pos] with d hp
  have pn : (B d (N d):ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := Layers.at_least d hp; omega)
  rw [Pi.div_apply,div_div_div_cancel_right₀ pn]

end Profile

/-- The prefactor for budgets converging to any fixed fraction below
one half, including ratios converging to zero. -/
theorem below_half (N : ℕ → ℕ) (a : ℝ) (pos : ∀ᶠ d in atTop, 0 < N d)
    (rate : Tendsto (fun d => (N d:ℝ)/d) atTop (𝓝 a)) (lower : 0 ≤ a) (upper : a < 1/2) :
    Tendsto (fun d => (J d (N d) : ℝ) / d.choose (N d)) atTop (𝓝 ((1-a)/(1-2*a))) ∧
    Tendsto (fun d => (H d (N d) : ℝ) / d.choose (N d)) atTop (𝓝 ((1-a)/(1-2*a))) := by
  have e := subcritical pos rate lower upper
  exact ⟨transfer N pos (fun d => d.choose (N d)) _ e J (Or.inl rfl),
    transfer N pos (fun d => d.choose (N d)) _ e H (Or.inr rfl)⟩

open Asymptotics

/-- With fixed positive N, each extremum is asymptotic to d^N/N!. -/
theorem fixed (N : ℕ) (pos : 0 < N) :
    (fun d : ℕ => (J d N : ℝ)) ~[atTop] (fun d => (d:ℝ)^N / N.factorial) ∧
    (fun d : ℕ => (H d N : ℝ)) ~[atTop] (fun d => (d:ℝ)^N / N.factorial) := by
  have rate : Tendsto (fun d : ℕ => (N:ℝ)/d) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨j,h⟩ := below_half (fun _ => N) 0 (Eventually.of_forall fun _ => pos)
    rate le_rfl (by norm_num)
  norm_num at j h
  have nz : ∀ᶠ d : ℕ in atTop, (d.choose N : ℝ) ≠ 0 := by
    filter_upwards [eventually_ge_atTop N] with d hd
    exact (Nat.cast_pos.mpr (Nat.choose_pos hd)).ne'
  exact ⟨((isEquivalent_iff_tendsto_one nz).mpr j).trans (isEquivalent_choose N),
    ((isEquivalent_iff_tendsto_one nz).mpr h).trans (isEquivalent_choose N)⟩

end Graviterra.Uniform
