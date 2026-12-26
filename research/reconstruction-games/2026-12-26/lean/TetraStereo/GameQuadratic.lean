module
public import TetraStereo.GameLower
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination

@[expose] public section
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
noncomputable section
open Module Matrix Finset Filter Topology

namespace Graviterra.Absorption
open scoped Classical
open Game
variable {α : ℝ}

theorem quadratic_data (ha : Irrational α) (h : IsAlgebraic ℚ α)
    (hd : (minpoly ℚ α).natDegree = 2) :
    ∃ s b : ℚ, α^2 + s*α + b = 0 ∧ 2*α+(s:ℝ) ≠ 0 := by
  let p := minpoly ℚ α
  have hh : p.coeff 2 = 1 := hd ▸ (minpoly.monic h.isIntegral).coeff_natDegree
  refine ⟨p.coeff 1,p.coeff 0,?_,?_⟩
  · have e := minpoly.aeval ℚ α
    change Polynomial.aeval α p = 0 at e
    have e2 : p.natDegree = 2 := hd
    rw [Polynomial.aeval_eq_sum_range,e2] at e
    simp [sum_range_succ,hh,Algebra.smul_def] at e
    linarith
  · intro e
    apply ha
    refine ⟨-p.coeff 1 / 2,?_⟩
    push_cast
    linarith

def singleLoop (a r K d : ℚ) : Game (Fin 3) (Fin 3) where
  loop i j := i=2 ∧ j=2
  reward i j := ![![a+d^2,a-d^2,r-K*d],![a-d^2,a+d^2,r+K*d],![r+d,r-d,0]] i j

theorem singleLoop_eq {a r K d : ℚ} {x : ℝ}
    (hx : 0 < x) (hd : x < d) (ht : |α-r| < d)
    (hk : K*x = α-r) (he : a-α = (α-r)*x) :
    (singleLoop a r K d).Equalizers α := by
  let t : ℝ := α - r
  have h₁ : -d < t := (abs_lt.mp ht).1
  have h₂ : t < d := (abs_lt.mp ht).2
  have h₃ : (0:ℝ) < d := hx.trans hd
  refine ⟨![(d:ℝ)-x,d+x,2*d*x],![(d:ℝ)+t,d-t,2*d*x],?_,?_⟩
  · refine ⟨fun i => ?_, fun j => ⟨0,by simp [singleLoop]⟩,fun j => ?_⟩
    · fin_cases i <;> simp <;> first | linarith | positivity
    · fin_cases j <;> simp [Fin.sum_univ_succ,gap,singleLoop] <;>
        first | linear_combination 2*(d:ℝ)*he | linear_combination 2*(d:ℝ)*hk
  · refine ⟨fun j => ?_, fun i => ⟨0,by simp [singleLoop]⟩,fun i => ?_⟩
    · fin_cases j <;> simp <;> first | linarith | positivity
    · fin_cases i <;> simp [Fin.sum_univ_succ,gap,singleLoop,t] <;>
        first | ring1 | linear_combination 2*(d:ℝ)*he - 2*(d:ℝ)^2*hk |
          linear_combination 2*(d:ℝ)*he + 2*(d:ℝ)^2*hk


private theorem side {s : ℚ} (h : 2*α+(s:ℝ) ≠ 0) (U : Set ℝ) (hu : U ∈ 𝓝 α) :
    ∃ r : ℚ, (r:ℝ) ∈ U ∧ 0 < (α-r)/(2*(r:ℝ)+s) := by
  obtain ⟨ε,hε,hU⟩ := Metric.mem_nhds_iff.mp hu
  rcases h.lt_or_gt with hn|hp
  · obtain ⟨r,hr,hr'⟩ := exists_rat_btwn
      (show α < min (α+ε) (-(s:ℝ)/2) from lt_min (by linarith) (by linarith))
    obtain ⟨a,b⟩ := lt_min_iff.mp hr'
    exact ⟨r,hU (Metric.mem_ball.mpr (by rw [Real.dist_eq,abs_lt];constructor <;> linarith)),
      div_pos_of_neg_of_neg (by linarith) (by linarith)⟩
  · obtain ⟨r,hr,hr'⟩ := exists_rat_btwn
      (show max (α-ε) (-(s:ℝ)/2) < α from max_lt (by linarith) (by linarith))
    obtain ⟨a,b⟩ := max_lt_iff.mp hr
    exact ⟨r,hU (Metric.mem_ball.mpr (by rw [Real.dist_eq,abs_lt];constructor <;> linarith)),
      div_pos (by linarith) (by linarith)⟩

theorem quadratic_game (ha : Irrational α) (h : IsAlgebraic ℚ α)
    (hd : (minpoly ℚ α).natDegree = 2) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ a r K d : ℚ, (singleLoop a r K d).Equalizers α ∧ (singleLoop a r K d).StrongValue α ∧
      ∀ i j, ¬ (singleLoop a r K d).loop i j → |((singleLoop a r K d).reward i j : ℝ)-α| < ρ := by
  obtain ⟨s,b,e,hk⟩ := quadratic_data ha h hd
  let k (r : ℝ) := 2*r+s
  let u (r : ℝ) := (α-r)/k r
  let a (r : ℝ) := (r^2-b)/k r
  have k0 : k α ≠ 0 := hk
  have a0 : a α = α := by
    apply (div_eq_iff k0).mpr
    dsimp [k]; linarith
  have V : ∀ᶠ d : ℝ in 𝓝 0, d^2 < ρ ∧ |k α * d| < ρ ∧ d < ρ := by
    have h1 : ContinuousAt (fun d : ℝ => d^2) 0 := by fun_prop
    have h2 : ContinuousAt (fun d : ℝ => |k α*d|) 0 := by fun_prop
    exact (h1.eventually (gt_mem_nhds (by simpa using hρ))).and
      ((h2.eventually (gt_mem_nhds (by simpa using hρ))).and (gt_mem_nhds hρ))
  obtain ⟨ε,hε,hV⟩ := Metric.eventually_nhds_iff.1 V
  obtain ⟨d,d1,d2⟩ := exists_rat_btwn hε
  obtain ⟨d3,d4,d5⟩ := hV (show dist (d:ℝ) 0 < ε by rwa [Real.dist_eq,sub_zero,abs_of_pos d1])
  have ca : ContinuousAt a α := (show ContinuousAt (fun r : ℝ => r^2-b) α by fun_prop).div
    (by unfold k; fun_prop) k0
  have cu : ContinuousAt u α := (show ContinuousAt (fun r : ℝ => α-r) α by fun_prop).div
    (by unfold k; fun_prop) k0
  have V' : ∀ᶠ r : ℝ in 𝓝 α, u r < d ∧ |α-r| < d ∧
      |a r - α| + d^2 < ρ ∧ |r - α| + |k r*d| < ρ ∧ |r-α| + d < ρ := by
    refine (cu.eventually (gt_mem_nhds (by simpa [u] using d1))).and ?_
    have c1 : ContinuousAt (fun r : ℝ => |α-r|) α := by fun_prop
    have c2 : ContinuousAt (fun r : ℝ => |a r-α|+(d:ℝ)^2) α := by fun_prop
    have c3 : ContinuousAt (fun r : ℝ => |r-α|+|k r*d|) α := by unfold k; fun_prop
    have c4 : ContinuousAt (fun r : ℝ => |r-α|+d) α := by fun_prop
    exact (c1.eventually (gt_mem_nhds (by simpa using d1))).and
      ((c2.eventually (gt_mem_nhds (by simpa [a0] using d3))).and
      ((c3.eventually (gt_mem_nhds (by simpa using d4))).and
        (c4.eventually (gt_mem_nhds (by simpa using d5)))))
  obtain ⟨r,⟨h1,h2,h3,h4,h5⟩,hx⟩ := side hk _ V'
  let K := 2*r+s
  let A := (r^2-b)/K
  have kc : (K:ℝ) = k r := by simp [K,k]
  have ac : (A:ℝ) = a r := by simp [A,a,kc]
  have kn : k r ≠ 0 := fun he => (ne_of_gt hx) (by change u r = 0; simp [u,he])
  have kg : (K:ℝ)*u r = α-r := by rw [kc]; exact mul_div_cancel₀ _ kn
  have ag : (A:ℝ)-α = (α-r)*u r := by
    rw [ac]; dsimp [a,u]
    field_simp
    dsimp [k]; linarith
  have H := singleLoop_eq (x := u r) hx h1 h2 kg ag
  refine ⟨A,r,K,d,H,strong H,fun i j hij => ?_⟩
  rw [abs_lt] at h2
  have hn := sq_nonneg (d:ℝ)
  have z1 := le_abs_self (a r-α)
  have z2 := neg_le_abs (a r-α)
  have z3 := le_abs_self ((r:ℝ)-α)
  have z4 := neg_le_abs ((r:ℝ)-α)
  have z5 := le_abs_self (k r*d)
  have z6 := neg_le_abs (k r*d)
  fin_cases i <;> fin_cases j <;> simp [singleLoop,ac,kc] at hij ⊢ <;>
    rw [abs_lt] <;> constructor <;> linarith

end Graviterra.Absorption

