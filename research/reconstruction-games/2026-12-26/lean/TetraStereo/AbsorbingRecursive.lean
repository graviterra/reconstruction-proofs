module
public import TetraStereo.AbsorbingSupport
public import TetraStereo.DiscountSaddle

/-! Graviterra • SMALL §8 (14) for rational stochastic recursive absorption.
On a live move the expected immediate payoff is the absorption probability
times the absorbing reward. No stationarity or limit equalizers are assumed. -/
@[expose] public noncomputable section
open Module Matrix Finset Filter Topology
open scoped Classical
namespace Graviterra.Absorption.Weighted
open Graviterra.Discount
variable {I J : Type} [Fintype I] [Fintype J] {α : ℝ} {G : Weighted I J}

omit [Fintype I] [Fintype J] in
theorem value_entry (G : Weighted I J) (d v : ℝ) (i : I) (j : J) :
    valueMatrix G.A G.Q G.reward d v i j = G.gap ((1-d)*v) i j - d*v := by
  rw [gap_eq]
  simp only [valueMatrix,num,den,A,Rat.cast_mul]
  ring

theorem discount_limit (G : Weighted I J) (d v : ℕ → ℝ) (x : ℕ → Mix I) (y : ℕ → Mix J)
    (hd : ∀ n, 0 < d n ∧ d n ≤ 1) (hd0 : Tendsto d atTop (𝓝 0))
    (α : ℝ) (hv : Tendsto v atTop (𝓝 α))
    (hc : ∀ n j, 0 ≤ ∑ i, valueMatrix G.A G.Q G.reward (d n) (v n) i j * (x n).p i)
    (hr : ∀ n i, (∑ j, valueMatrix G.A G.Q G.reward (d n) (v n) i j * (y n).p j) ≤ 0) :
    G.Limit α := by
  refine ⟨d,v,x,y,hd,hd0,hv,fun n => ⟨fun j => ?_,fun i => ?_⟩⟩
  · have h := hc n j
    simp only [value_entry,sub_mul,sum_sub_distrib,←mul_sum,Mix.prob,mul_one,sub_nonneg] at h
    simpa only [sub_mul,mul_comm ((x n).p _)] using h
  · have h := hr n i
    simp only [value_entry,sub_mul,sum_sub_distrib,←mul_sum,Mix.prob,mul_one,sub_nonpos] at h
    simpa only [sub_mul,mul_comm ((y n).p _)] using h

omit [Fintype I] [Fintype J] in
theorem signs {i : I} {j : J} :
    (0 < G.gap α i j ↔ 0 < G.Q i j ∧ α < (G.reward i j:ℝ)) ∧
    (G.gap α i j < 0 ↔ 0 < G.Q i j ∧ (G.reward i j:ℝ) < α) := by
  rw [gap_eq]
  rcases (G.nonneg i j).eq_or_lt with h|h
  · simp [←h]
  · have hp : 0 < (G.Q i j:ℝ) := by exact_mod_cast h
    have hs (x : ℝ) : (G.Q i j:ℝ) * x < 0 ↔ x < 0 := by
      simpa using (mul_lt_mul_iff_right₀ hp (b := x) (c := (0:ℝ)))
    simp [h,mul_pos_iff_of_pos_left hp,hs,sub_pos,sub_neg]

theorem paid_bound (ha : Irrational α) (H : G.Limit α) :
    2 * (minpoly ℚ α).natDegree ≤ Fintype.card {z : I × J // 0 < G.Q z.1 z.2} := by
  let f : G.endings → {z : I × J // 0 < G.Q z.1 z.2} :=
    fun z => ⟨z.val,lt_of_le_of_ne (G.nonneg _ _) (Ne.symm z.property)⟩
  exact (absorbing_lower ha H).trans (Fintype.card_le_of_injective f fun _ _ he =>
    Subtype.ext (congrArg (fun z : {z : I × J // 0 < G.Q z.1 z.2} => z.val) he))

theorem paid_core (ha : Irrational α) (H : G.Limit α) :
    ∃ (p : I → Prop) (q : J → Prop),
      (minpoly ℚ α).natDegree ≤ Fintype.card (Subtype p) ∧
      (minpoly ℚ α).natDegree ≤ Fintype.card (Subtype q) ∧
      (∀ i : Subtype p, (∃ j : Subtype q, 0 < G.Q i j ∧ α < (G.reward i j:ℝ)) ∧
        (∃ j : Subtype q, 0 < G.Q i j ∧ (G.reward i j:ℝ) < α)) ∧
      (∀ j : Subtype q, (∃ i : Subtype p, 0 < G.Q i j ∧ α < (G.reward i j:ℝ)) ∧
        (∃ i : Subtype p, 0 < G.Q i j ∧ (G.reward i j:ℝ) < α)) := by
  simpa only [signs.1,signs.2] using sign_core ha H

theorem stochastic_recursive (G : Weighted I J) (d v : ℕ → ℝ) (x : ℕ → Mix I) (y : ℕ → Mix J)
    (hd : ∀ n, 0 < d n ∧ d n ≤ 1) (hd0 : Tendsto d atTop (𝓝 0))
    (α : ℝ) (ha : Irrational α) (hv : Tendsto v atTop (𝓝 α))
    (hc : ∀ n j, 0 ≤ ∑ i, valueMatrix G.A G.Q G.reward (d n) (v n) i j * (x n).p i)
    (hr : ∀ n i, (∑ j, valueMatrix G.A G.Q G.reward (d n) (v n) i j * (y n).p j) ≤ 0) :
    (minpoly ℚ α).natDegree ≤ G.Q.rank ∧
    2 * (minpoly ℚ α).natDegree ≤ Fintype.card {z : I × J // 0 < G.Q z.1 z.2} ∧
    ∃ (r : I → Prop) (s : J → Prop),
      (minpoly ℚ α).natDegree ≤ Fintype.card (Subtype r) ∧
      (minpoly ℚ α).natDegree ≤ Fintype.card (Subtype s) ∧
      (∀ i : Subtype r, (∃ j : Subtype s, 0 < G.Q i j ∧ α < (G.reward i j:ℝ)) ∧
        (∃ j : Subtype s, 0 < G.Q i j ∧ (G.reward i j:ℝ) < α)) ∧
      (∀ j : Subtype s, (∃ i : Subtype r, 0 < G.Q i j ∧ α < (G.reward i j:ℝ)) ∧
        (∃ i : Subtype r, 0 < G.Q i j ∧ (G.reward i j:ℝ) < α)) := by
  have H := discount_limit G d v x y hd hd0 α hv hc hr
  exact ⟨limit_rank ha.ne_zero H,paid_bound ha H,paid_core ha H⟩

end Graviterra.Absorption.Weighted

