module
public import TetraStereo.AsymptoticDown
public import TetraStereo.AsymptoticLocal
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
@[expose] public noncomputable section
open Finset Filter Topology
open scoped Classical IntermediateField
namespace Graviterra.Capped.Peel
variable {I J : Type} [Fintype J] {P N : J → Set I}
variable {S B : Set I} {r t : ℝ} {x : J → ℝ}

open Transfer
variable {y : J → ℝ} {n M : ℕ} {i : I} {τ : ℝ}


variable {A : I → J → ℝ} {b : I → ℝ} {v : J → ℝ}
variable [Fintype I]

theorem down_iff : b ∈ closure (Down A n) ↔
    ∀ ε : ℝ, 0 < ε → ∃ z, Domain n z ∧ ∀ i, b i ≤ evalR A z i + ε := by
  constructor
  · intro h ε e
    obtain ⟨u,⟨z,hz,lo⟩,d⟩ := Metric.mem_closure_iff.mp h _ e
    refine ⟨z,hz,fun i => ?_⟩
    have l := (dist_pi_lt_iff e).mp d i
    rw [Real.dist_eq] at l
    linarith [lo i,(abs_lt.mp l).2]
  intro h
  apply Metric.mem_closure_iff.mpr
  intro ε e
  obtain ⟨z,hz,w⟩ := h _ (half_pos e)
  refine ⟨fun i => b i-ε/2,⟨z,hz,fun i => by linarith [w i]⟩,
    (dist_pi_lt_iff e).mpr fun i => ?_⟩
  rw [Real.dist_eq,sub_sub_cancel,abs_of_pos (half_pos e)]
  exact half_lt_self e

def whole (P N : J → Set I) (r : ℝ) (S : Set I) (i : I) (j : J) :=
  if i ∈ S \ rest P N r S ∧ untouched P N r S j then rowGap P N r i j else 0

def demand (P N : J → Set I) (r : ℝ) (S : Set I) (n : ℕ) (y v : J → ℝ) (i : I) :=
  if i ∈ S \ rest P N r S then need n - evalR (drain P N) y i - score P N r v i else 0

omit [Fintype I] in
theorem on_whole (hi : i ∈ S \ rest P N r S) :
    evalR (whole P N r S) x i = score P N r (own P N r S x) i := by
  rw [eval_flip]
  refine sum_congr rfl fun j _ => ?_
  simp [whole,hi.1,hi.2,own,ite_mul,mul_ite]

omit [Fintype I] in
theorem demand_eq (hi : i ∈ chargedSet P N r S) :
    demand P N r S n y v i = shortfall P N r S n y v i := by
  have hi' : i ∈ S \ rest P N r S := ⟨hi.1.1,fun e => e.2 hi⟩
  rw [demand,shortfall,ite_eq_left hi',ite_eq_left hi]

theorem forget_free (ha : IsAlgebraic ℚ r)
    (h : demand P N r S n y v ∈ closure (Down (whole P N r S) n)) :
    ∃ M, Correct (block P N r S) M n (shortfall P N r S n y v) := by
  apply correction_of_closure block_inert ha (block_mem P N r S)
  rw [down_iff] at h ⊢
  intro ε e
  obtain ⟨z,hz,win⟩ := h ε e
  refine ⟨z,hz,fun i => ?_⟩
  by_cases hi : i ∈ chargedSet P N r S
  · have l := win i
    rw [demand_eq hi,on_whole ⟨hi.1.1,fun g => g.2 hi⟩] at l
    rwa [block_score z hi]
  rw [shortfall,ite_eq_right hi,off_score _ hi,zero_add];exact e.le


end Graviterra.Capped.Peel
