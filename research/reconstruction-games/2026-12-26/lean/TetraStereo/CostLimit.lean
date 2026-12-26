module
public import TetraStereo.CostClone

/-! # Graviterra · An exact least-budget limit from the two certificates

Michael J Reale, Ph.D. and ChatGPT Astra (AI).
-/
@[expose] public noncomputable section
open Finset Matrix Filter Topology
open scoped Classical
namespace Graviterra.Cost
open Graviterra.Capped

variable {I : Type} [Fintype I] {P N : I → Set I} {r c : ℝ} {h : ℕ}

def budget (P N : I → Set I) (t : ℝ) (k : ℕ) :=
  Feasible Set.univ (rowGap P N t) (fun _ => 1) k

theorem budget.mono {t u : ℝ} {k l : ℕ} (H : budget P N t k)
    (le : u ≤ t) (kl : k ≤ l) : budget P N u l := by
  obtain ⟨z,hz,w⟩ := H
  refine ⟨z,hz.trans kl,fun i hi => (w i hi).trans (sum_le_sum fun j _ => ?_)⟩
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  unfold rowGap
  split_ifs <;> linarith

theorem Dual.bound (H : Dual (signed P N r) h c) {a : ℝ} (hp : 0 < a) (ha : a < c) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ k, budget P N (r-δ) k → a ≤ δ^h*(k:ℝ) := by
  filter_upwards [H a hp ha,self_mem_nhdsWithin] with δ ⟨x,hx,sx,hcol⟩ hd
  have hp' : 0 < δ := hd
  rintro k ⟨z,sz,hz⟩
  have lower := sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_left (hz i trivial) (hx i)
  have upper := sum_le_sum (s := univ) fun j _ =>
    mul_le_mul_of_nonneg_right (hcol j) (Nat.cast_nonneg (α:=ℝ) (z j))
  simp only [mul_one,sx,mul_sum] at lower
  simp only [signed,vecMul,dotProduct,of_apply,sum_mul,←mul_sum,←Nat.cast_sum] at upper
  have size : (↑(∑ j,z j):ℝ) ≤ k := by exact_mod_cast sz
  rw [sum_comm] at lower
  apply le_trans lower
  apply le_trans _ (upper.trans <| mul_le_mul_of_nonneg_left size (pow_pos hp' _).le)
  exact le_of_eq (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)

theorem Primal.bound (H : Primal (signed P N r) h c) {a : ℝ} (ha : c < a) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∃ k, budget P N (r-δ) k ∧ δ^h*(k:ℝ) ≤ a := by
  filter_upwards [H 1 a one_pos (by simpa using ha)] with δ ⟨z,hz,sz⟩
  refine ⟨∑ i,z i,⟨z,le_rfl,fun i _ => ?_⟩,by rwa [Nat.cast_sum]⟩
  simpa [mulVec,dotProduct,signed,mul_comm] using hz i

theorem threshold (d : Dual (signed P N r) h c) (u : Primal (signed P N r) h c)
    (hc : 0 < c) (hh : 0 < h) (t : ℝ) : (∃ k, budget P N t k) ↔ t < r := by
  constructor
  · rintro ⟨k,hk⟩
    by_contra! le
    have small : ∀ᶠ δ in 𝓝[>] (0:ℝ), δ^h*k < c/2 := by
      apply Eventually.filter_mono nhdsWithin_le_nhds
      exact (by fun_prop : ContinuousAt (fun δ : ℝ => δ^h*k) 0).eventually_lt continuousAt_const
        (by simpa [zero_pow hh.ne'] using half_pos hc)
    obtain ⟨δ,h₁,h₂,h₃⟩ :=
      (small.and ((Dual.bound d (half_pos hc) (half_lt_self hc)).and self_mem_nhdsWithin)).exists
    exact h₁.not_ge (h₂ k (hk.mono ((sub_le_self _ (le_of_lt h₃)).trans le) le_rfl))
  · intro lt
    obtain ⟨δ,⟨k,hk,_⟩,_,hd⟩ := ((Primal.bound u (lt_add_one c)).and
      (Ioo_mem_nhdsGT (sub_pos.mpr lt))).exists
    exact ⟨k,hk.mono (by linarith) le_rfl⟩

/-- The least cost is defined for all positive gaps. Its values at
other parameters are arbitrary and do not influence the right limit. -/
theorem limit (d : Dual (signed P N r) h c) (u : Primal (signed P N r) h c)
    (hc : 0 < c) (hh : 0 < h) :
    ∃ W : ℝ → ℕ, (∀ δ : ℝ, 0 < δ → ∀ k, budget P N (r-δ) k ↔ W δ ≤ k) ∧
      Tendsto (fun δ => δ^h*(W δ:ℝ)) (𝓝[>] (0:ℝ)) (𝓝 c) := by
  have ex (δ : ℝ) (hd : 0 < δ) := (threshold d u hc hh _).mpr (sub_lt_self r hd)
  let W (δ : ℝ) := if hd : 0 < δ then Nat.find (ex δ hd) else 0
  have exact' (δ : ℝ) (hd : 0 < δ) (k) : budget P N (r-δ) k ↔ W δ ≤ k := by
    rw [show W δ = _ from dite_eq_left hd]
    exact ⟨fun ok => Nat.find_min' (ex δ hd) ok, fun le => (Nat.find_spec (ex δ hd)).mono le_rfl le⟩
  refine ⟨W,exact',tendsto_order.2 ⟨?_,?_⟩⟩
  · intro b hb
    obtain ⟨a,ha,ha'⟩ := exists_between (max_lt hc hb)
    filter_upwards [Dual.bound d (lt_of_le_of_lt (le_max_left _ _) ha) ha',
      self_mem_nhdsWithin] with δ hl hd
    exact ((le_max_right _ _).trans_lt ha).trans_le (hl (W δ) ((exact' δ hd _).mpr le_rfl))
  · intro b hb
    obtain ⟨a,ha,ha'⟩ := exists_between hb
    filter_upwards [Primal.bound u ha,self_mem_nhdsWithin] with δ ⟨k,hk,hl⟩ hd
    have le := (exact' δ hd k).mp hk
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr le)
      (pow_nonneg (le_of_lt hd) _)) (hl.trans_lt ha')

end Graviterra.Cost
