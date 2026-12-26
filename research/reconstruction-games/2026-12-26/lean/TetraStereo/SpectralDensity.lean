module
public import TetraStereo.SpectralGraph

/-! # Graviterra. At the extremal threshold, erasures form a partial permutation.
The argument requires only a subeigenvector, so it works for complex eigenvalues. -/
@[expose] public section
noncomputable section
namespace Graviterra.Spectral
open Finset

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {E : I → Finset I} {z : ℂ} {v : I → ℂ} {n : ℕ} {t : ℝ} {y : I → ℝ}

structure SubEigen (E : I → Finset I) (t : ℝ) (y : I → ℝ) : Prop where
  nn (i : I) : 0 ≤ y i
  total : (∑ i, y i) = 1
  le (i : I) : y i ≤ t*(1 - ∑ j ∈ E i, y j)
theorem Eigen.sub (h : Eigen E z v) (ht : 0 < t) (hz : 1 ≤ t*‖z‖) :
    ∃ y : I → ℝ, SubEigen E t y := by
  have hs : 0 < ∑ i, ‖v i‖ := by
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.mp h.ne
    exact sum_pos' (fun j _ => norm_nonneg _) ⟨i,mem_univ _,norm_pos_iff.mpr hi⟩
  refine ⟨fun i => ‖v i‖ / ∑ j, ‖v j‖, fun i => by positivity, ?_, ?_⟩
  · rw [← sum_div]; exact div_self hs.ne'
  · intro i
    have hq : ‖z‖*‖v i‖ ≤ (∑ j, ‖v j‖) - ∑ j ∈ E i, ‖v j‖ := by
      rw [← norm_mul, h.eq, ← sum_sdiff_eq_sub (subset_univ _),
        ← sum_sdiff_eq_sub (subset_univ _)]
      exact norm_sum_le _ _
    rw [←sum_div, ← div_self hs.ne', ←sub_div, ←mul_div_assoc, div_le_div_iff_of_pos_right hs]
    nlinarith [mul_le_mul_of_nonneg_left hq ht.le,
      mul_le_mul_of_nonneg_right hz (norm_nonneg (v i))]

omit [DecidableEq I] in
theorem SubEigen.upper (h : SubEigen E t y) (ht : 0 < t) (i : I) : y i ≤ t :=
  (h.le i).trans (mul_le_of_le_one_right ht.le <| sub_le_self _ <|
    sum_nonneg fun j _ => h.nn j)

theorem SubEigen.lower (h : SubEigen E t y) (ht : 0 < t)
    (hc : Fintype.card I = n+1) (i : I) : 1 - n*t ≤ y i := by
  have hs : (∑ j ∈ univ.erase i, y j) ≤ ∑ _j ∈ univ.erase i, t :=
    sum_le_sum fun j _ => h.upper ht j
  rw [sum_erase_eq_sub (mem_univ _), h.total,sum_const,nsmul_eq_mul,card_erase_of_mem
    (mem_univ _),card_univ,hc,Nat.add_sub_cancel] at hs
  linarith

def slack (E : I → Finset I) (t : ℝ) (y : I → ℝ) (i : I) :=
  1 - (∑ j ∈ E i, y j) - y i / t

omit [DecidableEq I] in
theorem SubEigen.slack_nonneg (h : SubEigen E t y) (ht : 0 < t) (i : I) : 0 ≤ slack E t y i :=
  sub_nonneg.mpr ((div_le_iff₀ ht).mpr <| by rw [mul_comm]; exact h.le i)

omit [DecidableEq I] in
theorem slack_cost (g : Endpoint n (n+1) t) (h : SubEigen E t y)
    (hc : Fintype.card I = n+1) :
    (∑ i, slack E t y i) + cost E y = 1 - mass t (n+1) := by
  have he := g.eq
  unfold balance at he
  have hi : 1/t = n + mass t (n+1) := (div_eq_iff g.pos.ne').mpr (by linarith)
  simp only [slack,cost,sum_sub_distrib,sum_const, card_univ, hc, Nat.cast_succ, nsmul_eq_mul,
    ←sum_div, h.total,hi]
  ring

theorem Endpoint.half (g : Endpoint n (n+1) t) : 2*t < 1 := by
  have hn : (2:ℝ) ≤ n := by exact_mod_cast g.size.1
  exact (mul_le_mul_of_nonneg_right hn g.pos.le).trans_lt g.below

theorem threshold (g : Endpoint n (n+1) t) :
    t^2 < 2*(1-n*t) ∧ (n=2 → t^2 < 1-2*t ∨ t-mass t (n+1) < 1-2*t) := by
  have he := g.eq
  unfold balance at he
  have hp := g.pos
  have hq := g.half
  have hm := (mass_strict hp g.small (show 2 ≤ n+1 by have := g.size.1; omega)).1
  constructor
  · nlinarith [mul_lt_mul_of_pos_right hq (sq_pos_of_pos hp), mul_le_mul_of_nonneg_left hm hp.le]
  · rintro rfl
    right
    have ht : t < 13/30 := by
      have hn : balance 2 3 (13/30) < 0 := by norm_num [balance,mass,geom]
      by_contra! h'
      obtain h' | h' := h'.eq_or_lt
      · rw [h', g.eq] at hn; linarith
      exact hn.not_ge (balance_pos g (by norm_num) h').le
    norm_num at he
    apply lt_of_mul_lt_mul_left _ hp.le
    nlinarith [sq_nonneg t]

theorem sub_edges (g : Endpoint n (n+1) t) (h : SubEigen E t y)
    (hc : Fintype.card I = n+1)
    (ha : n ≤ (active E).card) (hr : n ≤ (rows E).card) :
    (active E).card = n ∧ edges E ≤ n := by
  have hp := g.pos
  have hq := g.half
  have hn := g.size.1
  have hd := sub_pos.mpr g.below
  have hm := (mass_strict hp g.small (show 2 ≤ n+1 by omega)).1
  have hm' : 0 < mass t (n+1) := by nlinarith
  have hs := slack_cost g h hc
  have hnn : 0 ≤ ∑ i, slack E t y i := sum_nonneg fun i _ => h.slack_nonneg hp i
  have hu : active E ≠ univ := by
    intro hu
    have h' := cost_lower E y (d:=0) h.nn
    rw [hu,h.total] at h'
    linarith
  obtain ⟨i, hi⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,hu⟩)
  have hsub : active E ⊆ univ.erase i := subset_erase.mpr ⟨subset_univ _,hi.2⟩
  have hcard : (univ.erase i).card = n := by rw [card_erase_of_mem hi.1,card_univ,hc]; omega
  have ha' : active E = univ.erase i := eq_of_subset_of_card_le hsub (hcard ▸ ha)
  rw [←ha'] at hcard
  refine ⟨hcard,?_⟩
  have hb (d : ℝ) (hy : ∀ j, d ≤ y j) :
      (∑ i, slack E t y i) + ((edges E:ℝ) - n)*d ≤ t - mass t (n+1) := by
    have H := cost_lower E y hy
    rw [hcard,ha',sum_erase_eq_sub hi.1, h.total] at H
    linarith [h.upper hp i]
  have he := hb _ (h.lower hp hc)
  have hbound : edges E ≤ n+1 := by
    by_contra! hh
    have hh' : (2:ℝ) ≤ (edges E:ℝ) - n := by
      rw [le_sub_iff_add_le]; exact_mod_cast (show 2+n ≤ edges E by omega)
    linarith [(threshold g).1, mul_le_mul_of_nonneg_right hh' hd.le]
  by_contra! hbad
  have heq : edges E = n+1 := by omega
  rw [heq,Nat.cast_succ, add_sub_cancel_left,one_mul] at he
  by_cases h2 : n=2
  · have h2' : (n:ℝ) = 2 := by exact_mod_cast h2
    rw [h2'] at he
    rcases (threshold g).2 h2 with hh|hh <;> linarith
  have h3 : (3:ℝ) ≤ n := by exact_mod_cast (show 3 ≤ n by omega)
  have ht3 := (mul_le_mul_of_nonneg_right h3 hp.le).trans_lt g.below
  have hlo (k : I) : t*(1-2*t-(∑ j, slack E t y j)) ≤ y k := by
    have hk : (∑ j ∈ E k, y j) ≤ 2*t := by
      have h' := sum_le_sum (s := E k) (fun j _ => h.upper hp j)
      rw [sum_const,nsmul_eq_mul] at h'
      exact h'.trans (mul_le_mul_of_nonneg_right
        (by exact_mod_cast (show (E k).card ≤ 2 by have := row_bound k E; omega)) hp.le)
    have hx := single_le_sum (f:=slack E t y) (fun i _ => h.slack_nonneg hp i) (mem_univ k)
    unfold slack at hx
    rw [mul_comm, ←le_div_iff₀ hp]
    unfold slack
    linarith
  have H := hb _ hlo
  rw [heq,Nat.cast_succ,add_sub_cancel_left,one_mul] at H
  nlinarith [mul_lt_mul_of_pos_left ht3 hp, mul_le_of_le_one_left hnn g.small.le]

end Graviterra.Spectral
