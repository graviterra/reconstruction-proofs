module
public import TetraStereo.GameClassification
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Topology.Sequences

@[expose] public section
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
noncomputable section
open Module Matrix Finset Filter Topology

namespace Graviterra.Absorption
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J]

namespace Game
variable {G : Game I J} {α : ℝ}

def simplex (I : Type) [Fintype I] : Set (I → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

theorem compact_simplex : IsCompact (simplex I) := by
  apply (isCompact_Icc (a := (0 : I → ℝ)) (b := 1)).of_isClosed_subset
  · have h : IsClosed {x : I → ℝ | ∀ i, 0 ≤ x i} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    exact h.inter (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
  · intro x hx
    exact ⟨hx.1,fun i => (single_le_sum (fun j _ => hx.1 j) (mem_univ i)).trans hx.2.le⟩

private lemma quad (x y : ℝ) :
    max (x+y) 0 ^ 2 ≤ max x 0 ^ 2 + 2 * max x 0 * y + y^2 := by
  rcases le_total 0 x with h|h
  · rw [max_eq_left h]
    rcases le_total 0 (x+y) with e|e
    · rw [max_eq_left e];exact le_of_eq (by ring)
    · rw [max_eq_right e]; nlinarith [sq_nonneg (x+y)]
  · rw [max_eq_right h]
    rcases le_total 0 (x+y) with e|e
    · rw [max_eq_left e]; nlinarith [mul_nonpos_of_nonpos_of_nonneg h (show 0 ≤ y by linarith)]
    · rw [max_eq_right e]; nlinarith

variable (A : I → J → ℝ)
private def cost (y : J → ℝ) (i : I) := ∑ j, y j * A i j
private def energy (y : J → ℝ) := ∑ i, max (cost A y i) 0 ^ 2

private lemma first_order (y : J → ℝ) (hy : y ∈ simplex J)
    (hmin : IsMinOn (energy A) (simplex J) y) (k : J) :
    energy A y ≤ ∑ i, max (cost A y i) 0 * A i k := by
  let D i := A i k - cost A y i
  let C := ∑ i, D i ^ 2
  let B := ∑ i, max (cost A y i) 0 * D i
  have est (t : ℝ) (ht : 0 < t) (ht' : t < 1) : 0 ≤ 2*B + t*C := by
    let z j := (1-t)*y j + if j = k then t else 0
    have hz : z ∈ simplex J := by
      constructor
      · intro j
        exact add_nonneg (mul_nonneg (by linarith) (hy.1 j)) (by split <;> linarith)
      · simp [z,sum_add_distrib,← mul_sum,hy.2]
    have eq (i) : cost A z i = cost A y i + t * D i := by
      simp [z,D,cost,add_mul,mul_assoc,sum_add_distrib,← mul_sum,ite_mul];ring
    have hu : energy A z ≤ energy A y + (2*t)*B + t^2*C := by
      simp only [energy,B,C,eq,mul_sum,← sum_add_distrib]
      refine sum_le_sum fun i _ => (quad _ _).trans ?_
      exact le_of_eq (by ring)
    have hs := (hmin hz).trans hu
    exact nonneg_of_mul_nonneg_left (show 0 ≤ (2*B+t*C)*t by nlinarith) ht
  have hb : 0 ≤ B := by
    by_contra! hn
    have h : ∀ᶠ t : ℝ in 𝓝[>] 0, 2*B+t*C < 0 := by
      have u : ContinuousAt (fun t : ℝ => 2*B+t*C) 0 := by fun_prop
      exact (u.eventually (gt_mem_nhds (by simp;linarith))).filter_mono nhdsWithin_le_nhds
    have h1 : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    have h2 : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
    obtain ⟨t,he,ht,ht'⟩ := (h.and (h1.and h2)).exists
    exact he.not_ge (est t ht ht')
  have e (i : I) : max (cost A y i) 0 * D i =
      max (cost A y i) 0 * A i k - max (cost A y i) 0 ^ 2 := by
    unfold D
    rcases le_total 0 (cost A y i) with h|h
    · rw [max_eq_left h];ring
    · rw [max_eq_right h];ring
  simpa only [B,e,sum_sub_distrib,sub_nonneg,energy] using hb

/-- A constructive finite-dimensional separation argument via squared losses. -/
theorem alternative [Nonempty J] :
    (∃ x : Mix I, ∀ j, 0 < ∑ i, x.p i * A i j) ∨
    (∃ y : Mix J, ∀ i, (∑ j, y.p j * A i j) ≤ 0) := by
  let k := Classical.arbitrary J
  have ne : (simplex J).Nonempty :=
    ⟨fun j => if j=k then 1 else 0,fun _ => by dsimp; split <;> norm_num,by simp⟩
  have hc : Continuous (energy A) := by unfold energy cost; fun_prop
  obtain ⟨y,hy,hmin⟩ := compact_simplex.exists_isMinOn ne hc.continuousOn
  by_cases h : ∀ i, cost A y i ≤ 0
  · exact Or.inr ⟨⟨y,hy.1,hy.2⟩,h⟩
  push Not at h
  obtain ⟨k,hk⟩ := h
  let x i := max (cost A y i) 0
  have pos : 0 < x k := hk.trans_le (le_max_left _ _)
  have hp : 0 < ∑ i, x i := sum_pos' (fun i _ => le_max_right _ _) ⟨k,mem_univ _,pos⟩
  have he : 0 < energy A y := sum_pos' (fun i _ => sq_nonneg _) ⟨k,mem_univ _,pow_pos pos _⟩
  left
  refine ⟨⟨fun i => x i / ∑ l, x l,fun i => div_nonneg (le_max_right _ _) hp.le,?_⟩,fun j => ?_⟩
  · simp only [div_eq_mul_inv,← sum_mul,mul_inv_cancel₀ hp.ne']
  · simp only [div_mul_eq_mul_div,← sum_div]
    exact div_pos (he.trans_le (first_order A y hy hmin j)) hp

end Game
end Graviterra.Absorption

