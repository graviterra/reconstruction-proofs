module
public import TetraStereo.AsymptoticPoly
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
@[expose] public noncomputable section
open Finset Filter Topology
open scoped Classical IntermediateField
namespace Graviterra.Eliminate
variable {I J : Type} [Fintype I] [Fintype J]


theorem certificate (A : J → I → ℝ) (b : I → ℝ) (h : ¬ possible A b) :
    ∃ u : I → ℝ, (∀ i, 0 ≤ u i) ∧ 0 < u ⬝ᵥ b ∧ ∀ j, u ⬝ᵥ A j ≤ 0 := by
  obtain ⟨F,_,H⟩ := project_all (K:=⊤) A (fun _ _ => trivial)
  rw [H] at h
  push Not at h
  obtain ⟨u,hu,hb⟩ := h
  refine ⟨u,?_,hb,?_⟩
  · intro i
    let f (k : I) : ℝ := if k = i then -1 else 0
    have ok : possible A f := by
      exact ⟨0,fun _ => le_rfl,fun k => by simp [f];split <;> norm_num⟩
    simpa [dotProduct,f,mul_ite] using (H _).mp ok u hu
  · intro j
    apply (H _).mp _ u hu
    exact ⟨fun k => if k = j then 1 else 0,fun _ => by dsimp;split <;> norm_num,
      fun i => by simp [ite_mul]⟩

/-- Homogeneous Farkas certificate for a functional nonpositive on the cone. -/
theorem dual (A : J → I → ℝ) (t : J → ℝ)
    (h : ∀ x : J → ℝ, (∀ j, 0 ≤ x j) → (∀ i, 0 ≤ ∑ j, x j * A j i) →
      (∑ j, x j * t j) ≤ 0) :
    ∃ u : I → ℝ, (∀ i, 0 ≤ u i) ∧ ∀ j, (∑ i, u i * A j i) ≤ -t j := by
  let M (j : J) : Option I → ℝ := fun i => i.elim (t j) (A j)
  let b (i : Option I) : ℝ := i.elim 1 (fun _ => 0)
  have bad : ¬ possible M b := by
    rintro ⟨x,hx,hit⟩
    have lt := h x hx (fun i => hit (some i))
    exact one_pos.not_ge (le_trans (show (1:ℝ) ≤ ∑ j, x j * t j from hit none) lt)
  obtain ⟨v,hv,hp,hm⟩ := certificate M b bad
  have pos : 0 < v none := by simpa [dotProduct,Fintype.sum_option,b] using hp
  refine ⟨fun i => v (some i)/v none,fun _ => div_nonneg (hv _) pos.le,fun j => ?_⟩
  rw [← mul_le_mul_iff_left₀ pos,sum_mul]
  have e (i) : v (some i)/v none * A j i * v none = v (some i)*A j i := by field_simp
  simp only [e]
  have l := hm j
  simp only [dotProduct,Fintype.sum_option,M,Option.elim_none,Option.elim_some] at l
  linarith

/-- A positive multiplier which annihilates precisely those columns
participating in the nonnegative kernel. -/
theorem strict_dual (A : J → I → ℝ)
    (h : ∀ x : J → ℝ, (∀ j, 0 ≤ x j) → (∀ i, 0 ≤ ∑ j, x j * A j i) →
       ∀ i, (∑ j, x j * A j i) ≤ 0) :
    let live (j) := ∃ x : J → ℝ, (∀ k, 0 ≤ x k) ∧
      (∀ i, 0 ≤ ∑ k, x k * A k i) ∧ 0 < x j
    ∃ p : I → ℝ, (∀ i, 1 ≤ p i) ∧ ∀ j, (live j → (∑ i, p i * A j i) = 0) ∧
       (¬live j → (∑ i, p i * A j i) ≤ -1) := by
  intro live
  let t j := (∑ i, A j i) + if live j then 0 else 1
  have ok (x : J → ℝ) (hx : ∀ j, 0 ≤ x j) (hw : ∀ i, 0 ≤ ∑ j, x j * A j i) :
      (∑ j, x j * t j) ≤ 0 := by
    have off (j) : x j * (if live j then 0 else (1:ℝ)) = 0 := by
      rcases (hx j).eq_or_lt with e|e
      · simp [← e]
      · simp [show live j from ⟨x,hx,hw,e⟩]
    simp only [t,mul_add,off,add_zero,mul_sum]
    rw [sum_comm]
    exact sum_nonpos fun i _ => h x hx hw i
  obtain ⟨v,hv,ht⟩ := dual A t ok
  let p i := v i + 1
  have le (j) : (∑ i, p i * A j i) ≤ -(if live j then (0:ℝ) else 1) := by
    have e := ht j
    simp only [p,add_mul,one_mul,sum_add_distrib]
    unfold t at e;linarith
  have nn (i) : 1 ≤ p i := le_add_of_nonneg_left (hv i)
  have neg (j) : (∑ i, p i * A j i) ≤ 0 := (le j).trans (by split <;> norm_num)
  refine ⟨p,nn,fun j => ⟨?_,fun hj => by simpa [hj] using le j⟩⟩
  rintro ⟨x,hx,hw,hj⟩
  refine le_antisymm (neg j) ?_
  by_contra! hn
  have lt : (∑ k, x k * ∑ i, p i * A k i) < 0 :=
    sum_neg' (fun k _ => mul_nonpos_of_nonneg_of_nonpos (hx k) (neg k))
      ⟨j,mem_univ _,mul_neg_of_pos_of_neg hj hn⟩
  simp only [mul_sum] at lt
  rw [sum_comm] at lt
  simp only [mul_left_comm (x _) (p _),←mul_sum] at lt
  exact lt.not_ge (sum_nonneg fun i _ => mul_nonneg (zero_le_one.trans (nn i)) (hw i))

end Graviterra.Eliminate
