module
public import TetraStereo.SpectralPisot

/-! # Graviterra. Endpoint extremizers and their strictly positive eigenvectors. -/
@[expose] public section
noncomputable section
namespace Graviterra.Spectral
open Finset

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {E : I → Finset I} {n l : ℕ} {t : ℝ}

def weight (l : ℕ) (t : ℝ) (i : ℕ) := if i < l then mass t (i+1) else t/(1+t)

theorem Endpoint.weight_pos (g : Endpoint n l t) (i : ℕ) : 0 < weight l t i := by
  have ht := g.pos
  unfold weight
  split
  · rw [mass_step]
    exact mul_pos ht (sub_pos.mpr ((mass_bounds ht g.small _).2.trans_lt g.small))
  · positivity

theorem Endpoint.weight_sum (g : Endpoint n l t) :
    (∑ i ∈ range (n+1), weight l t i) = 1 := by
  have hsum : (∑ i ∈ range l, weight l t i) = t*triangle (-t) l := by
    rw [←mass_sum]
    exact sum_congr rfl fun i hi => by simp [weight,mem_range.mp hi]
  have he := g.eq
  have ht := g.pos
  obtain hl|hl := g.size.2
  · subst l
    rw [hsum]
    rw [balance_path] at he
    linarith [(mul_eq_zero.mp he).resolve_left (by linarith : 1+t ≠ 0)]
  · subst l
    rw [sum_range_succ,hsum,weight,ite_eq_right (lt_irrefl n)]
    rw [balance_loop] at he
    field_simp
    linarith

structure Law (E : I → Finset I) (t : ℝ) (y : I → ℝ) : Prop where
  pos (i : I) : 0 < y i
  total : (∑ i, y i) = 1
  eq (i : I) : y i = t*(1-∑ j ∈ E i, y j)

omit [DecidableEq I] in
theorem Shape.law (h : Shape E n l) (g : Endpoint n l t) :
    ∃ y : I → ℝ, Law E t y := by
  obtain ⟨p,hp⟩ := h
  let y (i : I) := weight l t (p i).val
  refine ⟨y,fun i => g.weight_pos _,?_,?_⟩
  · rw [show (∑ i, y i) = ∑ i : Fin (n+1), weight l t i from
      p.sum_comp (fun i => weight l t i),Fin.sum_univ_eq_sum_range]
    exact g.weight_sum
  · intro i
    by_cases hi : (p i).val < l
    · by_cases h0 : (p i).val = 0
      · have he : E i = ∅ := by ext j; simp [hp,h0,show 0 < l by omega]; omega
        simp [he,y,weight,h0,show 0 < l by omega,mass_step]
      let k : Fin (n+1) := ⟨(p i).val-1,by omega⟩
      let j := p.symm k
      have hj : (p j).val = (p i).val-1 := by simp [j,k]
      have he : E i = {j} := by
        ext b
        simp only [hp,hi,not_le.mpr hi,or_false,true_and,false_and,mem_singleton,←p.injective.eq_iff,←Fin.val_inj]
        omega
      have hj' : (p j).val < l := by omega
      rw [he,sum_singleton]
      simp only [y,weight,ite_eq_left hi,ite_eq_left hj',mass_step t (p i).val,
        show (p j).val+1=(p i).val by omega]
    · have he : E i = {i} := by ext j; simp [hp,hi,le_of_not_gt hi]
      rw [he,sum_singleton]
      simp only [y,weight,ite_eq_right hi]
      have := g.pos
      field_simp
      ring

omit [DecidableEq I] in
theorem Law.eigen (y : I → ℝ) (h : Law E t y) (ht : 0 < t) :
    Eigen E (t⁻¹:ℝ) (fun i => y i) := by
  constructor
  · intro he
    have hy : ∀ i, y i = 0 := fun i => Complex.ofReal_eq_zero.mp (congrFun he i)
    have hs := h.total
    simp [hy] at hs
  · intro i
    have e : t⁻¹ * y i = (∑ j, y j) - ∑ j ∈ E i, y j := by
      rw [h.total, h.eq i, inv_mul_cancel_left₀ ht.ne']
    simpa using congrArg Complex.ofReal e

omit [Fintype I] [DecidableEq I] in
theorem Shape.no_loop (h : Shape E n l) (hs : Size n l) (hne : ∀ i, i ∉ E i) :
    l = n+1 := by
  rcases hs.2 with hl|hl
  · exact hl
  obtain ⟨p,hp⟩ := h
  let a := p.symm (Fin.last n)
  have ha : (p a).val = n := by simp [a]
  exact False.elim (hne a ((hp a a).mpr (Or.inr ⟨by omega,rfl⟩)))

def canonical (n l : ℕ) (i : Fin (n+1)) : Finset (Fin (n+1)) :=
  univ.filter fun j => (i.val < l ∧ j.val+1=i.val) ∨ (l ≤ i.val ∧ j=i)

theorem canonical_shape (n l : ℕ) : Shape (canonical n l) n l :=
  ⟨Equiv.refl _,by intro i j; simp [canonical]⟩

theorem canonical_diagonal (n : ℕ) (i : Fin (n+1)) : i ∉ canonical n (n+1) i := by
  simp [canonical]; omega

end Graviterra.Spectral
