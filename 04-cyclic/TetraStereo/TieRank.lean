module
public import TetraStereo.Capacity
public import TetraStereo.Panels
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Graviterra · Dimension and completion of active word measurements

Michael J Reale, Ph.D. and ChatGPT Astra (AI)
-/

@[expose] public section
noncomputable section
namespace Graviterra.Ties
open Finset Module Capacity
variable {D : Type} [Fintype D]

def vector (p : D → ℕ) (j : D) := (p j : ℝ)

def dim (U : Set (D → ℕ)) : ℕ := finrank ℝ (Submodule.span ℝ (vector '' U))

def vanish (U : Set (D → ℕ)) : Submodule ℝ (D → ℝ) where
  carrier := {x | ∀ w ∈ U, eval x w = 0}
  zero_mem' := by intro p _;simp [eval]
  add_mem' := by
    intro x y a b p hp
    have hx := a p hp
    have hy := b p hp
    simp only [eval,Pi.add_apply,mul_add,sum_add_distrib] at *
    rw [hx,hy,add_zero]
  smul_mem' := by
    intro c x h p hp
    have e : eval (c • x) p = c * eval x p := by
      simp only [eval,Pi.smul_apply,smul_eq_mul,mul_sum]
      exact sum_congr rfl fun i _ => mul_left_comm _ _ _
    rw [e,h p hp,mul_zero]

lemma dimension (U : Set (D → ℕ)) : dim U + finrank ℝ (vanish U) = Fintype.card D := by
  classical
  let e := dotProductEquiv ℝ D
  let W := Submodule.span ℝ (vector '' U)
  have eq : (W.map e.toLinearMap).dualCoannihilator = vanish U := by
    unfold W
    rw [Submodule.map_span]
    apply SetLike.coe_injective
    rw [Submodule.coe_dualCoannihilator_span]
    ext x
    constructor
    · intro h p hp
      exact h _ ⟨_,⟨p,hp,rfl⟩,rfl⟩
    rintro (h : x ∈ vanish U) _ ⟨_,⟨p,hp,rfl⟩,rfl⟩
    exact h p hp
  have t := Subspace.finrank_add_finrank_dualCoannihilator_eq (W.map e.toLinearMap)
  rw [eq,e.finrank_map_eq,finrank_pi] at t
  exact t

lemma dim_mono {U V : Set (D → ℕ)} (h : U ⊆ V) : dim U ≤ dim V :=
  Submodule.finrank_mono (Submodule.span_mono (Set.image_mono h))

lemma dim_le (U : Finset (D → ℕ)) : dim (U : Set (D → ℕ)) ≤ U.card := by
  classical
  unfold dim
  rw [← coe_image]
  exact (finrank_span_le_card (R := ℝ) _).trans (by simpa using card_image_le (s := U) (f := vector))

lemma dim_bound (U : Set (D → ℕ)) : dim U ≤ Fintype.card D := by
  have := dimension U
  omega

lemma pick (U : Set (D → ℕ)) (V : Submodule ℝ (D → ℝ)) :
    ∃ S : Finset (D → ℕ), (S : Set (D → ℕ)) ⊆ U ∧
      S.card + finrank ℝ (V ⊓ vanish U : Submodule ℝ (D → ℝ)) ≤ finrank ℝ V ∧
      ∀ x ∈ V, (∀ w ∈ S, eval x w = 0) → x ∈ vanish U := by
  classical
  suffices ∀ n, ∀ E : Submodule ℝ (D → ℝ), finrank ℝ E ≤ n →
      ∃ S : Finset (D → ℕ), (S : Set (D → ℕ)) ⊆ U ∧
        S.card + finrank ℝ (E ⊓ vanish U : Submodule ℝ (D → ℝ)) ≤ finrank ℝ E ∧
        ∀ x ∈ E, (∀ w ∈ S, eval x w = 0) → x ∈ vanish U from this _ V le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro E hn
    by_cases h : E ≤ vanish U
    · exact ⟨∅,by simp,by simp only [card_empty,zero_add];exact Submodule.finrank_mono inf_le_left,fun _ e _ => h e⟩
    obtain ⟨x,hx,xn⟩ : ∃ x ∈ E, x ∉ vanish U := by
      by_contra! bad
      exact h (fun {x} hx => bad x hx)
    change ¬ ∀ w ∈ U, eval x w = 0 at xn
    push Not at xn
    obtain ⟨w,hw,ne⟩ := xn
    let F := E ⊓ vanish {w}
    have small : F < E := lt_of_le_not_ge inf_le_left (by
      intro e
      exact ne ((e hx).2 w (Set.mem_singleton w)))
    have lt := Submodule.finrank_lt_finrank_of_lt small
    obtain ⟨S,u,c,ok⟩ := ih _ (lt.trans_le hn) F le_rfl
    have eq : F ⊓ vanish U = E ⊓ vanish U := by
      have l : vanish U ≤ vanish {w} := by
        rintro y hy p (rfl : p = w)
        exact hy p hw
      unfold F
      rw [inf_assoc,inf_eq_right.mpr l]
    rw [eq] at c
    refine ⟨insert w S,?_,?_,?_⟩
    · rw [coe_insert]
      exact Set.insert_subset hw u
    · have := card_insert_le w S
      omega
    intro y hy g
    refine ok y ⟨hy,?_⟩ (fun p hp => g p (mem_insert_of_mem hp))
    rintro p (rfl : p = w)
    exact g p (mem_insert_self ..)

lemma basis_words (U : Set (D → ℕ)) :
    ∃ S : Finset (D → ℕ), (S : Set (D → ℕ)) ⊆ U ∧
      S.card ≤ dim U ∧ ∀ x, (∀ w ∈ S, eval x w = 0) → x ∈ vanish U := by
  obtain ⟨S,h,c,e⟩ := pick U ⊤
  rw [top_inf_eq,finrank_top,finrank_pi] at c
  exact ⟨S,h,by have := dimension U;omega,fun x => e x Submodule.mem_top⟩

#print axioms basis_words
end Graviterra.Ties
end
