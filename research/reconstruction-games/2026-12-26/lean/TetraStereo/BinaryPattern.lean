module
public import TetraStereo.GameUniform
public import TetraStereo.SpectralBinary
public import Mathlib.Tactic.Abel
public import TetraStereo.PencilSpec
public import Mathlib.Data.ZMod.Basic
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
@[expose] public noncomputable section
open Module Matrix Finset
open scoped Classical IntermediateField
namespace Graviterra.Absorption.Binary
open Game

variable {n p : ℕ}

abbrev Word (n p : ℕ) := Fin n → Fin n → Finset (ZMod p)
abbrev Shift (n p : ℕ) := Fin n → Fin n → ZMod p
abbrev Move (n p : ℕ) := Fin n × ZMod p

def Cross (P N : Word n p) :=
  ∀ i j i' j' (s : ZMod p), (i,j) ≠ (i',j') ∨ s ≠ 0 → ∃ u, u ∈ P i j ∧ u+s ∈ N i' j'

def code (P N : Word n p) (s : Shift n p) : Game (Move n p) (Move n p) where
  loop a b := a.2+b.2+s a.1 b.1 ∉ P a.1 b.1 ∧ a.2+b.2+s a.1 b.1 ∉ N a.1 b.1
  reward a b := if a.2+b.2+s a.1 b.1 ∈ P a.1 b.1 then 1 else 0

def symb (P N : Word n p) (α : ℝ) (i j : Fin n) (k : ZMod p) : ℝ :=
  (if k ∈ P i j then 1-α else 0) - (if k ∈ N i j then α else 0)

variable {P N : Word n p} {α : ℝ}
theorem entry (dis : ∀ i j, Disjoint (P i j) (N i j)) (s : Shift n p) (a b : Move n p) :
    (code P N s).gap α a b = symb P N α a.1 b.1 (a.2+b.2+s a.1 b.1) := by
  by_cases h : a.2+b.2+s a.1 b.1 ∈ P a.1 b.1
  · simp [code,gap,symb,h,Finset.disjoint_left.mp (dis _ _) h]
  by_cases t : a.2+b.2+s a.1 b.1 ∈ N a.1 b.1 <;> simp [code,gap,symb,h,t]

def Distinguishes {I J : Type} (G : Game I J) :=
  ∀ b b' : J, b ≠ b' → ∃ a, (¬G.loop a b) ∧ G.reward a b = 1 ∧
    (¬G.loop a b') ∧ G.reward a b' = 0

theorem separated [NeZero n] (dis : ∀ i j, Disjoint (P i j) (N i j))
    (h : Cross P N) (s : Shift n p) : Distinguishes (code P N s) := by
  rintro ⟨j,l⟩ ⟨j',l'⟩ he
  obtain ⟨u,hu,hv⟩ := h 0 j 0 j' ((l'+s 0 j')-(l+s 0 j)) (by
    by_cases hh : j = j'
    · subst j'
      exact Or.inr (sub_ne_zero.mpr (fun eq => he (by rw [add_right_cancel eq])))
    · exact Or.inl (by simp [hh]))
  refine ⟨(0,u-(l+s 0 j)),?_⟩
  have w : u-(l+s 0 j)+l+s 0 j = u := by abel
  have v : u-(l+s 0 j)+l'+s 0 j' = u+((l'+s 0 j')-(l+s 0 j)) := by abel
  simp [code,w,v,hu,hv,Finset.disjoint_right.mp (dis _ _) hv]

def flip {β : Type} (s : Fin n → Fin n → β) (i j : Fin n) := s j i

theorem swapped (h : Cross P N) : Cross (flip P) (flip N) := by
  intro i j i' j' s hs
  exact h j i j' i' s (hs.imp_left fun hn he => hn (congrArg Prod.swap he))


theorem transpose_code (s : Shift n p) :
    Spectral.transpose (code P N s) = code (flip P) (flip N) (flip s) := by
  unfold Spectral.transpose code
  congr 1
  · funext a b
    rw [add_comm a.2 b.2];rfl
  · funext a b
    rw [add_comm a.2 b.2];rfl

theorem nonconst [Fact p.Prime] (dis : ∀ i j, Disjoint (P i j) (N i j))
    (h : Cross P N) (α : ℝ) (i : Fin n) :
    ∃ a b, symb P N α i i a ≠ symb P N α i i b := by
  obtain ⟨u,hu,hv⟩ := h i i i i 1 (.inr one_ne_zero)
  refine ⟨u,u+1,?_⟩
  simp only [symb,ite_eq_left hu, ite_eq_left hv, ite_eq_right (Finset.disjoint_left.mp (dis _ _) hu),
    ite_eq_right (Finset.disjoint_right.mp (dis _ _) hv)]
  linarith

theorem in_field (α : ℝ) (i j : Fin n) (a : ZMod p) : symb P N α i j a ∈ ℚ⟮α⟯ := by
  have h := IntermediateField.mem_adjoin_simple_self ℚ α
  unfold symb
  apply sub_mem
  · split
    · exact sub_mem (one_mem _) h
    · exact zero_mem _
  · split
    · exact h
    · exact zero_mem _

end Graviterra.Absorption.Binary
