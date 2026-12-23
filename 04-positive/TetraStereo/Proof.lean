module
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Order.Filter.Finite
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.LinearAlgebra.Dimension.Constructions

public import Mathlib.Data.Set.Card
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Order.Lattice.Nat
@[expose] public section
/-!
# Graviterra · Removing the empty word without changing the panel size
Michael J Reale, Ph.D. and ChatGPT Astra (AI)
-/
noncomputable section
namespace Graviterra.Capacity
open Filter Finset
variable {I D : Type*} [Fintype I] [Fintype D]
def eval (x : D → ℝ) (p : D → ℕ) := ∑ j, (p j : ℝ) * x j
def covers (H : (D → ℕ) → ℝ) (E : Set (D → ℕ)) (B : Finset (D → ℝ)) :=
  (∀ x ∈ B, ∀ w ∈ E, eval x w ≤ H w) ∧ (∀ w ∈ E, ∃ x ∈ B, eval x w = H w)

end Graviterra.Capacity
namespace Graviterra.Ties
open Finset Capacity
variable {I D : Type} [Fintype I] [Fintype D]
def same {J : Type} (B : J → D → ℝ) (H : (D → ℕ) → ℝ) (w : D → ℕ) :=
  (∀ j, eval (B j) w ≤ H w) ∧ ∃ j, eval (B j) w = H w

def Determines (A : I → D → ℝ) (H : (D → ℕ) → ℝ) (E : Finset (D → ℕ)) :=
  ∀ (J : Type) [Fintype J] (B : J → D → ℝ), Fintype.card J ≤ Fintype.card I →
    (∀ w ∈ E, same B H w) → ∃ e : I ≃ J, ∀ i, B (e i) = A i

def Forces (A : I → D → ℝ) (H : (D → ℕ) → ℝ) (E : Finset (D → ℕ)) :=
  ∀ (J : Type) [Fintype J] (B : J → D → ℝ),
    (∀ w ∈ E, same B H w) → ∀ i, ∃ j, B j = A i

end Graviterra.Ties
namespace Graviterra.Facets
open Finset Capacity
variable {D : Type} [Fintype D]
def Determines (H : (D → ℕ) → ℝ) (m : ℕ) (E : Finset (D → ℕ)) :=
  ∀ B : Finset (D → ℝ), B.card ≤ m → covers H E B → covers H Set.univ B

end Graviterra.Facets
namespace Graviterra.Panel
open Finset Capacity
open scoped Classical
variable {D I : Type} [Fintype D] [Nonempty D]
  {H : (D → ℕ) → ℝ} {E : Finset (D → ℕ)}
/-- A fresh constant word exists even when the panel contains the empty word.
The implication on readings includes the possibility of an empty competitor. -/
theorem replace_empty (E : Finset (D → ℕ)) :
    ∃ F : Finset (D → ℕ), 0 ∉ F ∧ F.card = E.card ∧
      (∀ w ∈ E, w ≠ 0 → w ∈ F) ∧ (0 ∈ E → F.Nonempty) := by
  by_cases h : 0 ∈ E
  · let j : D := Classical.arbitrary D
    let p : D → ℕ := fun _ => E.sup (fun w => w j) + 1
    have out : p ∉ E := by
      intro hp
      have l := Finset.le_sup (f := fun w : D → ℕ => w j) hp
      exact (Nat.not_succ_le_self _) l
    have nz : (0 : D → ℕ) ≠ p := fun e => out (e ▸ h)
    have no : p ∉ E.erase 0 := fun hp => out (mem_of_mem_erase hp)
    refine ⟨insert p (E.erase 0), by simp [nz], ?_, ?_, fun _ => ⟨p, mem_insert_self ..⟩⟩
    · rw [card_insert_of_notMem no, card_erase_add_one h]
    · intro w hw ne
      exact mem_insert_of_mem (mem_erase.mpr ⟨ne,hw⟩)
  exact ⟨E,h,rfl,fun _ hw _ => hw,fun h' => (h h').elim⟩

/-- One replacement serves every target and every rival, even with a spare slot. -/
theorem transfer (E : Finset (D → ℕ)) :
    ∃ F : Finset (D → ℕ), 0 ∉ F ∧ F.card = E.card ∧
      ∀ H : (D → ℕ) → ℝ, H 0 = 0 →
        (∀ (J : Type) (B : J → D → ℝ), (∀ w ∈ F, Ties.same B H w) →
          ∀ w ∈ E, Ties.same B H w) ∧
        (∀ B : Finset (D → ℝ), covers H F B → covers H E B) := by
  obtain ⟨F,no,c,keep,ex⟩ := replace_empty E
  refine ⟨F,no,c,fun H h => ⟨?_,?_⟩⟩
  · intro J B r w hw
    by_cases hw0 : w = 0
    · subst w
      obtain ⟨p,hp⟩ := ex hw
      obtain ⟨i,_⟩ := (r p hp).2
      exact ⟨fun _ => by simp [eval,h], i, by simp [eval,h]⟩
    exact r w (keep w hw hw0)
  · intro B r
    constructor
    · intro x hx w hw
      by_cases hw0 : w = 0
      · simp [hw0,eval,h]
      exact r.1 x hx w (keep w hw hw0)
    · intro w hw
      by_cases hw0 : w = 0
      · subst w
        obtain ⟨p,hp⟩ := ex hw
        obtain ⟨x,hx,_⟩ := r.2 p hp
        exact ⟨x,hx,by simp [eval,h]⟩
      exact r.2 w (keep w hw hw0)

theorem ordinary_panels [Fintype I] (A : I → D → ℝ) (data : ∀ w, Ties.same A H w) (n : ℕ) :
    (∃ E, Ties.Determines A H E ∧ E.card = n) ↔
    (∃ E, 0 ∉ E ∧ Ties.Determines A H E ∧ E.card = n) := by
  refine ⟨?_, fun ⟨E,_,h,c⟩ => ⟨E,h,c⟩⟩
  rintro ⟨E,r,c⟩
  obtain ⟨i,hi⟩ := (data 0).2
  obtain ⟨F,hF,e,k⟩ := transfer E
  have t := (k H (by simpa [eval] using hi.symm)).1
  exact ⟨F,hF,fun J _ B bound u => r J B bound (t J B u),e.trans c⟩

theorem forcing_panels (A : I → D → ℝ) (data : ∀ w, Ties.same A H w) (n : ℕ) :
    (∃ E, Ties.Forces A H E ∧ E.card = n) ↔
    (∃ E, 0 ∉ E ∧ Ties.Forces A H E ∧ E.card = n) := by
  refine ⟨?_, fun ⟨E,_,h,c⟩ => ⟨E,h,c⟩⟩
  rintro ⟨E,r,c⟩
  obtain ⟨i,hi⟩ := (data 0).2
  obtain ⟨F,hF,e,k⟩ := transfer E
  have t := (k H (by simpa [eval] using hi.symm)).1
  exact ⟨F,hF,fun J _ B u => r J B (t J B u),e.trans c⟩

theorem spare_panels (A : Finset (D → ℝ)) (data : covers H Set.univ A) (m n : ℕ) :
    (∃ E, Facets.Determines H m E ∧ E.card = n) ↔
    (∃ E, 0 ∉ E ∧ Facets.Determines H m E ∧ E.card = n) := by
  refine ⟨?_, fun ⟨E,_,h,c⟩ => ⟨E,h,c⟩⟩
  rintro ⟨E,r,c⟩
  obtain ⟨x,_,hx⟩ := data.2 0 (Set.mem_univ _)
  obtain ⟨F,hF,e,k⟩ := transfer E
  have t := (k H (by simpa [eval] using hx.symm)).2
  exact ⟨F,hF,fun B bound u => r B bound (t B u),e.trans c⟩

#print axioms ordinary_panels
#print axioms forcing_panels
#print axioms spare_panels

end Graviterra.Panel
end
