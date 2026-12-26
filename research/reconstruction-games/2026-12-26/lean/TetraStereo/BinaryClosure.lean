module
public import TetraStereo.BinaryTheorem
public import TetraStereo.ClosureMenu
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
@[expose] public noncomputable section
open Module Matrix Finset
open scoped Classical IntermediateField
namespace Graviterra.Absorption.Binary
open Game

open Graviterra.Capped
variable {I : Type} [Fintype I] [Nonempty I] {G : Game I I}

def wins (G : Game I I) (j : I) := {i | ¬G.loop i j ∧ G.reward i j = 1}
def defeats (G : Game I I) (j : I) := {i | ¬G.loop i j ∧ G.reward i j = 0}

/-- The actual sign matrix from the game implements the robust closure budget
with precisely one visible target and the game's row labels. -/
theorem implements_signs (h : Distinguishes G) :
    ∃ C, Implements C (none : Option I) some (wins G) (defeats G) := by
  have dis (j : I) : Disjoint (wins G j) (defeats G j) := by
    apply Set.disjoint_left.mpr
    rintro a ⟨_,ha⟩ ⟨_,hb⟩
    exact one_ne_zero (ha.symm.trans hb)
  have eq (i j) (hd : Disjoint (wins G i) (defeats G j)) : i = j := by
    by_contra ne
    obtain ⟨a,l,u,r,v⟩ := h i j ne
    exact Set.disjoint_left.mp hd (show a ∈ wins G i from ⟨l,u⟩) ⟨r,v⟩
  refine no_markers (wins G) (defeats G) dis ?_ ?_
  · intro i j hij
    rw [eq i j (Disjoint.mono_left hij (dis j))]
  · intro i j hij
    rw [eq i j hij]

theorem simultaneous {α ε : ℝ} (ha : IsAlgebraic ℚ α) (h₀ : 0 < α) (h₁ : α < 1)
    (he : 0 < ε) (hu : ε < 1) :
    ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (A : Game J J)
      (u v : Mix J) (C : Set (Option J) → Set (Option J)),
      Realizes A u v α ε ∧ Implements C none some (wins A) (defeats A) := by
  obtain ⟨J,f,n,A,u,v,h⟩ := binary_game ha h₀ h₁ he hu
  obtain ⟨C,hc⟩ := implements_signs h.columns
  exact ⟨J,f,n,A,u,v,C,h,hc⟩
end Graviterra.Absorption.Binary
