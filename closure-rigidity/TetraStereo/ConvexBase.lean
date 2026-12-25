module
public import TetraStereo.Incidence
public import Mathlib.Order.Preorder.Finite

@[expose] public section
/-!
# Graviterra · Essential premises and the removal of a forced label

The preliminary witness uses an inclusion-minimal forcing set. The second
argument uses anti-exchange at a maximal extension avoiding the given label.
-/

namespace Graviterra.DelaySpectrum
open Graviterra.Filtration
variable {V : Type} [Fintype V] {C : Set V → Set V}

def Unary (C : Set V → Set V) : Prop :=
  ∀ A i, i ∈ C A → ∃ j ∈ A, i ∈ C {j}

def Witness (C : Set V → Set V) (i x : V) (A : Set V) : Prop :=
  i ∉ A ∧ x ∈ A ∧ i ∈ C A ∧ i ∉ C (A \ {x}) ∧ i ∉ C {x}

theorem nonunary_witness (cl : Closed C) (bad : ¬ Unary C) :
    ∃ i x : V, ∃ A : Set V, Witness C i x A := by
  classical
  simp only [Unary, not_forall, not_exists, not_and] at bad
  obtain ⟨B, i, hi, alone⟩ := bad
  let S : Set (Set V) := {A | A ⊆ B ∧ i ∈ C A}
  obtain ⟨A, ha, minimal⟩ := S.toFinite.exists_minimal ⟨B, Set.Subset.rfl, hi⟩
  obtain ⟨sub, hit⟩ : A ⊆ B ∧ i ∈ C A := ha
  have nonempty : A.Nonempty := by
    by_contra empty
    rw [Set.not_nonempty_iff_eq_empty.mp empty, cl.1] at hit
    exact hit
  obtain ⟨x, hx⟩ := nonempty
  have out : i ∉ A := fun h => alone i (sub h) (cl.2.1 {i} rfl)
  refine ⟨i, x, A, out, hx, hit, ?_, alone x (sub hx)⟩
  intro smaller
  have keep : A ⊆ A \ {x} :=
    minimal (show A \ {x} ∈ S from ⟨fun _ h => sub h.1, smaller⟩) (fun _ h => h.1)
  exact (keep hx).2 rfl

/-- In a finite convex geometry, a label forced by A but absent from A
cannot supply every missing element of A above a set that fails to force it. -/
theorem outside (cl : Closed C) (anti : Anti C) {A Z : Set V} {i : V}
    (out : i ∉ A) (forced : i ∈ C A) (miss : i ∉ C Z) :
    ∃ a ∈ A, a ∉ C (insert i Z) := by
  classical
  let S : Set (Set V) := {W | Z ⊆ W ∧ i ∉ C W}
  obtain ⟨W, hw, maximal⟩ := S.toFinite.exists_maximal ⟨Z, Set.Subset.rfl, miss⟩
  obtain ⟨sub, avoid⟩ : Z ⊆ W ∧ i ∉ C W := hw
  have gap : ¬ A ⊆ C W := by
    intro h
    have hit := cl.2.2.1 _ _ h forced
    rw [cl.2.2.2 W] at hit
    exact avoid hit
  obtain ⟨a, ha, absent⟩ := Set.not_subset.mp gap
  have hit : i ∈ C (insert a W) := by
    by_contra lost
    have keep : insert a W ⊆ W :=
      maximal (show insert a W ∈ S from ⟨sub.trans (Set.subset_insert a W), lost⟩)
        (Set.subset_insert a W)
    exact absent (cl.2.1 W (keep (Set.mem_insert a W)))
  refine ⟨a, ha, ?_⟩
  intro contrary
  have eq := anti W i a avoid absent hit (cl.2.2.1 _ _ (Set.insert_subset_insert sub) contrary)
  exact out (eq.symm ▸ ha)

theorem outside_one (cl : Closed C) (anti : Anti C) {A : Set V} {i x : V}
    (w : Witness C i x A) : x ∉ C (insert i (C (A \ {x}))) := by
  have miss : i ∉ C (C (A \ {x})) := by
    rw [cl.2.2.2]
    exact w.2.2.2.1
  obtain ⟨a, ha, absent⟩ := outside cl anti w.1 w.2.2.1 miss
  have eq : a = x := by
    by_contra ne
    exact absent (cl.2.1 _ (Or.inr (cl.2.1 _ ⟨ha, ne⟩)))
  exact eq ▸ absent

#print axioms nonunary_witness
#print axioms outside
#print axioms outside_one

end Graviterra.DelaySpectrum
