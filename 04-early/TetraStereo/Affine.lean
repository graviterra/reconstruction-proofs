module
public import TetraStereo.AllWins
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

/-!
# Graviterra · Affine dimension of the first winning layer
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/

noncomputable section
namespace Graviterra.Uniform
open Finset Replication.FiniteBudget
open scoped Classical

variable {I D : Type} [Fintype I] [Fintype D] {N : ℕ}

theorem mass_rank (s : Set (D → ℝ)) (ne : s.Nonempty) (c : ℝ) (hc : c ≠ 0)
    (hm : ∀ x ∈ s, mass x = c) :
    Module.finrank ℝ (Submodule.span ℝ s) = Module.finrank ℝ (vectorSpan ℝ s) + 1 := by
  obtain ⟨p,hp⟩ := ne
  rw [vectorSpan_eq_span_vsub_set_right ℝ hp]
  let U := Submodule.span ℝ ((fun x => x -ᵥ p) '' s)
  have sub : U ≤ LinearMap.ker mass := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    change mass (x - p) = 0
    rw [map_sub,hm x hx,hm p hp,sub_self]
  have outside : p ∉ U := fun h => hc ((hm p hp).symm.trans (LinearMap.mem_ker.mp (sub h)))
  have eq : Submodule.span ℝ s = U ⊔ Submodule.span ℝ {p} := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (sup_le (Submodule.span_le.mpr ?_)
      (Submodule.span_mono (Set.singleton_subset_iff.mpr hp)))
    · intro x hx
      exact Submodule.mem_sup.mpr ⟨x - p,Submodule.subset_span ⟨x,hx,rfl⟩,
        p,Submodule.subset_span rfl,sub_add_cancel _ _⟩
    rintro _ ⟨x,hx,rfl⟩
    exact (Submodule.span ℝ s).sub_mem (Submodule.subset_span hx) (Submodule.subset_span hp)
  rw [eq]
  exact Submodule.finrank_sup_span_singleton outside

omit [Fintype I] in
theorem winning_layer (g : I → D → ℝ) (p : Premise N g) :
    ∀ w ∈ wins g (N+1), cost w.val = N+1 := by
  intro w hw
  have ub := w.property.2
  by_contra ne
  let z : Word D N := ⟨w.val,w.property.1,by omega⟩
  obtain ⟨i,h⟩ := p.1 z
  exact h.not_gt ((div_pos_iff_of_pos_right (pos_cost w)).mp (mem_wins.mp hw i))

/-- The dimension of the direction of the affine span of the indicated words. -/
def affineRank (s : Finset (Word D N)) :=
  Module.finrank ℝ (vectorSpan ℝ (Set.range fun w : ↥s => vec w.val))

theorem affine_penalty (g : I → D → ℝ) (p : Premise N g) (ne : (wins g (N+1)).Nonempty) :
    wordRank (wins g (N+1)) = affineRank (wins g (N+1)) + 1 ∧
      Fintype.card I + affineRank (wins g (N+1)) + 1 ≤ 2 ^ Fintype.card D - 1 := by
  have eq : wordRank (wins g (N+1)) = affineRank (wins g (N+1)) + 1 := by
    obtain ⟨w,hw⟩ := ne
    apply mass_rank (Set.range fun u : ↥(wins g (N+1)) => vec u.val) ⟨vec w,⟨⟨w,hw⟩,rfl⟩⟩ ((N : ℝ)+1) (by positivity)
    rintro _ ⟨u,rfl⟩
    change mass (vect u.val.val) = _
    rw [mass_vect,winning_layer g p u.val u.property,Nat.cast_add,Nat.cast_one]
  refine ⟨eq,?_⟩
  rw [Nat.add_assoc,← eq]
  apply first_rank
  constructor
  · intro w hw
    obtain ⟨i,h⟩ := p.1 w
    exact h.not_gt ((div_pos_iff_of_pos_right (pos_cost w)).mp (hw i))
  intro i
  obtain ⟨w,hi⟩ := p.2 i
  exact ⟨w,fun j ne => div_pos (hi j ne) (pos_cost w)⟩

end Graviterra.Uniform
end
