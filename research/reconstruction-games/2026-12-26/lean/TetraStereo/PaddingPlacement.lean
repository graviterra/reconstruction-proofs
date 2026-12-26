module
public import TetraStereo.GameUniform
public import Mathlib.Logic.Equiv.Fintype

@[expose] public section
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI).

SMALL §8. Minimum continuation masks in the deterministic recursive model.
An extracted subgame need only supply one loop in each of its live rows.
At the minimum this accounts for every loop of the original game. -/
noncomputable section
namespace Graviterra.Absorption.Game
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J] {G : Game I J} {α : ℝ}

private theorem coordinate_injective {X Y Z : Type} [Fintype X] [Fintype Y]
    (f : X → Y) (π : Y → Z) (hf : Function.Injective (π ∘ f))
    (hle : Fintype.card Y ≤ Fintype.card X) : Function.Injective π := by
  have hi : Function.Injective f := fun _ _ h => hf (congrArg π h)
  have hs := ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hi,le_antisymm (Fintype.card_le_of_injective f hi) hle⟩).2
  intro a b e
  obtain ⟨i,rfl⟩ := hs a
  obtain ⟨j,rfl⟩ := hs b
  exact congrArg f (hf e)

/-- At equality no two distinct continuing pairs share a row or a column. -/
theorem continuation_placement (H : G.Limit α)
    (he : Fintype.card G.continuations + 1 = (minpoly ℚ α).natDegree) :
    Function.Injective (fun z : G.continuations => z.val.1) ∧
    Function.Injective (fun z : G.continuations => z.val.2) := by
  by_cases hz : α = 0
  · have hd : (minpoly ℚ α).natDegree = 1 :=
      minpoly.natDegree_eq_one_iff.mpr ⟨0,by rw [map_zero,hz]⟩
    have : IsEmpty G.continuations := Fintype.card_eq_zero_iff.mp (by omega)
    exact ⟨fun z => isEmptyElim z,fun z => isEmptyElim z⟩
  obtain ⟨p,q,hi,hj,h⟩ := extract hz H
  let A := G.restrict p q
  let r (z : A.live) : G.continuations :=
    ⟨(z.val.val,z.property.choose.val),z.property.choose_spec⟩
  let c (z : A.flip.live) : G.continuations :=
    ⟨(z.property.choose.val,z.val.val),z.property.choose_spec⟩
  have hr : (minpoly ℚ α).natDegree ≤ Fintype.card A.live + 1 := live_bound h
  have hc : (minpoly ℚ α).natDegree ≤ Fintype.card A.flip.live + 1 := live_bound (swap h)
  constructor
  · exact coordinate_injective r _ (fun _ _ e => Subtype.ext (Subtype.ext e)) (by omega)
  · exact coordinate_injective c _ (fun _ _ e => Subtype.ext (Subtype.ext e)) (by omega)

/-- Both injections may be sent to any prescribed placement simultaneously. -/
theorem relabel_continuations (H : G.Limit α)
    (he : Fintype.card G.continuations + 1 = (minpoly ℚ α).natDegree)
    (R : G.continuations ↪ I) (C : G.continuations ↪ J) :
    ∃ (σ : Equiv.Perm I) (τ : Equiv.Perm J),
      ∀ i j, G.loop i j ↔ ∃ z, σ i = R z ∧ τ j = C z := by
  obtain ⟨hr,hc⟩ := continuation_placement H he
  obtain ⟨σ,hs⟩ := Equiv.Perm.exists_extending_pair _ _ hr R.injective
  obtain ⟨τ,ht⟩ := Equiv.Perm.exists_extending_pair _ _ hc C.injective
  refine ⟨σ,τ,fun i j => ⟨fun h => ⟨⟨(i,j),h⟩,hs ⟨(i,j),h⟩,ht ⟨(i,j),h⟩⟩,?_⟩⟩
  rintro ⟨z,h₁,h₂⟩
  have ei : i = z.val.1 := σ.injective (h₁.trans (hs z).symm)
  have ej : j = z.val.2 := τ.injective (h₂.trans (ht z).symm)
  rw [ei,ej]
  exact z.property

/-- Two games realizing the same degree at minimum continuation count
have identical masks up to independent row and column permutations. -/
theorem minimum_mask_unique {G' : Game I J} {β : ℝ} (H : G.Limit α) (H' : G'.Limit β)
    (he : Fintype.card G.continuations + 1 = (minpoly ℚ α).natDegree)
    (he' : Fintype.card G'.continuations + 1 = (minpoly ℚ β).natDegree)
    (hd : (minpoly ℚ α).natDegree = (minpoly ℚ β).natDegree) :
    ∃ (σ : Equiv.Perm I) (τ : Equiv.Perm J), ∀ i j, G.loop i j ↔ G'.loop (σ i) (τ j) := by
  let e : G.continuations ≃ G'.continuations := Fintype.equivOfCardEq (by omega)
  obtain ⟨hr,hc⟩ := continuation_placement H' he'
  obtain ⟨σ,τ,h⟩ := relabel_continuations H he
    ⟨fun z => (e z).val.1, hr.comp e.injective⟩ ⟨fun z => (e z).val.2, hc.comp e.injective⟩
  refine ⟨σ,τ,fun i j => (h i j).trans ⟨?_,?_⟩⟩
  · rintro ⟨z,a,b⟩
    rw [a,b]
    exact (e z).property
  · intro hij
    obtain ⟨z,hz⟩ := e.surjective ⟨(σ i,τ j),hij⟩
    exact ⟨z,congrArg (fun w : G'.continuations => w.val.1) hz.symm,
      congrArg (fun w : G'.continuations => w.val.2) hz.symm⟩

end Graviterra.Absorption.Game
