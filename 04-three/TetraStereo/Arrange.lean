module
public import TetraStereo.TripleDet

@[expose] public section
/-!
# Graviterra · Placing the remaining three contacts
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/
noncomputable section
namespace Graviterra.Frontier
open Finset Replication.FiniteBudget Graviterra.Criterion
open scoped Classical
variable {I D : Type} [Fintype D]
variable {N : ℕ} {w : I → D → ℕ} {q : D → ℕ}
set_option maxHeartbeats 1600000


omit [Fintype D] in
lemma from_max (law : SectorLaw w) (e : Fin 3 ≃ D)
    {X Y Z : I} (dist : [X,Y,Z].Nodup) (nz : tripleDet e w X Y Z ≠ 0)
    (high : ∀ r s t : I, (tripleDet e w r s t).natAbs ≤ (tripleDet e w X Y Z).natAbs)
    (R : I) (outside : R ∉ [X,Y,Z]) : Placed w R X Y Z := by
  have nod := List.nodup_cons.mpr ⟨outside,dist⟩
  have raw := expand_three e w X Y Z R
  have hp := Int.natAbs_pos.mpr nz
  rcases lt_or_gt_of_ne nz with neg|pos
  · refine signed_sector law nod (a := -tripleDet e w R Y Z)
      (b := -tripleDet e w X R Z) (c := -tripleDet e w X Y R)
      hp (by simpa using high R Y Z) (by simpa using high X R Z) (by simpa using high X Y R) ?_
    rw [← Int.cast_natCast,show ((tripleDet e w X Y Z).natAbs : ℤ) = -tripleDet e w X Y Z by omega]
    simp only [Int.cast_neg,neg_smul,raw,neg_add]
  refine signed_sector law nod hp (high R Y Z) (high X R Z) (high X Y R) ?_
  rw [← Int.cast_natCast,show ((tripleDet e w X Y Z).natAbs : ℤ) = tripleDet e w X Y Z by omega]
  exact raw

theorem six_placed [Fintype I] (law : SectorLaw w) (card : Fintype.card I = 6)
    (dim : Fintype.card D = 3) :
    ∃ X Y Z R S T : I, [X,Y,Z,R,S,T].Nodup ∧
      Placed w R X Y Z ∧ Placed w S X Y Z ∧ Placed w T X Y Z := by
  let e := (Fintype.equivFinOfCardEq dim).symm
  let f := (Fintype.equivFinOfCardEq card).symm
  let g := fun a : I × I × I => (tripleDet e w a.1 a.2.1 a.2.2).natAbs
  have first := triple_nz law e (f 0) (f 1) (f 2) (by simp)
  have ne : (univ : Finset (I × I × I)).Nonempty := ⟨(f 0,f 1,f 2),mem_univ _⟩
  obtain ⟨⟨X,Y,Z⟩,_,maxi⟩ := exists_max_image univ g ne
  have high (a b c) : (tripleDet e w a b c).natAbs ≤ (tripleDet e w X Y Z).natAbs :=
    maxi (a,b,c) (mem_univ _)
  have nz := Int.natAbs_pos.mp ((Int.natAbs_pos.mpr first).trans_le (high _ _ _))
  have dis : [X,Y,Z].Nodup := by
    simp
    have a : X ≠ Y := by
      rintro rfl
      apply nz
      simp [tripleDet,Matrix.det_fin_three];ring
    have b : X ≠ Z := by
      rintro rfl
      apply nz
      simp [tripleDet,Matrix.det_fin_three];ring
    have c : Y ≠ Z := by
      rintro rfl
      apply nz
      simp [tripleDet,Matrix.det_fin_three];ring
    grind
  let L : Finset I := {X,Y,Z}
  have count : (univ \ L).card = 3 := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,card]
    simp at dis
    simp [L,dis]
  obtain ⟨R,S,T,rs,rt,st,eq⟩ := card_eq_three.mp count
  have out (i) (hi : i ∈ ({R,S,T} : Finset I)) : i ∉ [X,Y,Z] := by
    rw [← eq] at hi
    simpa [L] using (Finset.mem_sdiff.mp hi).2
  have r := out R (by simp)
  have s := out S (by simp)
  have t := out T (by simp)
  exact ⟨X,Y,Z,R,S,T,by simp at dis r s t ⊢;grind,from_max law e dis nz high R r,
    from_max law e dis nz high S s,from_max law e dis nz high T t⟩

#print axioms six_placed

end Graviterra.Frontier
end
