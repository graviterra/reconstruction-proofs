module
public import TetraStereo.InfiniteProfile
/-! # Graviterra · Prepending a layer with a prescribed multiple-cover number

Michael J Reale, Ph.D. and ChatGPT Astra (AI).
-/
@[expose] public noncomputable section
open Finset
open scoped Classical
namespace Graviterra.Capped.Depth
variable {I J A B : Type} {P N : J → Set I} {Q L : B → Set A} {p : List ℕ}
variable {l T Y m n : ℕ}

theorem kept {a : I} {S : Finset I} :
    a ∈ remain P N S ↔ a ∈ S ∧ ∀ e, a ∈ P e → Harm N S e := mem_filter

theorem front_eq {S : Finset I} :
    (front P N S).card = S.card - (remain P N S).card :=
  card_sdiff_of_subset (sub ..)

structure Tile where
  rows : Type
  cols : Type
  [fr : Fintype rows]
  [fc : Fintype cols]
  [nr : Nonempty rows]
  P : cols → Set rows
  hits : ∀ a, ∃ j, a ∈ P j
  gain : ∀ j, (P j).Nonempty
  anti : ∀ i j, P i ⊆ P j → P j ⊆ P i

attribute [instance] Tile.fr Tile.fc Tile.nr

variable (U : Tile) (D : Deck)

def Tile.need (n H : ℕ) := ∀ T, (∃ x : U.cols → ℕ, (∑ i, x i) ≤ T ∧
    ∀ a, n ≤ ∑ i, if a ∈ U.P i then x i else 0) ↔ H ≤ T

abbrev Tile.join : Deck where
  rows := U.rows ⊕ D.rows
  cols := U.cols ⊕ D.cols
  P := Sum.elim (fun i => Sum.inl '' U.P i) (fun j => Sum.inr '' D.P j)
  N := Sum.elim (fun _ => ∅) (fun j => (Sum.inr '' D.N j) ∪ Set.range Sum.inl)
  dis := by
    rintro (i|j)
    · simp
    · apply Set.disjoint_left.mpr
      rintro _ ⟨a,ha,rfl⟩ he
      exact Set.disjoint_left.mp (D.dis j) ha (by simpa using he)
  gain := by
    rintro (i|j)
    · exact (U.gain i).image _
    · exact (D.gain j).image _
  anti := by
    rintro (i|i) (j|j) h
    · exact Set.image_mono (U.anti i j fun a ha => by
        simpa using h (Set.mem_image_of_mem Sum.inl ha))
    · obtain ⟨a,ha⟩ := U.gain i
      simpa using h (Set.mem_image_of_mem Sum.inl ha)
    · obtain ⟨a,ha⟩ := D.gain i
      simpa using h (Set.mem_image_of_mem Sum.inr ha)
    · exact Set.image_mono (D.anti i j fun a ha => by
        simpa using h (Set.mem_image_of_mem Sum.inr ha))
  bridge := by
    rintro (i|i) (j|j) h
    · exact Set.empty_subset _
    · obtain ⟨a,ha⟩ := U.gain i
      exact (Set.disjoint_left.mp h (Set.mem_image_of_mem Sum.inl ha) (Or.inr ⟨a,rfl⟩)).elim
    · exact Set.empty_subset _
    · have hh : Disjoint (D.P i) (D.N j) := Set.disjoint_left.mpr fun _ ha hb =>
        Set.disjoint_left.mp h (Set.mem_image_of_mem Sum.inr ha)
          (Or.inl (Set.mem_image_of_mem Sum.inr hb))
      exact Set.union_subset_union_left _ (Set.image_mono (D.bridge i j hh))

theorem Tile.profile (h : D.layers p) :
    (U.join D).layers (Fintype.card U.rows :: p) := by
  let e : D.rows ↪ U.rows ⊕ D.rows := ⟨Sum.inr,Sum.inr_injective⟩
  have h₀ : remain (U.join D).P (U.join D).N univ = univ.map e := by
    ext a
    cases a with
    | inl a =>
      obtain ⟨j,hj⟩ := U.hits a
      simp [remain,e]
      exact ⟨j,hj,fun ⟨_,_,hb⟩ => hb⟩
    | inr a =>
      refine iff_of_true (kept.mpr ⟨mem_univ _,?_⟩) (mem_map.mpr ⟨a,mem_univ _,rfl⟩)
      rintro (j|j) hs
      · simp [join] at hs
      · obtain ⟨i⟩ := U.nr
        exact ⟨Sum.inl i,mem_univ _,Or.inr ⟨i,rfl⟩⟩
  have h₁ : (front (U.join D).P (U.join D).N univ).card = Fintype.card U.rows := by
    rw [front_eq,h₀,card_map,card_univ,card_univ]
    simp [join]
  apply h₁ ▸ Profile.step (p:=p) (by rw [← card_pos,h₁];exact Fintype.card_pos)
  rw [h₀]
  refine relay h e Sum.inr (fun i j => ?_) (fun i j => ?_) ?_
  · simp [e]
  · simp [e]
  · rintro (j|j) i hi
    · simp [e] at hi
    · exact ⟨j,by simpa [e] using hi,by simp [e]⟩

end Graviterra.Capped.Depth
