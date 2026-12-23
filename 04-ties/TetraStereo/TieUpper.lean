module
public import TetraStereo.TieLower
public import Mathlib.Data.Fintype.Sum

/-!
# Graviterra · Completing tied rows and decoding the remaining slots

Michael J Reale, Ph.D. and ChatGPT Astra (AI)
-/

@[expose] public section
noncomputable section
namespace Graviterra.Ties
open Finset Module Capacity
variable {I D : Type} [Fintype D] {A : I → D → ℝ} {H : (D → ℕ) → ℝ}
  {E U : Finset (D → ℕ)} {i : I} {p : D → ℕ}

lemma sum_eval (x : D → ℝ) (S : Finset (D → ℕ)) :
    eval x (∑ w ∈ S, w) = ∑ w ∈ S, eval x w := by
  simp only [eval,Finset.sum_apply,Nat.cast_sum,sum_mul]
  rw [sum_comm]

lemma force_row (law : ∀ p, same A H p)
    (Q : D → D → ℕ) (win : ∀ r, high A i (Q r))
    (sep : ∀ x, (∀ r, eval x (Q r) = eval (A i) (Q r)) → x = A i)
    (U : Finset (D → ℕ)) :
    ∃ C : Finset (D → ℕ), C.card ≤ Fintype.card D - dim (active A H U i) + 1 ∧
      ∀ (J : Type) (B : J → D → ℝ), (∀ w ∈ U, same B H w) →
        (∀ w ∈ C, same B H w) → ∃ j, B j = A i := by
  classical
  let R := active A H U i
  obtain ⟨T,strict,n,full⟩ := pick {p | high A i p} (vanish R)
  have c : T.card ≤ Fintype.card D - dim R := by have := dimension R; omega
  let S := U.filter (fun w => eval (A i) w = H w) ∪ T
  have onRow : ∀ w ∈ S, eval (A i) w = H w := by
    intro w hw
    rcases mem_union.mp hw with h|h
    · exact (mem_filter.mp h).2
    exact exclusive (law _) (strict h)
  let a := ∑ w ∈ S, w
  refine ⟨insert a T, (card_insert_le _ _).trans (Nat.add_le_add_right c _),?_⟩
  intro J B left right
  obtain ⟨j,hit⟩ := (right a (mem_insert_self ..)).2
  have cap (w) (hw : w ∈ S) : eval (B j) w ≤ eval (A i) w := by
    rw [onRow w hw]
    rcases mem_union.mp hw with h|h
    · exact (left w (mem_filter.mp h).1).1 j
    exact (right w (mem_insert_of_mem h)).1 j
  have eq (w) (hw : w ∈ S) : eval (B j) w = eval (A i) w := by
    apply (cap w hw).eq_of_not_lt
    intro lt
    have l := sum_lt_sum cap ⟨w,hw,lt⟩
    rw [← sum_eval,← sum_eval] at l
    exact l.not_ge (((law a).1 i).trans_eq hit.symm)
  have z (w) (hw : w ∈ S) : eval (B j - A i) w = 0 := by
    simp only [eval,Pi.sub_apply,mul_sub,sum_sub_distrib]
    exact sub_eq_zero.mpr (eq w hw)
  have all := full (B j - A i) (fun w h => z w (mem_union_left _ (mem_filter.mpr h)))
    (fun w h => z w (mem_union_right _ h))
  refine ⟨j,sep _ (fun r => ?_)⟩
  have e := all _ (show Q r ∈ {p | high A i p} from win r)
  simp only [eval,Pi.sub_apply,mul_sub,sum_sub_distrib] at e
  exact sub_eq_zero.mp e

lemma distinguish (ha : ∀ i, ∃ p, high A i p) : Function.Injective A := by
  intro i j e
  obtain ⟨p,hp⟩ := ha i
  by_contra n
  have l := hp j (Ne.symm n)
  rw [e] at l
  exact lt_irrefl _ l

variable [Fintype I]

lemma exact_slots {J : Type} [Fintype J] (ha : ∀ i, ∃ p, high A i p)
    (B : J → D → ℝ) (size : Fintype.card J ≤ Fintype.card I)
    (all : ∀ i, ∃ j, B j = A i) : ∃ e : I ≃ J, ∀ i, B (e i) = A i := by
  choose f hf using all
  have inj : Function.Injective f := fun i j h =>
    distinguish ha ((hf i).symm.trans ((congrArg B h).trans (hf j)))
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj,le_antisymm (Fintype.card_le_of_injective f inj) size⟩),hf⟩

open scoped Classical
lemma slots {J : Type} [Fintype J] (ha : ∀ i, ∃ p, high A i p)
    (B : J → D → ℝ) (size : Fintype.card J ≤ Fintype.card I)
    (K : Finset I) (known : ∀ i, i ∉ K → ∃ j, B j = A i) :
    Fintype.card {j : J // ∀ i, i ∉ K → B j ≠ A i} ≤ K.card := by
  classical
  let L := Kᶜ
  let R := {j : J // ∀ i, i ∉ K → B j ≠ A i}
  choose f hf using fun i : L => known i (mem_compl.mp i.property)
  let g : L ⊕ R → J := Sum.elim f Subtype.val
  have inj : Function.Injective g := by
    rintro (i|i) (j|j) h
    · have e : i.val = j.val :=
        distinguish ha ((hf i).symm.trans ((congrArg B h).trans (hf j)))
      exact congrArg Sum.inl (Subtype.ext e)
    · exact (j.property i (mem_compl.mp i.property) ((congrArg B h).symm.trans (hf i))).elim
    · exact (i.property j (mem_compl.mp j.property) ((congrArg B h).trans (hf j))).elim
    exact congrArg Sum.inr (Subtype.ext h)
  have c := (Fintype.card_le_of_injective g inj).trans size
  rw [Fintype.card_sum,Fintype.card_coe] at c
  have eq : L.card + K.card = Fintype.card I := card_compl_add_card K
  change Fintype.card R ≤ _
  omega

lemma gather [Nontrivial D] (law : ∀ p, same A H p) (ha : ∀ i, ∃ p, high A i p)
    (U : Finset (D → ℕ)) (K : Finset I) :
    ∃ E : Finset (D → ℕ),
      E.card ≤ U.card + ∑ i, (Fintype.card D - dim (active A H U i) + 1 : ℕ) -
        (∑ i ∈ K, (Fintype.card D - dim (active A H U i) + 1)) +
        K.card * Fintype.card D ∧
      Determines A H E ∧ (K = ∅ → Forces A H E) := by
  classical
  obtain ⟨Q,hq,sep,de⟩ := subcapacity A ha
  choose C nc get using fun i => force_row law (Q i) (fun j => (hq i j).1) (sep i) U
  let R (i : I) := univ.image (Q i)
  let E := (U ∪ Kᶜ.biUnion C) ∪ K.biUnion R
  have take {J : Type} (B : J → D → ℝ) (h : ∀ w ∈ E, same B H w) :
      ∀ i, i ∉ K → ∃ j, B j = A i := by
    intro i n
    exact get i J B (fun w a => h w (mem_union_left _ (mem_union_left _ a)))
      (fun w a => h w (mem_union_left _ (mem_union_right _
        (mem_biUnion.mpr ⟨i,mem_compl.mpr n,a⟩))))
  refine ⟨E,?_,?_,?_⟩
  · let c (i : I) := Fintype.card D - dim (active A H U i) + 1
    have m : (Kᶜ.biUnion C).card ≤ ∑ i ∈ Kᶜ, c i :=
      card_biUnion_le.trans (sum_le_sum (fun i _ => nc i))
    have n : (K.biUnion R).card ≤ ∑ _ ∈ K, Fintype.card D :=
      card_biUnion_le.trans (sum_le_sum (fun i _ => card_image_le.trans card_univ.le))
    simp only [sum_const,smul_eq_mul] at n
    have t : E.card ≤ U.card + (Kᶜ.biUnion C).card + (K.biUnion R).card :=
      (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
    have u := K.sum_add_sum_compl c
    change E.card ≤ U.card + (∑ i, c i) - (∑ i ∈ K, c i) + K.card * Fintype.card D
    omega
  · intro J _ B size h
    have old := take B h
    let L := {j : J // ∀ i, i ∉ K → B j ≠ A i}
    have matching : samePanel (fun i : K => A i) (fun i : K => Q i)
        (fun j : L => B j) := by
      intro i r
      have w := (hq i r).1
      have e := exclusive (law _) w
      have d := h (Q i r) (mem_union_right _ (mem_biUnion.mpr
        ⟨i,i.property,mem_image_of_mem _ (mem_univ r)⟩))
      obtain ⟨j,hj⟩ := d.2
      refine ⟨fun l => (d.1 l).trans_eq e.symm,⟨j,?_⟩,hj.trans e.symm⟩
      intro a na eq
      have ne : a ≠ i.val := fun ha => na (ha.symm ▸ i.property)
      rw [eq] at hj
      exact (w a ne).ne (hj.trans e.symm)
    obtain ⟨e,he⟩ := de K _ (slots ha B size K old) matching
    apply exact_slots ha B size
    intro i
    by_cases n : i ∈ K
    · exact ⟨(e ⟨i,n⟩).val,he ⟨i,n⟩⟩
    exact old i n
  intro empty J _ B h i
  exact take B h i (by simp [empty])

#print axioms gather
end Graviterra.Ties
end
