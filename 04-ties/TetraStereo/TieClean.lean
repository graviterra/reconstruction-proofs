module
public import TetraStereo.TiePair

/-!
# Graviterra · Removing the empty word from a certificate
Michael J Reale, Ph.D. and ChatGPT Astra (AI)
-/

@[expose] public section
noncomputable section
namespace Graviterra.Ties
open Finset Capacity
variable {I D : Type} [Fintype I] [Fintype D] [Nontrivial D]
  {A : I → D → ℝ} {H : (D → ℕ) → ℝ} {E : Finset (D → ℕ)}

omit [Fintype I] [Nontrivial D] in
lemma remove_zero (law : ∀ p, same A H p) :
    ∀ {J : Type} (B : J → D → ℝ), Nonempty J →
      (∀ w ∈ E, w ≠ 0 → same B H w) → ∀ w ∈ E, same B H w := by
  intro J B h data w hw
  by_cases z : w = 0
  · subst w
    obtain ⟨i,hi⟩ := (law 0).2
    have zero : H 0 = 0 := by simpa [eval] using hi.symm
    obtain ⟨j⟩ := h
    exact ⟨fun _ => by simp [eval,zero],j,by simp [eval,zero]⟩
  exact data w hw z

lemma useful (law : ∀ p, same A H p) (d : Determines A H E) :
    ∃ w ∈ E, w ≠ 0 := by
  obtain ⟨i,_⟩ := (law 0).2
  by_contra! h
  let B : I → D → ℝ := fun _ j => A i j + 1
  obtain ⟨e,eq⟩ := d I B le_rfl (remove_zero law B ⟨i⟩ (fun w hw n => (n (h w hw)).elim))
  obtain ⟨j,_,_⟩ := exists_pair_ne D
  have bad : A i j + 1 = A i j := congrFun (eq i) j
  linarith only [bad]

omit [Nontrivial D] in
lemma forces_det (ha : ∀ i, ∃ p, high A i p) (h : Forces A H E) : Determines A H E :=
  fun J _ B n ok => exact_slots ha B n (h J B ok)

omit [Fintype D] [Fintype I] [Nontrivial D] in
lemma cleanLeast {P : Finset (D → ℕ) → Prop} {n : ℕ}
    (best : IsLeast {m | ∃ E, P E ∧ E.card = m} n)
    (strip : ∀ E, P E → ∃ F : Finset (D → ℕ), 0 ∉ F ∧ P F ∧ F.card ≤ E.card) :
    IsLeast {m | ∃ E, 0 ∉ E ∧ P E ∧ E.card = m} n := by
  constructor
  · obtain ⟨E,h,c⟩ := best.1
    obtain ⟨F,z,p,l⟩ := strip E h
    exact ⟨F,z,p,le_antisymm (l.trans_eq c) (best.2 ⟨F,p,rfl⟩)⟩
  rintro m ⟨E,_,h,c⟩
  exact best.2 ⟨E,h,c⟩

lemma cleanDet (law : ∀ p, same A H p) {n : ℕ}
    (best : IsLeast {m | ∃ E, Determines A H E ∧ E.card = m} n) :
    IsLeast {m | ∃ E, 0 ∉ E ∧ Determines A H E ∧ E.card = m} n := by
  classical
  refine cleanLeast best (fun E h => ⟨E.erase 0,notMem_erase _ _,?_,card_erase_le⟩)
  intro J _ B size data
  obtain ⟨w,a,n⟩ := useful law h
  obtain ⟨j,_⟩ := (data w (mem_erase.mpr ⟨n,a⟩)).2
  exact h J B size (remove_zero law B ⟨j⟩ (fun p hp ne => data p (mem_erase.mpr ⟨ne,hp⟩)))

lemma cleanJoint (law : ∀ p, same A H p) (ha : ∀ i, ∃ p, high A i p) {n : ℕ}
    (best : IsLeast {m | ∃ E, Forces A H E ∧ E.card = m} n) :
    IsLeast {m | ∃ E, 0 ∉ E ∧ Forces A H E ∧ E.card = m} n := by
  classical
  refine cleanLeast best (fun E h => ⟨E.erase 0,notMem_erase _ _,?_,card_erase_le⟩)
  intro J _ B data
  obtain ⟨w,a,n⟩ := useful law (forces_det ha h)
  obtain ⟨j,_⟩ := (data w (mem_erase.mpr ⟨n,a⟩)).2
  exact h J B (remove_zero law B ⟨j⟩ (fun p hp ne => data p (mem_erase.mpr ⟨ne,hp⟩)))

#print axioms cleanDet
#print axioms cleanJoint
end Graviterra.Ties
end
