module
public import TetraStereo.TieUpper

/-!
# Graviterra · Exact optimal counts when measurements have shared winners
Michael J Reale, Ph.D. and ChatGPT Astra (AI)
-/

@[expose] public section
noncomputable section
namespace Graviterra.Ties
open Finset Capacity
variable {I D : Type} [Fintype I] [Fintype D] [Nontrivial D]
  {A : I → D → ℝ} {H : (D → ℕ) → ℝ}

lemma upper (law : ∀ p, same A H p) (ha : ∀ i, ∃ p, high A i p)
    (U : Finset (D → ℕ)) :
    (∃ E, Determines A H E ∧ E.card ≤ total A H U) ∧
    (∃ E, Forces A H E ∧ E.card ≤ joint A H U) := by
  classical
  let r (i : I) := dim (active A H U i)
  let K := univ.filter fun i => r i = 0
  let m (i : I) := payment (Fintype.card D) (r i)
  let c (i : I) := Fintype.card D - r i + 1
  have paid : (∑ i ∈ Kᶜ, m i) = ∑ i ∈ Kᶜ, c i := by
    apply sum_congr rfl
    intro i hi
    have h : 0 < r i := Nat.pos_of_ne_zero (fun e =>
      mem_compl.mp hi (mem_filter.mpr ⟨mem_univ _,e⟩))
    simp [m,c,payment,h]
  have free : (∑ i ∈ K, m i) = K.card * Fintype.card D := by
    have h : (∑ i ∈ K, m i) = ∑ _ ∈ K, Fintype.card D := by
      exact sum_congr rfl fun i hi => by simp [m,payment,(mem_filter.mp hi).2]
    simp [h]
  obtain ⟨E,h,det,_⟩ := gather law ha U K
  obtain ⟨F,g,_,force⟩ := gather law ha U ∅
  refine ⟨⟨E,det,?_⟩,⟨F,force rfl,?_⟩⟩
  · change E.card ≤ U.card + (∑ i, c i) - (∑ i ∈ K, c i) + K.card * Fintype.card D at h
    change E.card ≤ U.card + ∑ i, m i
    have mc := K.sum_add_sum_compl m
    have cc := K.sum_add_sum_compl c
    omega
  simpa [joint] using g

omit [Nontrivial D] in
lemma lower_total (law : ∀ p, same A H p) (ha : ∀ i, ∃ p, high A i p)
    {E : Finset (D → ℕ)} (det : Determines A H E) :
    ∃ U : Finset (D → ℕ), (∀ w ∈ U, shared A H w) ∧ total A H U ≤ E.card :=
  rows_lower law (fun U i => payment (Fintype.card D) (dim (active A H U i)))
    (fun _ he => strict_lower law ha det he)

lemma lower_joint (law : ∀ p, same A H p) (ha : ∀ i, ∃ p, high A i p)
    {E : Finset (D → ℕ)} (force : Forces A H E) :
    ∃ U : Finset (D → ℕ), (∀ w ∈ U, shared A H w) ∧ joint A H U ≤ E.card :=
  rows_lower law (fun U i => Fintype.card D - dim (active A H U i) + 1)
    (fun _ he => joint_lower law ha force he)

omit [Fintype I] [Nontrivial D] in
lemma optimum {P : Finset (D → ℕ) → Prop} {f : Finset (D → ℕ) → ℕ}
    (low : ∀ E, P E → ∃ U : Finset (D → ℕ), (∀ w ∈ U, shared A H w) ∧ f U ≤ E.card)
    (high : ∀ U, ∃ E, P E ∧ E.card ≤ f U) :
    ∃ m, IsLeast {n | ∃ E, P E ∧ E.card = n} m ∧
      IsLeast {n | ∃ U : Finset (D → ℕ), (∀ w ∈ U, shared A H w) ∧ f U = n} m := by
  classical
  let p (n : ℕ) := ∃ U : Finset (D → ℕ), (∀ w ∈ U, shared A H w) ∧ f U = n
  have exists_p : ∃ n, p n := ⟨_,∅,by simp,rfl⟩
  have best := Nat.find_spec exists_p
  have bound (E) (h : P E) : Nat.find exists_p ≤ E.card := by
    obtain ⟨U,s,t⟩ := low E h
    exact (Nat.find_min' exists_p ⟨U,s,rfl⟩).trans t
  refine ⟨Nat.find exists_p,⟨?_,?_⟩,best,fun _ h => Nat.find_min' exists_p h⟩
  · obtain ⟨U,_,e⟩ := best
    obtain ⟨E,h,c⟩ := high U
    exact ⟨E,h,le_antisymm (c.trans_eq e) (bound E h)⟩
  rintro _ ⟨E,h,rfl⟩
  exact bound E h

theorem shared_counts (law : ∀ p, same A H p) (ha : ∀ i, ∃ p, high A i p) :
    (∃ m, IsLeast {n | ∃ E, Determines A H E ∧ E.card = n} m ∧
      IsLeast {n | ∃ U : Finset (D → ℕ), (∀ w ∈ U, shared A H w) ∧ total A H U = n} m) ∧
    (∃ c, IsLeast {n | ∃ E, Forces A H E ∧ E.card = n} c ∧
      IsLeast {n | ∃ U : Finset (D → ℕ), (∀ w ∈ U, shared A H w) ∧ joint A H U = n} c) :=
  ⟨optimum (fun _ h => lower_total law ha h) (fun U => (upper law ha U).1),
    optimum (fun _ h => lower_joint law ha h) (fun U => (upper law ha U).2)⟩

#print axioms shared_counts
end Graviterra.Ties
end
