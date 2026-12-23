module
public import TetraStereo.TieSwitch
/-!
# Graviterra · Exact measurement counts under ties
Michael J Reale, Ph.D. and ChatGPT Astra (AI)
-/
@[expose] public section
noncomputable section
namespace Graviterra.Ties
open Finset Capacity Switch

/-- Exact measurement counts under ties, finite-pool reduction, simultaneous
attainment of both worst-case bounds and the universal planar count. -/
theorem measurement_counts {D : Type} [Fintype D] [Nontrivial D] :
    ((∀ i j : ℕ, 0 < i + j → (i : ℝ) ≠ j * Real.sqrt 2) ∧
    Determines basis (pairMax basis) probes ∧
    (∀ a b, a+b ≤ 2 → same shorter (pairMax basis) (word a b)) ∧
    ∀ n, resolves n ↔ 3 ≤ n) ∧
    (∀ (A : Bool → D → ℝ), (∀ i, ∃ p, high A i p) →
      IsLeast {n | ∃ E, 0 ∉ E ∧ Determines A (pairMax A) E ∧ E.card = n}
        (min (2 * Fintype.card D) (2 * Fintype.card D - dim (equalWords A) + 2)) ∧
      ((∀ i j, ∃ t : ℚ, A i j = (t : ℝ)) →
        dim (equalWords A) + 1 = Fintype.card D ∧
        (4 ≤ Fintype.card D → IsLeast {n | ∃ E, 0 ∉ E ∧ Determines A (pairMax A) E ∧ E.card = n}
          (Fintype.card D + 3)))) ∧
    (∀ (I : Type) [Fintype I] [Nonempty I],
      ∃ (A : I → D → ℝ) (H : (D → ℕ) → ℝ),
        (∀ p, same A H p) ∧ (∀ i, ∃ p, high A i p) ∧
        IsLeast {n | ∃ E, 0 ∉ E ∧ Determines A H E ∧ E.card = n}
          (Fintype.card I * Fintype.card D) ∧
        IsLeast {n | ∃ E, 0 ∉ E ∧ Forces A H E ∧ E.card = n}
          (Fintype.card I * (Fintype.card D+1))) ∧
    ∀ (I : Type) [Fintype I] (A : I → D → ℝ) (H : (D → ℕ) → ℝ),
      (∀ p, same A H p) → (∀ i, ∃ p, high A i p) →
      (∃ m, IsLeast {n | ∃ E, 0 ∉ E ∧ Determines A H E ∧ E.card = n} m ∧
        IsLeast {n | ∃ U : Finset (D → ℕ), (∀ w ∈ U, shared A H w) ∧ total A H U = n} m ∧
        m ≤ Fintype.card I * Fintype.card D ∧ (Fintype.card D = 2 → m = 2*Fintype.card I)) ∧
      (∃ c, IsLeast {n | ∃ E, 0 ∉ E ∧ Forces A H E ∧ E.card = n} c ∧
        IsLeast {n | ∃ U : Finset (D → ℕ), (∀ w ∈ U, shared A H w) ∧ joint A H U = n} c ∧
        c ≤ Fintype.card I * (Fintype.card D+1)) ∧
      (∃ P : Finset (D → ℕ), (∀ p ∈ P, shared A H p) ∧
        (∀ C, (part A H P C).card ≤ dim (group A H C)) ∧
        ∀ U : Finset (D → ℕ), (∀ w ∈ U, shared A H w) →
          ∃ V ⊆ P, V.card ≤ U.card ∧ (∀ i, dim (active A H U i) ≤ dim (active A H V i)) ∧
            total A H V ≤ total A H U ∧ joint A H V ≤ joint A H U) := by
  refine ⟨Switch.test,?_⟩
  refine ⟨fun A ha => ⟨cleanDet (pair_law A) (pair_count A ha),
    fun rat => ⟨dim_equal A ha rat,rational_count A ha rat⟩⟩,
    fun I _ _ => attain_maxima I D,?_⟩
  intro I _ A H law ha
  obtain ⟨⟨m,a,b⟩,⟨c,d,e⟩⟩ := shared_counts law ha
  obtain ⟨⟨E,_,det,k⟩,⟨F,_,force,l⟩⟩ := maxima A H law ha
  refine ⟨⟨m,cleanDet law a,b,(a.2 ⟨E,det,rfl⟩).trans k,
    fun hd => (cleanDet law a).unique (plane hd law ha)⟩,
    ⟨c,cleanJoint law ha d,e,(d.2 ⟨F,force,rfl⟩).trans l⟩,?_⟩
  obtain ⟨P,hP,hg,h⟩ := finite_pool A H law
  refine ⟨P,hP,hg,fun U good => ?_⟩
  obtain ⟨V,s,v,r⟩ := h U good
  refine ⟨V,s,v,r,Nat.add_le_add v (sum_le_sum ?_),Nat.add_le_add v (sum_le_sum ?_)⟩
  · intro i _
    have g := r i
    have := dim_bound (active A H V i)
    unfold payment
    split <;> split <;> omega
  intro i _
  exact Nat.add_le_add_right (Nat.sub_le_sub_left (r i) _) _

#print axioms measurement_counts
end Graviterra.Ties
end
