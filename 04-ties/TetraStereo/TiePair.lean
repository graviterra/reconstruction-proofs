module
public import TetraStereo.TieCounts

/-!
# Graviterra · Exact measurement count for a pair of profiles
Michael J Reale, Ph.D. and ChatGPT Astra (AI)
-/

@[expose] public section
noncomputable section
namespace Graviterra.Ties
open Finset Capacity
variable {D : Type} [Fintype D] (A : Bool → D → ℝ)

def equalWords := {w | eval (A false) w = eval (A true) w}
def pairMax (w : D → ℕ) := max (eval (A false) w) (eval (A true) w)

lemma pair_law (p) : same A (pairMax A) p := by
  constructor
  · rintro (_|_)
    · exact le_max_left _ _
    exact le_max_right _ _
  rcases le_total (eval (A true) p) (eval (A false) p) with h|h
  · exact ⟨false,(max_eq_left h).symm⟩
  exact ⟨true,(max_eq_right h).symm⟩

lemma pair_shared (w) : shared A (pairMax A) w ↔ w ∈ equalWords A := by
  constructor
  · rintro ⟨i,j,n,e,f⟩
    cases i <;> cases j
    · exact (n rfl).elim
    · exact e.trans f.symm
    · exact f.trans e.symm
    exact (n rfl).elim
  intro e
  change eval (A false) w = eval (A true) w at e
  exact ⟨false,true,by decide,by simp [pairMax,e],by simp [pairMax,e]⟩

lemma pair_cost (U : Finset (D → ℕ)) (h : (U : Set (D → ℕ)) ⊆ equalWords A) :
    total A (pairMax A) U = U.card + 2 * payment (Fintype.card D) (dim (U : Set (D → ℕ))) := by
  have t (i : Bool) : active A (pairMax A) U i = (U : Set (D → ℕ)) := by
    ext w
    refine ⟨fun a => a.1,fun a => ⟨a,?_⟩⟩
    have e : eval (A false) w = eval (A true) w := h a
    cases i <;> simp [pairMax,e]
  simp [total,t]

lemma dimension_basis (U : Set (D → ℕ)) :
    ∃ S : Finset (D → ℕ), (S : Set (D → ℕ)) ⊆ U ∧ S.card = dim U ∧ dim (S : Set (D → ℕ)) = dim U := by
  obtain ⟨S,h,c,e⟩ := basis_words U
  have eq : vanish (S : Set (D → ℕ)) = vanish U :=
    le_antisymm (fun {x} hx => e x hx) (fun {_} hx w hw => hx w (h hw))
  have a := dimension (S : Set (D → ℕ))
  rw [eq] at a
  have := dimension U
  have := dim_le S
  exact ⟨S,h,by omega,by omega⟩

theorem pair_count [Nontrivial D] (ha : ∀ i, ∃ p, high A i p) :
    IsLeast {n | ∃ E, Determines A (pairMax A) E ∧ E.card = n}
      (min (2 * Fintype.card D) (2 * Fintype.card D - dim (equalWords A) + 2)) := by
  have law := pair_law A
  obtain ⟨m,best,prices⟩ := (shared_counts law ha).1
  have low : min (2 * Fintype.card D) (2 * Fintype.card D - dim (equalWords A) + 2) ≤ m := by
    obtain ⟨U,h,rfl⟩ := prices.1
    have sub : (U : Set (D → ℕ)) ⊆ equalWords A := fun w hw => (pair_shared A w).mp (h w hw)
    rw [pair_cost A U sub,payment]
    have a := dim_mono sub
    have b := dim_le U
    have c := dim_bound (equalWords A)
    split <;> omega
  have high : m ≤ min (2 * Fintype.card D) (2 * Fintype.card D - dim (equalWords A) + 2) := by
    have zero : m ≤ total A (pairMax A) ∅ := prices.2 ⟨∅,by simp,rfl⟩
    rw [pair_cost A _ (by simp),payment] at zero
    have a := dim_le (∅ : Finset (D → ℕ))
    rw [card_empty] at zero a
    obtain ⟨S,h,c,e⟩ := dimension_basis (equalWords A)
    have full : m ≤ total A (pairMax A) S :=
      prices.2 ⟨S,fun w hw => (pair_shared A w).mpr (h hw),rfl⟩
    rw [pair_cost A S h,c,e,payment] at full
    have d := dim_bound (equalWords A)
    split at zero <;> split at full <;> omega
  rw [← le_antisymm high low]
  exact best

#print axioms pair_count
end Graviterra.Ties
end
