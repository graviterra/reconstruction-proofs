module
public import TetraStereo.InfiniteTwo
/-! # Graviterra · A marker-free three-layer menu for arbitrary rational coefficients

Michael J Reale, Ph.D. and ChatGPT Astra (AI).
-/
@[expose] public noncomputable section
open Finset
open scoped Classical
namespace Graviterra.Capped.Depth
variable {I J A B : Type} {P N : J → Set I} {Q L : B → Set A} {p : List ℕ}
variable {l T Y m n : ℕ}

namespace Triple
variable {r q : ℕ}
abbrev Row (r q : ℕ) := Fin q ⊕ Option (Fin r)
abbrev Col (r q : ℕ) := Option (Option (Fin q × Fin r))

def gain : Col r q → Set (Row r q)
  | none => {a | Sum.isLeft a}
  | some none => {Sum.inr none}
  | some (some j) => {a | (a.isLeft ∧ a ≠ Sum.inl j.1) ∨ a = Sum.inr (some j.2)}

def loss : Col r q → Set (Row r q)
  | none => ∅
  | some none => {a | a ≠ Sum.inr none}
  | some (some j) => {Sum.inl j.1}

abbrev deck (r : ℕ) (hq : 0 < q) : Deck where
  rows := Row r q
  cols := Col r q
  P := gain
  N := loss
  dis := by
    rintro (_|(_|⟨a,b⟩))
    · simp [loss]
    · exact Set.disjoint_left.mpr (by simp [gain,loss])
    · exact Set.disjoint_left.mpr (by simp [gain,loss])
  gain := by
    rintro (_|(_|⟨a,b⟩))
    · exact ⟨Sum.inl ⟨0,hq⟩,rfl⟩
    · exact ⟨Sum.inr none,rfl⟩
    · exact ⟨Sum.inr (some b),Or.inr rfl⟩
  anti := by
    let t : Fin q := ⟨0,hq⟩
    rintro (_|(_|⟨a,b⟩)) (_|(_|⟨i,j⟩)) h
    · exact Set.Subset.rfl
    · have := h (show Sum.inl t ∈ gain (r:=r) none from rfl)
      simp [gain] at this
    · have := h (show Sum.inl i ∈ gain (r:=r) none from rfl)
      simp [gain] at this
    · have := h (show Sum.inr none ∈ gain (r:=r) (q:=q) (some none) from rfl)
      simp [gain] at this
    · exact Set.Subset.rfl
    · have := h (show Sum.inr none ∈ gain (r:=r) (q:=q) (some none) from rfl)
      simp [gain] at this
    · have := h (show Sum.inr (some b) ∈ gain (some (some (a,b))) from Or.inr rfl)
      simp [gain] at this
    · have := h (show Sum.inr (some b) ∈ gain (some (some (a,b))) from Or.inr rfl)
      simp [gain] at this
    · have hb := h (show Sum.inr (some b) ∈ gain (some (some (a,b))) from Or.inr rfl)
      simp [gain] at hb
      subst j
      by_cases e : i = a
      · subst i; exact Set.Subset.rfl
      have := h (show Sum.inl i ∈ gain (some (some (a,b))) from Or.inl ⟨rfl,by simp [e]⟩)
      simp [gain] at this
  bridge := by
    let t : Fin q := ⟨0,hq⟩
    rintro (_|(_|⟨a,b⟩)) (_|(_|⟨i,j⟩)) h
    · exact Set.empty_subset _
    · exact (Set.disjoint_left.mp h (show Sum.inl t ∈ gain (r:=r) none from rfl)
        (by simp [loss])).elim
    · exact (Set.disjoint_left.mp h (show Sum.inl i ∈ gain (r:=r) none from rfl) rfl).elim
    · exact Set.empty_subset _
    · exact Set.Subset.rfl
    · simp [loss]
    · exact Set.empty_subset _
    · exact (Set.disjoint_left.mp h (show Sum.inr (some b) ∈ gain (some (some (a,b)))
        from Or.inr rfl) (by simp [loss])).elim
    · by_cases e : i = a
      · subst i;exact Set.Subset.rfl
      exact (Set.disjoint_left.mp h (show Sum.inl i ∈ gain (some (some (a,b)))
        from Or.inl ⟨rfl,by simp [e]⟩) rfl).elim

end Triple
end Graviterra.Capped.Depth
