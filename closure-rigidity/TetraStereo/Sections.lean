module
public import TetraStereo.Spectrum

@[expose] public section
/-!
# Graviterra · Lower sections of a target
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/
namespace Graviterra.Rigidity
variable {V : Type}

def Covers (C : Set V → Set V) (i : V) (A : Set V) (n : ℕ) : Prop :=
  ∃ X : Fin n → Set V, (∀ p, i ∉ C (X p)) ∧ ∀ a ∈ A, ∃ p, a ∈ X p

def Compatible (C : Set V → Set V) (i : V) (A : Set V) (n : ℕ) : Prop :=
  ∃ X : Fin n → Set V, (∀ p, i ∉ C (X p)) ∧ (∀ a ∈ A, ∃ p, a ∈ X p) ∧
    ∀ p, A ⊆ C (insert i (X p))

def PairTest (C : Set V → Set V) : Prop :=
  ∀ i : V, ∀ A : Set V, Covers C i A 2 → Compatible C i A 2

def Obstructed (C : Set V → Set V) (i : V) (A : Set V) : Prop :=
  ∃ B : Set V, B ⊆ A ∧ B.Nonempty ∧ ∀ X : Set V, i ∉ C X →
    B ⊆ C (insert i X) → ∀ a ∈ B, a ∉ X

end Graviterra.Rigidity
