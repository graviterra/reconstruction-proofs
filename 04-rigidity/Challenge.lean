module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max

/-! Graviterra · Rigidity at the first winning budget.
Michael J Reale, Ph.D. and ChatGPT Astra (AI).
-/

noncomputable section
open Finset
namespace Graviterra.Rigidity

public abbrev Point (k : ℕ) := ℤ × (Fin k → ℤ)
public abbrev Team (k : ℕ) := Finset (Fin k) ⊕ {S : Finset (Fin k) // 1 < S.card}

variable {k : ℕ}

@[expose] public def cube (S : Finset (Fin k)) : Point k :=
  (1,fun i => if i ∈ S then 1 else 0)

@[expose] public def second (S : Finset (Fin k)) (ne : S.Nonempty) : Point k :=
  (2,fun i => if i = S.min' ne then 1 else if i ∈ S then -1 else 0)

@[expose] public def contact : Team k → Point k
  | .inl S => cube S
  | .inr S => second S.val (card_pos.mp (Nat.lt_trans Nat.zero_lt_one S.property))

@[expose] public def first (j : Fin k) : Point k :=
  (2,fun i => if i = j then 1 else 0)

@[expose] public def cost (B : ℤ) (x : Point k) := B*x.1 + ∑ i, x.2 i

@[expose] public def Signs (g : Team k → Point k →+ ℝ) :=
  (∀ a, g a (contact a) ≤ 0) ∧
  (∀ a b, a ≠ b → 0 < g a (contact b)) ∧
  (∀ a i, 0 < g a (first i))



public theorem rigid (B : ℤ) (pos : 0 < B) (big : (k:ℤ) ≤ B)
    (g : Team k → Point k →+ ℝ) (sg : Signs g)
    (x : Point k) (r : 0 ≤ x.1) (affordable : cost B x ≤ 2*B+1) :
    (∀ a, 0 < g a x) ↔ ∃ i, x = first i := by
  sorry

public theorem expose (k : ℕ) :
    ∃ g : Team k → Point k →+ ℤ, (∀ a, g a (contact a) = 0) ∧
      (∀ a b, a ≠ b → 0 < g a (contact b)) ∧ (∀ a i, 0 < g a (first i)) := by
  sorry

public theorem strict_rows (k : ℕ) :
    ∃ g : Team k → Point k →+ ℤ, (∀ a, g a (contact a) < 0) ∧
      (∀ a b, a ≠ b → 0 < g a (contact b)) ∧ (∀ a i, 0 < g a (first i)) := by
  sorry

public abbrev Counts (k : ℕ) := Option (Fin k) → ℤ

@[expose] public def shift (B : ℤ) (i : Fin k) : ℤ :=
  if i.val = 0 then B - k else 1

@[expose] public def physical (B : ℤ) (x : Point k) : Counts k
  | none => x.1
  | some i => x.2 i + shift B i * x.1



public theorem count (k : ℕ) : Fintype.card (Team k)+k+1 = 2^(k+1) := by
  sorry

public theorem rank (B : ℤ) (k : ℕ) :
    LinearIndependent ℝ (fun j : Fin k => fun i => (physical B (first j) i : ℝ)) := by
  sorry

public theorem physical_rigid (B : ℤ) (pos : 0 < k) (big : (k:ℤ) ≤ B)
    (g : Team k → Counts k →+ ℝ)
    (own : ∀ a, g a (physical B (contact a)) ≤ 0)
    (other : ∀ a b, a ≠ b → 0 < g a (physical B (contact b)))
    (win : ∀ a i, 0 < g a (physical B (first i)))
    (p : Counts k) (nonneg : ∀ i, 0 ≤ p i) (cap : ∑ i, p i ≤ 2*B+1) :
    (∀ a, 0 < g a p) ↔ ∃ i, p = physical B (first i) := by
  sorry

public theorem sharp (B : ℤ) (pos : 0 < k) (big : (k:ℤ) ≤ B) :
    Fintype.card (Team k) = 2^(k+1)-(k+1) ∧
    LinearIndependent ℝ (fun j : Fin k => fun i => (physical B (first j) i : ℝ)) ∧
    (∀ j : Fin k, (∀ i, 0 ≤ physical B (first j) i) ∧
      ∑ i, physical B (first j) i = 2*B+1) ∧
    ∃ c : Option (Team k) → Option (Fin k) → ℕ,
      let score := fun a (p : Counts k) => ∑ i, (c a i:ℤ)*p i
      (∀ a, let p := physical B (contact a)
            (∀ i, 0 ≤ p i) ∧ 0 < ∑ i, p i ∧ ∑ i, p i ≤ 2*B ∧
            score none p < score (some a) p ∧
            ∀ b, b ≠ a → score (some b) p < score none p) ∧
      ∀ p : Counts k, (∀ i, 0 ≤ p i) → (∑ i, p i) ≤ 2*B+1 →
        ((∀ a, score (some a) p < score none p) ↔ ∃ i, p = physical B (first i)) := by
  sorry

end Graviterra.Rigidity
