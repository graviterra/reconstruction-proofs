module

public import Mathlib.Analysis.Convex.StdSimplex

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Powerset

@[expose] public section

/-!
# Graviterra · Extremal weight placements and unbounded delay ratios on odd cycles
Michael J Reale, Ph.D. and ChatGPT Astra (AI)
-/
namespace Graviterra.Delay
open Finset
theorem consecutive_cycle :
    let q : Fin 5 → Fin 5 → ℕ :=
      ![![0,2,0,0,6], ![2,0,3,0,0], ![0,3,0,4,0], ![0,0,4,0,5], ![6,0,0,5,0]]
    let legal (J : Type) [Fintype J] (g : Fin 5 → J → ℝ) :=
      (∀ i j, g i j ≤ 1) ∧
      (∀ i k j, 0 < g i j → 0 < g k j → i = k) ∧
      (∀ i k, i ≠ k → ∀ w : J → ℕ, (∑ j, w j) ≤ q i k + 1 →
        (∑ j, g i j * (w j : ℝ)) ≤ 0 ∨ (∑ j, g k j * (w j : ℝ)) ≤ 0)
    let w : Fin 5 → ℕ := ![1,3,14,1,12]
    (∃ g : Fin 5 → Fin 5 → ℝ, legal (Fin 5) g ∧
      (∑ j, w j) = 31 ∧ ∀ i, ∑ j, g i j * (w j : ℝ) = 1) ∧
    (∀ (J : Type) [Fintype J] (g : Fin 5 → J → ℝ), legal J g →
      ∀ w : J → ℕ, (∀ i, 0 < ∑ j, g i j * (w j : ℝ)) → 31 ≤ ∑ j, w j) := by
  sorry

/-- Every positive integer multiset of odd size at least three has exact
minimum and maximum strict delay over all cyclic placements. Ranks start at
zero. The maximizing arrangement places the largest remaining weight first,
then the smallest remaining weight, and repeats. -/
theorem odd_cycle_rearrangement (n : ℕ) (a : Fin (2*n+3) → ℕ)
    (ha : Monotone a) (pos : ∀ i, 0 < a i) :
    let s (i : Fin (2*n+3)) : Fin (2*n+3) :=
      ⟨(i.val+1) % (2*n+3), Nat.mod_lt _ (Nat.succ_pos _)⟩
    let q (p : Equiv.Perm (Fin (2*n+3))) (i j : Fin (2*n+3)) :=
      (if s i = j then a (p i) else 0) + (if s j = i then a (p j) else 0)
    let legal (p : Equiv.Perm (Fin (2*n+3))) (J : Type) [Fintype J]
        (g : Fin (2*n+3) → J → ℝ) :=
      (∀ i j, g i j ≤ 1) ∧
      (∀ i k j, 0 < g i j → 0 < g k j → i = k) ∧
      (∀ i k, i ≠ k → ∀ w : J → ℕ, (∑ j, w j) ≤ q p i k + 1 →
        (∑ j, g i j * (w j : ℝ)) ≤ 0 ∨ (∑ j, g k j * (w j : ℝ)) ≤ 0)
    let L := 2*n+3 + ∑ i, a i
    let b (r : Fin (n+1)) :=
      a ⟨r.val, Nat.lt_of_lt_of_le r.isLt (Nat.succ_le_succ (Nat.le_trans
        (Nat.le_mul_of_pos_left n (Nat.succ_pos 1)) (Nat.le_add_right _ 2)))⟩ *
      a ⟨2*n+1-r.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_succ_of_lt (Nat.lt_succ_self _))⟩
    ∃ (d : Equiv.Perm (Fin (2*n+3)) → ℕ) (z : Equiv.Perm (Fin (2*n+3))) (r : Fin (n+1)),
      (∀ i, (z i).val = if i.val % 2 = 0 then 2*n+2 - i.val / 2 else i.val / 2) ∧
      (∀ k, b r ≤ b k) ∧
      d (Equiv.refl _) = L + a ⟨0, Nat.succ_pos _⟩ * a ⟨1, Nat.succ_lt_succ (Nat.succ_pos _)⟩ ∧
      d z = L + b r ∧
      ∀ p, d (Equiv.refl _) ≤ d p ∧ d p ≤ d z ∧
        (∃ i, d p = L + a (p i) * a (p (s i))) ∧
        (∀ j, d p ≤ L + a (p j) * a (p (s j))) ∧
        (∃ (g : Fin (2*n+3) → Fin (2*n+3) → ℝ) (w : Fin (2*n+3) → ℕ),
          legal p _ g ∧ (∑ j, w j) = d p ∧ ∀ i, ∑ j, g i j * (w j : ℝ) = 1) ∧
        (∀ (J : Type) [Fintype J] (g : Fin (2*n+3) → J → ℝ), legal p J g →
          ∀ w : J → ℕ, (∀ i, 0 < ∑ j, g i j * (w j : ℝ)) → d p ≤ ∑ j, w j) := by
  sorry

/-- Placement alone can change the strict delay by more than any given
factor, even on five vertices. The two placements in each instance have
the same weight multiset, with two copies of m and three copies of m². -/
theorem unbounded_pentagon_ratio (R : ℕ) :
    let s (i : Fin 5) : Fin 5 := ⟨(i.val+1) % 5, Nat.mod_lt _ (Nat.succ_pos _)⟩
    let q (b : Fin 5 → ℕ) (i j : Fin 5) :=
      (if s i = j then b i else 0) + (if s j = i then b j else 0)
    let legal (b : Fin 5 → ℕ) (J : Type) [Fintype J] (g : Fin 5 → J → ℝ) :=
      (∀ i j, g i j ≤ 1) ∧
      (∀ i k j, 0 < g i j → 0 < g k j → i = k) ∧
      (∀ i k, i ≠ k → ∀ w : J → ℕ, (∑ j, w j) ≤ q b i k + 1 →
        (∑ j, g i j * (w j : ℝ)) ≤ 0 ∨ (∑ j, g k j * (w j : ℝ)) ≤ 0)
    let sharp (b : Fin 5 → ℕ) (d : ℕ) :=
      (∃ (g : Fin 5 → Fin 5 → ℝ) (w : Fin 5 → ℕ), legal b _ g ∧ (∑ j, w j) = d ∧
        ∀ i, ∑ j, g i j * (w j : ℝ) = 1) ∧
      (∀ (J : Type) [Fintype J] (g : Fin 5 → J → ℝ), legal b J g →
        ∀ w : J → ℕ, (∀ i, 0 < ∑ j, g i j * (w j : ℝ)) → d ≤ ∑ j, w j)
    ∃ m : ℕ, 0 < m ∧
      sharp ![m,m,m^2,m^2,m^2] (5+2*m+4*m^2) ∧
      sharp ![m^2,m,m^2,m,m^2] (5+2*m+3*m^2+m^3) ∧
      R * (5+2*m+4*m^2) < 5+2*m+3*m^2+m^3 := by
  sorry
end Graviterra.Delay
