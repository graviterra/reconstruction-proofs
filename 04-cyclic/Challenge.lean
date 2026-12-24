module
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Graviterra · Stability and sharp cyclic bounds for determining panels
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

The numerical layer is followed by the determining-panel statements.
The additive binomial formula gives F(d,d)=2, so the endpoint d can
be included in the minimization and handles k=1 automatically.
-/

namespace Graviterra.Cyclic

def F (d p : ℕ) : ℕ :=
  let j := d / 2
  if d % 2 = 0 then (p-j).choose j + (p-j-1).choose (j-1)
  else 2 * (p-j-1).choose j

noncomputable def threshold (d k : ℕ) : ℕ := sInf {p | d ≤ p ∧ k+1 ≤ F d p}

variable {d j k t p q : ℕ}

theorem even (j p : ℕ) :
    F (2*j) p = (p-j).choose j + (p-j-1).choose (j-1) := by
  sorry

theorem odd (j p : ℕ) :
    F (2*j+1) p = 2 * (p-j-1).choose j := by
  sorry

theorem scaled_even (pos : 1 ≤ j) (le : 2*j ≤ p) :
    (p-j) * F (2*j) p = p * (p-j).choose j := by
  sorry

theorem endpoint (d : ℕ) : F d d = 2 := by
  sorry

theorem simplex (hd : 2 ≤ d) : F d (d+1) = d+1 := by
  sorry

theorem count_mono (d : ℕ) (le : p ≤ q) : F d p ≤ F d q := by
  sorry

theorem count_growth (hd : 2 ≤ d) (hp : d ≤ p) : F d p + 1 ≤ F d (p+1) := by
  sorry

theorem count_lower (hd : 2 ≤ d) (hp : d+1 ≤ p) : p ≤ F d p := by
  sorry

theorem threshold_one (d : ℕ) : threshold d 1 = d := by
  sorry

theorem specified (hd : 2 ≤ d) (k : ℕ) :
    d ≤ threshold d k ∧ k+1 ≤ F d (threshold d k) := by
  sorry

theorem inverse (hd : 2 ≤ d) :
    threshold d k ≤ p ↔ d ≤ p ∧ k+1 ≤ F d p := by
  sorry

theorem threshold_iff (hd : 2 ≤ d) (hk : 2 ≤ k) :
    threshold d k ≤ p ↔ d+1 ≤ p ∧ k+1 ≤ F d p := by
  sorry

theorem growth (hd : 2 ≤ d) (hk : 1 ≤ k) :
    threshold d (k+1) ≤ threshold d k + 1 := by
  sorry

theorem mono (hd : 2 ≤ d) (hk : 1 ≤ k) (le : k ≤ t) :
    threshold d k ≤ threshold d t := by
  sorry

theorem subadd (hd : 2 ≤ d) (hk : 1 ≤ k) (t : ℕ) :
    threshold d (k+t) ≤ threshold d k + t := by
  sorry

theorem upper (hd : 2 ≤ d) (hk : 1 ≤ k) : threshold d k ≤ d+k-1 := by
  sorry

theorem saturation (hd : 2 ≤ d) (hk : 2 ≤ k) (le : k ≤ d) :
    threshold d k = d+1 := by
  sorry

theorem search_bound (hd : 2 ≤ d) (hk : 2 ≤ k) : threshold d k ≤ max d k + 1 := by
  sorry

theorem planar_count (hp : 2 ≤ p) : F 2 p = p := by
  sorry

theorem planar (hk : 1 ≤ k) : threshold 2 k = k+1 := by
  sorry

theorem planar_inputs (hk : 1 ≤ k) :
    k + threshold 2 k = 2*k+1 ∧ min (k*2) (k + threshold 2 k) = 2*k := by
  sorry

theorem spatial_count (p : ℕ) : F 3 p = 2*(p-2) := by
  sorry

theorem spatial (hk : 1 ≤ k) : threshold 3 k = (k+6)/2 := by
  sorry

theorem middle_inputs (hd : 3 ≤ d) (hk : 2 ≤ k) :
    min (k*d) (k + threshold d k) = k + threshold d k := by
  sorry

theorem four_count (hp : 4 ≤ p) : 2 * F 4 p = p*(p-3) := by
  sorry

theorem four_inverse (k p : ℕ) :
    threshold 4 k ≤ p ↔ 4 ≤ p ∧ 2*(k+1) ≤ p*(p-3) := by
  sorry

theorem four_root (hk : 1 ≤ k) :
    Nat.sqrt (2*k) + 2 ≤ threshold 4 k ∧ threshold 4 k ≤ Nat.sqrt (2*k) + 3 := by
  sorry

theorem four_inputs (hk : 2 ≤ k) :
    k + Nat.sqrt (2*k) + 2 ≤ min (k*4) (k + threshold 4 k) ∧
      min (k*4) (k + threshold 4 k) ≤ k + Nat.sqrt (2*k) + 3 ∧
      2 * (k + F 4 (k+4) - 1) = k*k + 7*k + 2 := by
  sorry

theorem hundred :
    threshold 4 100 = 16 ∧ F 4 15 = 90 ∧ F 4 16 = 104 ∧ F 4 104 = 5252 ∧
    100 + threshold 4 100 = 116 ∧ 100 + F 4 (100+4) - 1 = 5351 ∧
    min (100*4) (100 + threshold 4 100) = 116 ∧ 100*4 = 400 := by
  sorry

theorem sandwich (hd : 2 ≤ d) (k : ℕ) :
    (k+d/2).choose (d/2) ≤ F d (k+d) ∧
      F d (k+d) ≤ 2 * (k+d/2).choose (d/2) := by
  sorry

theorem polynomial (hd : 2 ≤ d) (k : ℕ) :
    (k+1)^(d/2) ≤ (d/2).factorial * F d (k+d) ∧ F d (k+d) ≤ 2*(k+1)^(d/2) := by
  sorry

theorem threshold_order (hd : 2 ≤ d) (hk : 2 ≤ k) :
    k+1 ≤ 2 * (threshold d k - d + 1) ^ (d/2) ∧
      (threshold d k - d) ^ (d/2) ≤ (d/2).factorial * k := by
  sorry

theorem spare_order (hd : 2 ≤ d) (hk : 1 ≤ k) :
    k^(d/2) ≤ (d/2).factorial * (k + F d (k+d) - 1) ∧
      k + F d (k+d) - 1 ≤ (1 + 2*2^(d/2)) * k^(d/2) := by
  sorry

theorem spare_small (k : ℕ) : F 2 (k+2) - 1 = k+1 ∧ F 3 (k+3) - 1 = 2*k+1 := by
  sorry

end Graviterra.Cyclic

noncomputable section
namespace Graviterra.Capacity
open Finset
variable {I D : Type*} [Fintype I] [Fintype D]
def eval (x : D → ℝ) (p : D → ℕ) := ∑ j, (p j : ℝ) * x j
def covers (H : (D → ℕ) → ℝ) (E : Set (D → ℕ)) (B : Finset (D → ℝ)) :=
  (∀ x ∈ B, ∀ w ∈ E, eval x w ≤ H w) ∧ (∀ w ∈ E, ∃ x ∈ B, eval x w = H w)

def strictAt (A : Finset (D → ℝ)) (a : D → ℝ) (w : D → ℕ) :=
  ∀ x ∈ A, x ≠ a → eval x w < eval a w

end Graviterra.Capacity
namespace Graviterra.Facets
open Finset Graviterra.Capacity
open scoped Classical
variable {D : Type} [Fintype D]
variable {A : Finset (D → ℝ)} {E : Finset (D → ℕ)} {H : (D → ℕ) → ℝ}
set_option maxHeartbeats 900000

def Determines (H : (D → ℕ) → ℝ) (m : ℕ) (E : Finset (D → ℕ)) :=
  ∀ B : Finset (D → ℝ), B.card ≤ m → covers H E B → covers H Set.univ B

end Graviterra.Facets

namespace Graviterra.Cyclic
open Finset Graviterra.Capacity Graviterra.Facets
open scoped Classical
variable {D : Type} [Fintype D] [Nontrivial D]
    {A : Finset (D → ℝ)} {H : (D → ℕ) → ℝ} {E : Finset (D → ℕ)} {m n : ℕ}

theorem defect_bound (spare : A.card < m) (data : covers H Set.univ A)
    (exposed : ∀ a ∈ A, ∃ w, strictAt A a w ∧ ∀ j, 0 < w j)
    (ok : Determines H m E)
    (best : IsLeast {t | ∃ Q : Finset (D → ℕ), Determines H m Q ∧ Q.card = t} n)
    (U : Finset (D → ℝ)) (inside : U ⊆ A)
    (miss : ∀ a ∈ U, ∀ w ∈ E, strictAt A a w → ∃ j, w j = 0) :
    n + (m+1-A.card) * U.card ≤ E.card := by
  sorry

theorem capacity_gap (spare : A.card < m) (data : covers H Set.univ A)
    (exposed : ∀ a ∈ A, ∃ w, strictAt A a w ∧ ∀ j, 0 < w j)
    (ok : Determines H m E)
    (best : IsLeast {t | ∃ Q : Finset (D → ℕ), Determines H m Q ∧ Q.card = t} n)
    (near : E.card < n + (m+1-A.card)) : ∀ r, Determines H r E := by
  sorry

theorem gap_attained (hm : 2 ≤ m) (dim : Fintype.card D = m+1) :
    ∃ E : Finset (D → ℕ),
      IsLeast {t | ∃ Q : Finset (D → ℕ), Determines 0 m Q ∧ Q.card = t} (m+2) ∧
      E.card = (m+2)+m ∧ Determines 0 m E ∧ ¬ Determines 0 (m+1) E := by
  sorry

def UniformModel (D : Type) [Fintype D] (k n : ℕ) : Prop :=
  ∃ (A : Finset (D → ℝ)) (H : (D → ℕ) → ℝ) (E : Finset (D → ℕ)),
    A.card = k ∧ covers H Set.univ A ∧
    (∀ a ∈ A, ∃ w, strictAt A a w ∧ ∀ j, 0 < w j) ∧
    (∀ a ∈ A, ∀ j, ∃ z : ℕ, a j = z) ∧
    E.card = n ∧ (∀ r, Determines H r E) ∧
    ∀ m, k < m → ∀ Q : Finset (D → ℕ), Determines H m Q → n ≤ Q.card

theorem uniform_extrema (D : Type) [Fintype D] [Nontrivial D] {k : ℕ} (pos : 0 < k) :
    IsLeast {n | UniformModel D k n} (k + threshold (Fintype.card D) k) ∧
    IsGreatest {n | UniformModel D k n} (k + F (Fintype.card D) (k + Fintype.card D) - 1) := by
  sorry

theorem budget_frontier (D : Type) [Fintype D] [Nontrivial D] {k b : ℕ} (pos : 0 < k) :
    (∃ n ≤ b, UniformModel D k n) ↔
      k + Fintype.card D ≤ b ∧ k+1 ≤ F (Fintype.card D) (b-k) := by
  sorry

end Graviterra.Cyclic
