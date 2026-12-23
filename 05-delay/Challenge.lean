module

public import Mathlib.Analysis.Convex.StdSimplex

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Powerset

@[expose] public section

/-!
# Sharp common margin for pairwise exclusions

Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI)

The weight on a pair gives the maximum prohibited length minus one.
A word is a vector of natural multiplicities, allowing repeated probes.
The recursion on vertex ranks counts increasing paths including singletons.

The conclusion gives an optimal order, its explicit gain table and its
unit-score word. Normalizing that word attains the best simultaneous
margin. Against any competing table, a single distribution on vertices
certifies the bound for all probes at once. The integer conclusions
distinguish strict wins with row-constant positive gains from prescribed
absolute targets on arbitrary tables.
-/

namespace Graviterra.Delay
open scoped Classical
universe u

theorem graph_margin (I : Type u) [Fintype I] [Nonempty I]
    (q : I → I → ℕ) (symm : ∀ i j, q i j = q j i) (diag : ∀ i, q i i = 0) :
    let counts (f a : I → ℕ) :=
      ∀ i, a i = 1 + ∑ j, if f j < f i then q i j * a j else 0
    let legal (J : Type u) [Fintype J] (g : I → J → ℝ) :=
      (∀ i j, g i j ≤ 1) ∧
      (∀ i k j, 0 < g i j → 0 < g k j → i = k) ∧
      (∀ i k, i ≠ k → ∀ w : J → ℕ, (∑ j, w j) ≤ q i k + 1 →
        (∑ j, g i j * (w j : ℝ)) ≤ 0 ∨ (∑ j, g k j * (w j : ℝ)) ≤ 0)
    let uniform (J : Type u) (g : I → J → ℝ) :=
      ∀ i, ∃ c : ℝ, 0 < c ∧ ∀ j, 0 < g i j → g i j = c
    let simplex (J : Type u) [Fintype J] : Set (J → ℝ) :=
      { p | (∀ j, 0 ≤ p j) ∧ ∑ j, p j = 1 }
    ∃ f a : I → ℕ, Function.Injective f ∧ counts f a ∧
      (∀ t b : I → ℕ, Function.Injective t → counts t b → (∑ i, a i) ≤ ∑ i, b i) ∧
      let P := ∑ i, a i
      let g₀ (i j : I) : ℝ := (if i = j then 1 else 0) -
        (if f j < f i then (q i j : ℝ) else 0)
      let p₀ (j : I) := (a j : ℝ) / (P : ℝ)
      0 < P ∧ legal I g₀ ∧ uniform I g₀ ∧
      (∀ i, ∑ j, g₀ i j * (a j : ℝ) = 1) ∧
      (∀ w : I → ℕ, (∀ i, 0 < ∑ j, g₀ i j * (w j : ℝ)) → ∀ i, a i ≤ w i) ∧
      p₀ ∈ simplex I ∧
      (∀ i, ∑ j, g₀ i j * p₀ j = 1 / (P : ℝ)) ∧
      ∀ (J : Type u) [Fintype J] (g : I → J → ℝ), legal J g →
        (∀ p ∈ simplex J, ∀ δ : ℝ,
          (∀ i, δ ≤ ∑ j, g i j * p j) → δ ≤ 1 / (P : ℝ)) ∧
        (∃ π ∈ simplex I, ∀ j, (∑ i, π i * g i j) ≤ 1 / (P : ℝ)) ∧
        (uniform J g → ∀ w : J → ℕ,
          (∀ i, 0 < ∑ j, g i j * (w j : ℝ)) → P ≤ ∑ j, w j) ∧
        (∀ (w : J → ℕ) (t : ℕ),
          (∀ i, (t : ℝ) ≤ ∑ j, g i j * (w j : ℝ)) → t * P ≤ ∑ j, w j) := by
  sorry

end Graviterra.Delay

/-! The remaining results concern strict wins with no row-uniformity hypothesis.
Odd cycles have the minimum turn cost. For a clique with one heavier edge,
its excess is paid once. The universal problem is equivalent both to its
priced version and to bounded gaps in fixed sizes. The marking criterion
replaces real gains by a finite family of integer balance tests. -/

noncomputable section
namespace Replication.GraphMargin
open Finset
universe u v
section
variable {I : Type*} [Fintype I]

structure Graph (I : Type*) where
  q : I → I → ℕ
  symm : ∀ i j, q i j = q j i
  diag : ∀ i, q i i = 0

end
section
variable {I J : Type*} [Fintype I] [Fintype J]
structure Legal (G : Graph I) (g : I → J → ℝ) : Prop where
  cap : ∀ i j, g i j ≤ 1
  single : ∀ i k j, 0 < g i j → 0 < g k j → i = k
  block : ∀ i k, i ≠ k → ∀ w : J → ℕ, (∑ j, w j) ≤ G.q i k + 1 →
    (∑ j, g i j * (w j:ℝ)) ≤ 0 ∨ (∑ j, g k j * (w j:ℝ)) ≤ 0

end
section
variable {I : Type u} [Fintype I]
def paths (G : Graph I) (f : I → ℕ) (i : I) : ℕ :=
  1 + ∑ j, if _h : f j < f i then G.q i j * paths G f j else 0
termination_by f i

def Cheapest (G : Graph I) (f : I → ℕ) : Prop :=
  Function.Injective f ∧ ∀ t : I → ℕ, Function.Injective t →
    ∑ i, paths G f i ≤ ∑ i, paths G t i

omit [Fintype I] in
def ordered (G : Graph I) (f : I → ℕ) (i j : I) : ℝ :=
  if f j < f i then G.q i j else 0

end
section
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
def gains (L : I → I → ℝ) (i j : I) : ℝ := (if i = j then 1 else 0) - L i j

end

section
variable {n : ℕ}
def OddCycle (G : Graph (Fin (2*n+3))) : Prop :=
  ∀ i j, 0 < G.q i j ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
    (i.val = 2*n+2 ∧ j.val = 0) ∨ (j.val = 2*n+2 ∧ i.val = 0)

end

theorem odd_cycle_delay {n : ℕ} (G : Graph (Fin (2*n+3))) (h : OddCycle G) :
    ∃ (m a b : Fin (2*n+3)) (f : Fin (2*n+3) → ℕ),
      a ≠ b ∧ 0 < G.q m a ∧ 0 < G.q m b ∧
      (∀ i j k, j ≠ k → 0 < G.q i j → 0 < G.q i k →
        G.q m a * G.q m b ≤ G.q i j * G.q i k) ∧
      Cheapest G f ∧
      2 * (∑ i, paths G f i) = 2 * (2*n+3) + (∑ i, ∑ j, G.q i j) +
        2 * (G.q m a * G.q m b) ∧
      Legal G (gains (ordered G f)) ∧
      (∀ i, ∑ j, gains (ordered G f) i j * (paths G f j : ℝ) = 1) ∧
      ∀ {J : Type v} [Fintype J] (g : Fin (2*n+3) → J → ℝ), Legal G g → ∀ w : J → ℕ,
        (∀ i, 0 < ∑ j, g i j * (w j : ℝ)) → (∑ i, paths G f i) ≤ ∑ j, w j := by
  sorry

open scoped Classical
section
variable {I : Type u} [Fintype I]
theorem heavy_edge_delay (G : Graph I) (a b : I) (q z : ℕ) (ne : a ≠ b) (pos : 0 < q)
    (up : G.q b a = q + z)
    (same : ∀ i j, i ≠ j → ¬(i = b ∧ j = a) → ¬(i = a ∧ j = b) → G.q i j = q) :
    ∃ f : I → ℕ, Cheapest G f ∧
      (∑ i, paths G f i) = (∑ k ∈ range (Fintype.card I), (q+1)^k) + z ∧
      Legal G (gains (ordered G f)) ∧
      (∀ i, ∑ j, gains (ordered G f) i j * (paths G f j : ℝ) = 1) ∧
      ∀ {J : Type v} [Fintype J] (g : I → J → ℝ), Legal G g → ∀ w : J → ℕ,
        (∀ i, 0 < ∑ j, g i j * (w j : ℝ)) → (∑ i, paths G f i) ≤ ∑ j, w j := by
  sorry

end
section
variable {I : Type*} [Fintype I]
def loaded (G : Graph I) (r : I → ℕ) (f : I → ℕ) (i : I) : ℕ :=
  (1 + r i) + ∑ j, if _h : f j < f i then G.q i j * loaded G r f j else 0
termination_by f i

end
section
variable {I J : Type*} [Fintype I] [Fintype J]
def hits (g : I → J → ℝ) (w : J → ℕ) (i : I) : ℕ :=
  ∑ j, if 0 < g i j then w j else 0

def Gap (I J : Type*) [Fintype I] [Fintype J] (L : ℕ) : Prop :=
  ∃ (G : Graph I) (g : I → J → ℝ) (w : J → ℕ),
    Legal G g ∧ (∀ i, 0 < ∑ j, g i j * (w j : ℝ)) ∧
      ∀ f : I → ℕ, Function.Injective f → (∑ j, w j) + L < ∑ i, paths G f i

end
def OrderLower : Prop :=
  ∀ (I : Type u) (J : Type v) [Fintype I] [Fintype J] (G : Graph I)
    (g : I → J → ℝ), Legal G g → ∀ w : J → ℕ,
    (∀ i, 0 < ∑ j, g i j * (w j : ℝ)) →
    ∃ f : I → ℕ, Function.Injective f ∧ (∑ i, paths G f i) ≤ ∑ j, w j

def PricedLower : Prop :=
  ∀ (I : Type u) (J : Type v) [Fintype I] [Fintype J] (G : Graph I)
    (r c : I → ℕ) (g : I → J → ℝ), Legal G g → ∀ w : J → ℕ,
    (∀ i, (r i : ℝ) < ∑ j, g i j * (w j : ℝ)) →
    ∃ f : I → ℕ, Function.Injective f ∧
      (∑ i, c i * loaded G r f i) ≤ ∑ i, c i * hits g w i

def BoundedGaps : Prop :=
  ∀ (I : Type u) (J : Type v) [Fintype I] [Fintype J], ∃ L, ¬ Gap I J L

theorem order_iff_priced : OrderLower.{u,v} ↔ PricedLower.{u,v} := by
  sorry

theorem order_iff_bounded : OrderLower.{u,v} ↔ BoundedGaps.{u,v} := by
  sorry

theorem gap_dichotomy : OrderLower.{u,v} ∨
    ∃ (I : Type u) (J : Type v) (_fi : Fintype I) (_fj : Fintype J), ∀ L, Gap I J L := by
  sorry

namespace DelayCover
variable {I : Type u} [Fintype I] (G : Graph I) {n : ℕ}

def words (n : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ => range ((∑ i, ∑ k, G.q i k) + 2)).filter fun w =>
    0 < (∑ j, w j) ∧ ∃ i k, i ≠ k ∧ (∑ j, w j) ≤ G.q i k + 1

def covers (n : ℕ) : Finset (I → Finset (Fin n → ℕ)) :=
  (Fintype.piFinset fun _ => (words G n).powerset).filter fun D =>
    ∀ i k, i ≠ k → ∀ w ∈ words G n, (∑ j, w j) ≤ G.q i k + 1 → w ∈ D i ∨ w ∈ D k

def Trade (D : Finset (Fin n → ℕ)) : Prop :=
  ∃ s : Finset D, s.card ≤ n ∧ ∃ (b : D → ℕ) (m : ℕ), 0 < m ∧
    ∀ j, ∑ w ∈ s, w.val j * b w = m

theorem unrestricted_iff {m : ℕ} {K : Type u} [Fintype K] (A : Graph K) (f : K → ℕ) (hf : Cheapest A f)
    (cost : (∑ i, paths A f i) = m+1) (hn : 0 < m) :
    (∀ {J : Type v} [Fintype J] (g : K → J → ℝ), Legal A g →
      ∀ w : J → ℕ, (∀ i, 0 < ∑ j, g i j * (w j : ℝ)) →
        (∑ i, paths A f i) ≤ ∑ j, w j) ↔
      ∀ D ∈ covers A m, ∃ i, Trade (D i) := by
  sorry

end DelayCover

end Replication.GraphMargin
end

namespace Graviterra.Delay
open Finset
/-- Every legal experiment on this pentagon requires at least 28 letters.
The lower bound is attained by a five-letter alphabet. -/
theorem pentagon :
    let q : Fin 5 → Fin 5 → ℕ :=
      ![![0,2,0,0,3], ![2,0,5,0,0], ![0,5,0,3,0], ![0,0,3,0,4], ![3,0,0,4,0]]
    let legal (J : Type) [Fintype J] (g : Fin 5 → J → ℝ) :=
      (∀ i j, g i j ≤ 1) ∧
      (∀ i k j, 0 < g i j → 0 < g k j → i = k) ∧
      (∀ i k, i ≠ k → ∀ w : J → ℕ, (∑ j, w j) ≤ q i k + 1 →
        (∑ j, g i j * (w j : ℝ)) ≤ 0 ∨ (∑ j, g k j * (w j : ℝ)) ≤ 0)
    (∃ (g : Fin 5 → Fin 5 → ℝ) (w : Fin 5 → ℕ), legal (Fin 5) g ∧
      (∑ j, w j) = 28 ∧ ∀ i, ∑ j, g i j * (w j : ℝ) = 1) ∧
    (∀ (J : Type) [Fintype J] (g : Fin 5 → J → ℝ), legal J g →
      ∀ w : J → ℕ, (∀ i, 0 < ∑ j, g i j * (w j : ℝ)) → 28 ≤ ∑ j, w j) := by
  sorry

end Graviterra.Delay
