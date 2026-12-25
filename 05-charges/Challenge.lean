module

public import Mathlib.Analysis.Convex.StdSimplex

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Powerset

@[expose] public section

noncomputable section
/-!
# Graviterra · Deterministic path orders for simultaneous hit capacities
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

In the activation lemma we index distinct positions by copies of the
individual probe types. Erasing charges away from edges can only decrease
the row sums, while the two charges on each tested edge stay fixed.
-/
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
variable {I J : Type*} [Fintype I] [Fintype J]
def hits (g : I → J → ℝ) (w : J → ℕ) (i : I) : ℕ :=
  ∑ j, if 0 < g i j then w j else 0

end
open scoped Classical
theorem activation_supported {I J : Type*} [Fintype I] [Fintype J]
    (G : Graph I) (g : I → J → ℝ) (hg : Legal G g)
    (w : J → ℕ) (hw : ∀ i, 0 < ∑ j, g i j * (w j : ℝ)) :
    ∃ (d : I → I → ℕ) (r : I → ℕ),
      let X (i : I) := 1 + ∑ j, d i j
      (∀ i j, G.q i j = 0 → d i j = 0) ∧
      (∀ i, X i ≤ hits g w i) ∧
      (∀ i j, 0 < G.q i j → r i ≠ r j) ∧
      ∀ i j, 0 < G.q i j → r i < r j →
        X i ≤ d i j + d j i ∧ G.q i j * (X i - d i j) ≤ d i j + d j i := by
  sorry

theorem singleton_delay {I : Type u} [Fintype I] (G : Graph I)
    (singleton : Fintype.card I = 1) (q : ℕ) :
    ∃ f : I → ℕ, Cheapest G f ∧ (∑ i, paths G f i) = 1 ∧
      (∑ i, paths G f i) = (∑ k ∈ range (Fintype.card I), (q+1)^k) ∧
      Legal G (gains (ordered G f)) ∧
      (∀ i, ∑ j, gains (ordered G f) i j * (paths G f j : ℝ) = 1) ∧
      ∀ {J : Type v} [Fintype J] (g : I → J → ℝ), Legal G g → ∀ w : J → ℕ,
        (∀ i, 0 < ∑ j, g i j * (w j : ℝ)) → (∑ i, paths G f i) ≤ ∑ j, w j := by
  sorry

/- The new supplement concerns deterministic orders. The path recursion
on the simple support includes all increasing paths, starting anywhere,
and counts one singleton at each row. -/
variable {I : Type u} [Fintype I]

def unitSupport (G : Graph I) : Graph I where
  q i j := min 1 (G.q i j)
  symm i j := by rw [G.symm]
  diag i := by simp [G.diag]

def HitFeasible (G : Graph I) (N : I → ℕ) : Prop :=
  ∃ (J : Type u) (_inst : Fintype J) (g : I → J → ℝ) (w : J → ℕ),
    Legal G g ∧ (∀ i, 0 < ∑ j, g i j * (w j : ℝ)) ∧ hits g w ≤ N

theorem activation_order {J : Type v} [Fintype J]
    (G : Graph I) (g : I → J → ℝ) (hg : Legal G g)
    (w : J → ℕ) (hw : ∀ i, 0 < ∑ j, g i j * (w j : ℝ)) :
    ∃ (f : I → ℕ) (e : I → I → ℕ), Function.Injective f ∧
      (∀ i j, G.q i j = 0 → e i j = 0) ∧
      (∀ i, paths (unitSupport G) f i + ∑ j, e i j ≤ hits g w i) ∧
      ∀ i j, f i < f j →
        e i j + e j i = (G.q i j - 1) * paths (unitSupport G) f i := by
  sorry

theorem support_all_prices {J : Type v} [Fintype J]
    (G : Graph I) (g : I → J → ℝ) (hg : Legal G g)
    (w : J → ℕ) (hw : ∀ i, 0 < ∑ j, g i j * (w j : ℝ)) :
    ∃ f : I → ℕ, Function.Injective f ∧
      ∀ c : I → ℕ, let a := paths (unitSupport G) f
        (∑ i, c i * a i) +
          (∑ i, ∑ j, if f i < f j then min (c i) (c j) * ((G.q i j - 1) * a i) else 0)
          ≤ ∑ i, c i * hits g w i := by
  sorry

theorem unit_hit_iff (G : Graph I) (unit : ∀ i j, G.q i j ≤ 1) (N : I → ℕ) :
    HitFeasible G N ↔ ∃ f : I → ℕ, Function.Injective f ∧ paths G f ≤ N := by
  sorry

theorem paths_antichain (G : Graph I) (f t : I → ℕ)
    (hf : Function.Injective f) (ht : Function.Injective t)
    (le : paths G f ≤ paths G t) :
    paths G f = paths G t ∧ ∀ i j, 0 < G.q i j → (f i < f j ↔ t i < t j) := by
  sorry

theorem paths_orientation_iff (G : Graph I) (f t : I → ℕ)
    (hf : Function.Injective f) (ht : Function.Injective t) :
    paths G f = paths G t ↔ ∀ i j, 0 < G.q i j → (f i < f j ↔ t i < t j) := by
  sorry

theorem unit_minimal_hits (G : Graph I) (unit : ∀ i j, G.q i j ≤ 1) (N : I → ℕ) :
    (HitFeasible G N ∧ ∀ M, HitFeasible G M → M ≤ N → N = M) ↔
      ∃ f : I → ℕ, Function.Injective f ∧ N = paths G f := by
  sorry

theorem weighted_hit_gap (t : ℕ) (ht : 2 ≤ t) :
    ∃ G : Graph (Fin 2), G.q 0 1 = 2*t-1 ∧
      HitFeasible G ![t,t+1] ∧
      (∀ N, HitFeasible G N → 2*t+1 ≤ N 0 + N 1) ∧
      ∀ f : Fin 2 → ℕ, Function.Injective f →
        ∃ i, 2*t ≤ paths G f i ∧ ![t,t+1] i < paths G f i := by
  sorry

end Replication.GraphMargin
