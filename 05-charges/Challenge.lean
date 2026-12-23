module

public import Mathlib.Analysis.Convex.StdSimplex

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Powerset

@[expose] public section

noncomputable section
/-!
# Graviterra · Supported activation charges and singleton cliques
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

end Replication.GraphMargin
