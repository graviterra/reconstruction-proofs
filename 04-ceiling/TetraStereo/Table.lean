module
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
/-!
# Graviterra · Finite certificates for the signed cubes
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

The tables are extracted from the reconstruction archive's ceiling.py.
Every certificate below is checked using decidable propositions on finite types.
-/

namespace Graviterra.Ceiling
abbrev Head := Fin 5 → ℤ
abbrev Label := Fin 36
def dot (h x : Head) := h 0*x 0 + h 1*x 1 + h 2*x 2 + h 3*x 3 + h 4*x 4
def p : Fin 36 → Head := ![
  ![1, 1, 1, 0, 0],
  ![1, 1, 2, 0, 0],
  ![2, 1, 3, 1, 1],
  ![1, 2, 2, 2, 2],
  ![0, 1, 2, 0, 0],
  ![1, 2, 1, 1, 1],
  ![0, 2, 1, 1, 1],
  ![0, 2, 2, 1, 1],
  ![1, 1, 2, 1, 1],
  ![2, 1, 2, 1, 1],
  ![1, 2, 1, 0, 0],
  ![0, 2, 3, 0, 0],
  ![0, 3, 1, 2, 2],
  ![1, 1, 1, 1, 1],
  ![1, 1, 1, 1, 0],
  ![1, 1, 2, 1, 0],
  ![1, 2, 2, 2, 1],
  ![1, 2, 2, 1, 0],
  ![1, 1, 1, 0, 1],
  ![0, 2, 1, 1, 2],
  ![1, 1, 2, 0, 1],
  ![0, 2, 1, 0, 1],
  ![0, 2, 2, 1, 2],
  ![0, 2, 2, 0, 1],
  ![2, 1, 2, 1, 2],
  ![1, 2, 1, 1, 2],
  ![2, 1, 2, 0, 1],
  ![1, 2, 1, 0, 1],
  ![0, 3, 1, 2, 3],
  ![2, 1, 3, 1, 2],
  ![1, 2, 2, 1, 1],
  ![0, 2, 1, 0, 2],
  ![0, 2, 2, 0, 2],
  ![2, 1, 2, 0, 2],
  ![0, 1, 1, 0, 1],
  ![0, 2, 3, 0, 1]]
def panel : Fin 22 → Head := ![
  ![3, 4, -2, -2, -1],
  ![0, 2, -1, 1, 0],
  ![1, 2, -1, 1, -1],
  ![2, 2, -1, -2, 0],
  ![4, 3, -1, -4, 0],
  ![-1, 1, 0, 0, 1],
  ![-1, 2, 0, 0, 0],
  ![0, 0, 0, 0, 1],
  ![0, 0, 0, 1, 0],
  ![0, 1, 0, -1, 0],
  ![1, 0, 0, -1, 1],
  ![1, 0, 0, 0, 0],
  ![1, 2, 0, 0, -2],
  ![-1, 0, 1, 0, 0],
  ![0, 2, 1, -2, -1],
  ![1, -1, 1, -1, 2],
  ![1, -1, 1, 0, 1],
  ![-1, 0, 2, -1, 0],
  ![-1, 0, 2, 1, -1],
  ![4, -3, 2, -2, 6],
  ![-1, -1, 3, -1, 1],
  ![-1, -1, 3, 0, 0]]
def face : Fin 36 → Head := ![
  ![-2, 1, 1, 1, 2],
  ![-1, 3, -1, 2, 2],
  ![-2, 6, -1, 0, 1],
  ![6, 8, -1, -9, -1],
  ![8, 10, -5, -2, 0],
  ![-4, -2, 9, -2, 1],
  ![8, -5, 4, -4, 10],
  ![8, 5, -2, -7, 1],
  ![5, 7, -3, -5, -1],
  ![-3, 4, 1, -1, 1],
  ![3, -7, 11, -3, 11],
  ![6, -3, 2, -2, 8],
  ![5, -1, 9, -8, 5],
  ![-2, 3, 4, -4, -1],
  ![-2, 0, 7, -5, 6],
  ![2, 4, -1, -4, 3],
  ![7, 6, -2, -8, 1],
  ![6, -4, 3, -4, 10],
  ![-2, 0, 3, 2, -1],
  ![2, 2, 0, 0, -2],
  ![1, 4, -2, 3, -1],
  ![2, -1, 1, 1, 1],
  ![11, 11, -4, -8, -3],
  ![1, 0, 0, 1, 0],
  ![-1, 7, 2, -3, -3],
  ![-4, -1, 8, 0, -1],
  ![-3, 5, 0, 2, 1],
  ![-3, -1, 6, 2, -1],
  ![4, 6, 5, -7, -3],
  ![4, 13, -4, -1, -4],
  ![0, 0, 0, 0, 0],
  ![1, 2, 2, 2, -3],
  ![3, 4, -1, 2, -3],
  ![-1, 8, 1, 4, -4],
  ![3, 4, -1, 2, -3],
  ![2, 2, -1, 2, -1]]
def separate : Fin 36 → Head := ![
  ![-9, -9, 0, 0, 0],
  ![-9, -9, 0, 0, 0],
  ![-9, -9, 0, 0, 0],
  ![-9, -9, 0, 0, 0],
  ![-9, -9, 0, 0, 0],
  ![-9, -9, 0, 0, 0],
  ![-9, -9, 0, 0, 0],
  ![-9, -9, 0, 0, 0],
  ![-9, -9, 0, 0, 0],
  ![-9, -9, 0, 0, 0],
  ![-9, -9, 0, 0, 0],
  ![-9, -9, 0, 0, 0],
  ![-9, -9, 0, 0, 0],
  ![-9, -9, 0, 0, 0],
  ![-9, -9, 0, 0, 0],
  ![-9, -9, 0, 0, 0],
  ![-9, -9, 0, 0, 0],
  ![-9, -9, 0, 0, 0],
  ![-19, 11, 0, 0, 0],
  ![1, 1, 10, 40, -30],
  ![-19, 11, 0, 0, 0],
  ![-9, -9, 0, 0, 0],
  ![-9, -9, 0, 0, 0],
  ![1, 21, -10, 0, -30],
  ![-9, -9, 0, 0, 0],
  ![-9, -9, 0, 0, 0],
  ![-9, -9, 0, 0, 0],
  ![-9, -9, 0, 0, 0],
  ![-9, -9, 0, 0, 0],
  ![-9, -9, 0, 0, 0],
  ![-9, -9, 0, 0, 0],
  ![-9, -9, 0, 0, 0],
  ![-9, -9, 0, 0, 0],
  ![-9, -9, 0, 0, 0],
  ![1, 1, 0, 0, -10],
  ![1, 1, 0, 0, -10]]
def height : Fin 36 → Head := ![
  ![11, 11, 0, 0, 0],
  ![11, 11, 0, 0, 0],
  ![11, 11, 0, 0, 0],
  ![11, 11, 0, 0, 0],
  ![11, 11, 0, 0, 0],
  ![11, 11, 0, 0, 0],
  ![11, 11, 0, 0, 0],
  ![11, 11, 0, 0, 0],
  ![11, 11, 0, 0, 0],
  ![11, 11, 0, 0, 0],
  ![11, 11, 0, 0, 0],
  ![11, 11, 0, 0, 0],
  ![11, 11, 0, 0, 0],
  ![11, 11, 0, 0, 0],
  ![11, 11, 0, 0, 0],
  ![11, 11, 0, 0, 0],
  ![11, 11, 0, 0, 0],
  ![11, 11, 0, 0, 0],
  ![11, 11, 0, 0, 0],
  ![1, 21, 10, -10, 0],
  ![11, 11, 0, 0, 0],
  ![11, 11, 0, 0, 0],
  ![11, 11, 0, 0, 0],
  ![1, 21, -10, 0, 10],
  ![11, 11, 0, 0, 0],
  ![11, 11, 0, 0, 0],
  ![11, 11, 0, 0, 0],
  ![11, 11, 0, 0, 0],
  ![11, 11, 0, 0, 0],
  ![11, 11, 0, 0, 0],
  ![81, 61, 0, -70, -10],
  ![11, 11, 0, 0, 0],
  ![11, 11, 0, 0, 0],
  ![11, 11, 0, 0, 0],
  ![1, 1, 0, 0, 10],
  ![1, 1, 0, 0, 10]]
def sign : Label → ℤ := ![1, 1, -1, 1, 1, 1, 1, 1, 1, 1, -1, 1, 1, 1, 1, 1, 1, -1, -1, 1, -1, 1, 1, 1, 1, 1, -1, -1, 1, -1, -1, 1, 1, -1, 1, 1]
def H : Head := ![6, 10, 3, -3, 1]
def L : Head := ![1, 1, 0, 0, 0]

def frozen (i : Label) : Prop := i = 4 ∨ i = 11
instance (i : Label) : Decidable (frozen i) := by unfold frozen; infer_instance
def allowed (i : Label) (t : Bool) : Prop :=
  if t then i.val < 34 ∧ ¬frozen i else i.val ≤ 30
instance (i : Label) (t : Bool) : Decidable (allowed i t) := by unfold allowed; infer_instance

set_option maxHeartbeats 12000000
set_option maxRecDepth 6000

theorem unary : ∀ i : Label,
    (sign i = 1 ∨ sign i = -1) ∧ dot (face i) (p i) = 0 ∧
    0 < dot (height i) (p i) ∧ 0 < dot L (p i) ∧
    (i.val < 30 → dot (separate i) (p i) < 0) ∧
    (i.val < 34 → 0 ≤ p i 0 ∧ p i 0 ≤ 2 ∧ 1 ≤ p i 1 ∧ p i 1 ≤ 3 ∧
      1 ≤ p i 2 ∧ p i 2 ≤ 3 ∧ 0 ≤ p i 3 ∧ p i 3 ≤ 2 ∧ 0 ≤ p i 4 ∧ p i 4 ≤ 3 ∧
      16 ≤ dot H (p i) ∧ dot H (p i) ≤ 30 ∧
      (dot H (p i) = 30 → 0 ≤ p i 4 - p i 3 ∧ (p i 4 = p i 3 → i = 30))) := by decide

theorem supporting : ∀ i : Label, i.val < 34 → ∀ j, 0 ≤ dot (panel j) (p i) := by decide

theorem faces : ∀ i j : Label, j.val < 34 →
    0 ≤ dot (face i) (p j) ∧
    (dot (face i) (p j) = 0 →
     (i ≠ 30 → ¬ frozen j → sign i = sign j) ∧
     (frozen i → frozen j) ∧
     (i ≠ j → 0 < dot (height i) (p j) ∧
        (¬frozen j → sign i = sign j → dot (height i) (p i) < dot (height i) (p j))) ∧
     (i.val < 30 → j.val ≤ 30 → i ≠ j → 0 < dot (separate i) (p j)) ∧
     (31 ≤ i.val → 30 ≥ j.val → i = 35 ∧ j = 4)) := by decide

theorem box : ∀ (a : Fin 3) (b c : Fin 3) (u : Fin 3) (v : Fin 4),
    let x : Head := ![(a.val:ℤ),b.val+1,c.val+1,u.val,v.val]
    dot H x ≤ 30 → (∀ j, 0 ≤ dot (panel j) x) → ∃ i : Label, ∀ j, x j = p i j := by decide

theorem unique_parity : ∀ t : Bool, ∀ i j, allowed i t → allowed j t →
    (∀ k, p i k % 2 = p j k % 2) → i = j := by decide

theorem parity : ∀ t : Bool, ∀ a b c u v : Fin 2,
    let r : Head := ![(a.val:ℤ),b.val,c.val,u.val,v.val]
    (t = false ∧ ∀ k, r k = 0) ∨
      ∃ i : Label, allowed i t ∧ ∀ k, r k = p i k % 2 := by decide
#print axioms faces
#print axioms box
#print axioms parity
end Graviterra.Ceiling
