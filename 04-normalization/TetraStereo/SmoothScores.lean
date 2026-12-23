module
public import TetraStereo.SmoothHull

/-!
# Graviterra · Integral exposure and strict winning words
Michael J Reale, Ph.D. and ChatGPT Astra (AI)
-/

@[expose] public section
namespace Graviterra.Models
open Replication.Descent
open Replication.Fourteen (P row dot val4 axis ones len length4)
set_option maxRecDepth 5000
set_option maxHeartbeats 4000000

def bezout : Fin 11 → P :=
  ![row (-2) 1 0 0, row (-1) (-1) 0 1, row (-1) 2 0 (-1), row 0 (-1) 1 0,
    row 0 0 (-1) 1, row 0 2 0 (-1), row 1 0 0 0, row (-1) 1 0 0, row 0 0 0 1,
    row 0 0 1 0, row 0 1 0 0]

theorem primitive (k : Fin 3) : Primitive q ∧
    ∀ i, Primitive (contact k i) ∧ Primitive (deficit k i) := by
  have witness : ∀ k i, (∃ j, dot (bezout j) (contact k i) = 1) ∧
      (∃ j, dot (bezout j) (deficit k i) = 1) := by decide
  refine ⟨⟨bezout 0,by rw [val4]; decide⟩,fun i => ?_⟩
  obtain ⟨⟨j,h⟩,⟨l,u⟩⟩ := witness k i
  exact ⟨⟨bezout j,(val4 _ _).trans h⟩,⟨bezout l,(val4 _ _).trans u⟩⟩

/-- An integral supporting form at each contact ray. -/
def gain : Fin 3 → Fin 14 → P :=
  ![![row 8 7 5 (-10),
    row 2 20 (-3) (-9),
    row 3 (-8) 6 0,
    row (-8) 0 14 (-8),
    row 0 (-7) 0 5,
    row (-3) 8 (-15) 9,
    row 1 9 (-16) 8,
    row (-1) (-3) (-4) 6,
    row 2 (-4) (-4) 6,
    row 3 (-2) 1 0,
    row (-10) 0 4 0,
    row (-2) (-10) 7 2,
    row 8 8 8 (-13),
    row (-10) 5 5 (-4)],
  ![row 8 7 5 (-10),
    row 1 17 3 (-12),
    row 3 (-8) 6 0,
    row (-8) 0 14 (-8),
    row 1 (-6) 0 4,
    row (-4) 5 (-9) 6,
    row 2 0 (-5) 4,
    row 0 (-2) (-4) 5,
    row 0 6 (-10) 5,
    row 4 (-4) 0 2,
    row (-10) 0 4 0,
    row (-2) (-10) 7 2,
    row 8 8 8 (-13),
    row (-10) 5 5 (-4)],
  ![row 8 7 5 (-10),
    row 2 13 9 (-15),
    row 3 (-8) 6 0,
    row (-8) 0 14 (-8),
    row 1 (-6) 0 4,
    row (-3) 1 (-3) 3,
    row (-1) 3 (-4) 2,
    row 2 (-2) (-8) 8,
    row 3 2 (-8) 5,
    row 6 (-4) (-4) 5,
    row (-10) 0 4 0,
    row (-2) (-10) 7 2,
    row 8 8 8 (-13),
    row (-10) 5 5 (-4)]]

lemma zero (k : Fin 3) (i : Fin 14) : value (gain k i) (contact k i) = 0 := by
  rw [val4]
  revert k i
  decide

lemma cross (k : Fin 3) (i j : Fin 14) (e : i ≠ j) : 0 < value (gain k i) (contact k j) := by
  rw [val4]
  revert k i j
  decide

lemma win_q (k : Fin 3) : Strict (gain k) q := by
  intro i
  rw [val4]
  revert k i
  decide

theorem exposure (k : Fin 3) :
    ∃ g : Fin 14 → P, (∀ i, value (g i) (contact k i) = 0) ∧
      (∀ i j, i ≠ j → 0 < value (g i) (contact k j)) ∧ Strict g q :=
  ⟨gain k,zero k,cross k,win_q k⟩

lemma weak (k : Fin 3) (x : P) (hx : x ∈ D k) (i : Fin 14) : 0 ≤ value (gain k i) x := by
  rcases decompose hx with ⟨j,rfl⟩|rfl|rfl
  · by_cases h : i = j
    · subst j; exact (zero k i).ge
    exact (cross k i j h).le
  · exact (win_q k i).le
  simp [value]

lemma only (k : Fin 3) (x : P) (hx : x ∈ D k) (good : Strict (gain k) x) : x = q := by
  rcases decompose hx with ⟨i,rfl⟩|rfl|rfl
  · exact ((good i).ne' (zero k i)).elim
  · rfl
  · have := good 0
    simp [value] at this

theorem minimum (k : Fin 3) (x : P) (h : Strict (gain k) x) : ∀ j, q j ≤ x j := by
  have trace := endpoint (cover k) (cut_exact k) (weak k) (only k) h
  intro j
  have b := trace.minimum (axis j) (by
    intro y hy
    simpa only [Replication.Fourteen.read_axis] using (digit_bound k y hy j).2)
  simpa only [Replication.Fourteen.read_axis] using b

open Replication.Fourteen (priority)

def score (k : Fin 3) (i : Fin 14) : P := adjust 421 (gain k i) ones (priority i)

lemma interval (i : Fin 14) {x : P} (p : 0 < len x) (le : len x ≤ 30) :
    0 < priority i * value ones x ∧ priority i * value ones x < 421 := by
  change 0 < priority i * len x ∧ priority i * len x < 421
  have ip : 0 < priority i := by unfold priority; omega
  have il : priority i ≤ 14 := by unfold priority; omega
  have aux := mul_le_mul_of_nonneg_right il p.le
  exact ⟨mul_pos ip p, by omega⟩

lemma comparison (k : Fin 3) (i : Fin 14) {x : P} (p : 0 < len x) (le : len x ≤ 30) :
    (0 < value (gain k i) x → 0 < value (score k i) x) ∧
    (value (gain k i) x ≤ 0 → value (score k i) x < 0) :=
  strictify (by decide : (0:ℤ) < 421) (interval i p le).1 (interval i p le).2

theorem realize (k : Fin 3) : ∃ g : Fin 14 → P,
    (∃ root : Fin 4 → ℕ, ∃ rivals : Fin 14 → Fin 4 → ℕ,
      ∀ i j, g i j = (root j : ℤ) - rivals i j) ∧
    Strict g q ∧ (∀ i, value (g i) (contact k i) < 0 ∧
      ∀ j, j ≠ i → 0 < value (g j) (contact k i)) ∧
    (∀ x, 0 < len x → len x ≤ 30 →
      (∀ i, value (g i) x ≠ 0) ∧ Function.Injective (fun i => value (g i) x) ∧
      ((∀ i, 0 ≤ value (g i) x) ↔ x = q)) := by
  have w : Strict (score k) q := fun i =>
    (comparison k i (by rw [(costs k).1]; decide) (costs k).1.le).1 (win_q k i)
  refine ⟨score k,?_,w,?_,?_⟩
  · refine ⟨fun _ => 10000,fun i j => (10000 - score k i j).toNat,?_⟩
    have h : ∀ k i j, score k i j ≤ 10000 := by decide
    intro i j
    have := h k i j
    change score k i j = (10000:ℤ) - ((10000 - score k i j).toNat : ℤ)
    omega
  · intro i
    have p := ((costs k).2.2 i).2
    have t := p.2.trans (by decide : (29:ℤ) ≤ 30)
    exact ⟨(comparison k i p.1 t).2 (zero k i).le,fun j ne =>
      (comparison k j p.1 t).1 (cross k j i ne)⟩
  intro x p t
  refine ⟨?_,?_,?_⟩
  · intro i
    rcases lt_or_ge 0 (value (gain k i) x) with pos|neg
    · exact ((comparison k i p t).1 pos).ne'
    exact ((comparison k i p t).2 neg).ne
  · intro i j h
    by_contra ne
    have a := interval i p t
    have b := interval j p t
    have diff : priority i ≠ priority j := by unfold priority; omega
    exact distinct (by decide : (0:ℤ) < 421) p a.1.le a.2 b.1.le b.2 diff h
  · constructor
    · intro nonneg
      have old : Strict (gain k) x := fun i => lt_of_not_ge fun h =>
        (nonneg i).not_gt ((comparison k i p t).2 h)
      exact (firstWin (cover k) (cut_exact k) (weak k) (only k) (win_q k) (maximum k)
        (t.trans (costs k).1.ge)).mp old
    · rintro rfl i
      exact (w i).le

#print axioms primitive
#print axioms exposure
#print axioms minimum
#print axioms realize
end Graviterra.Models
