module
public import TetraStereo.Replication.Geometry

/-!
# Graviterra · The three smooth configurations at cost thirty

Michael J Reale, Ph.D. and ChatGPT Astra (AI)

Coordinates use the negative primitive directions at the top as basis.
Contacts are ordered by the binary parity code of their deficits.
-/

@[expose] public section
namespace Graviterra.Smooth
open Replication.Descent
open Replication.Fourteen (P row dot val4 axis ones len length4)
set_option maxRecDepth 5000
set_option maxHeartbeats 4000000

def q : P := row 3 7 9 11

def deficit (k : Fin 3) : Fin 14 → P :=
  ![row 1 0 0 0, row 0 1 0 0, row 1 1 2 2, row 0 0 1 0, row 1 2 3 4, row 0 1 1 2,
    (if k = 2 then row 1 3 3 4 else row 1 1 1 2), row 0 0 0 1,
    (if k = 0 then row 1 0 0 1 else row 1 2 2 3), row 2 3 4 5, row 1 3 4 5,
    row 0 0 1 1, row 1 2 3 3, row 0 1 1 1]

def contact (k : Fin 3) (i : Fin 14) : P := q - deficit k i

def digit (k : Fin 3) (i : Fin 16) : P :=
  if h : i.val < 14 then contact k ⟨i.val,h⟩ else if i.val = 14 then q else 0

def D (k : Fin 3) : Set P := Set.range (digit k)

def code (x : P) : ℤ :=
  x 0 % 2 + 2 * (x 1 % 2) + 4 * (x 2 % 2) + 8 * (x 3 % 2)

/-- A Bézout certificate of primitivity in the integer lattice. -/
def Primitive (x : P) : Prop := ∃ a : P, value a x = 1

/-- All integral affine inequalities valid on the generating set. -/
def InHull (k : Fin 3) (x : P) : Prop :=
  ∀ a b, (∀ y ∈ D k, value a y ≤ b) → value a x ≤ b

/-- The cone of deficits, i.e. the negative of the tangent cone at q. -/
def Tangent (k : Fin 3) (x : Fin 4 → ℝ) : Prop :=
  ∃ f : Fin 16 → ℝ, (∀ i, 0 ≤ f i) ∧
    ∀ j, x j = ∑ i, f i * ((q j - digit k i j : ℤ) : ℝ)

lemma contact_mem (k : Fin 3) (i : Fin 14) : contact k i ∈ D k := by
  exact ⟨⟨i.val,by omega⟩,by simp [digit,i.isLt]⟩

lemma top_mem (k : Fin 3) : q ∈ D k :=
  ⟨14,by simp [digit]⟩

lemma zero_mem (k : Fin 3) : (0:P) ∈ D k :=
  ⟨15,by simp [digit]⟩

lemma decompose {k : Fin 3} {x : P} (hx : x ∈ D k) :
    (∃ i, x = contact k i) ∨ x = q ∨ x = 0 := by
  obtain ⟨i,rfl⟩ := hx
  unfold digit
  split
  · exact Or.inl ⟨_,rfl⟩
  · split <;> simp

lemma anchors (k : Fin 3) (j : Fin 4) : q - axis j ∈ D k := by
  have check : ∀ t : Fin 3, ∀ a : Fin 4, ∃ i : Fin 14, ∀ b, deficit t i b = axis a b :=
    by decide
  obtain ⟨i,e⟩ := check k j
  rw [← funext e]
  exact contact_mem k i

theorem digit_bound (k : Fin 3) (x : P) (hx : x ∈ D k) : ∀ j, 0 ≤ x j ∧ x j ≤ q j := by
  obtain ⟨i,rfl⟩ := hx
  have h : ∀ k i j, 0 ≤ digit k i j ∧ digit k i j ≤ q j := by decide
  exact h k i

theorem parity_slots (k : Fin 3) :
    code q = 15 ∧ code 0 = 0 ∧ (∀ i, code (deficit k i) = i.val + 1) ∧
    (∀ i, code (contact k i) = 14 - (i.val : ℤ)) := by
  revert k
  decide

theorem cover (k : Fin 3) : Covers (D k) := by
  have parities : ∀ k : Fin 3, ∀ a b c d : Fin 2, ∃ i : Fin 16, ∀ j,
      row (↑a.val) (↑b.val) (↑c.val) (↑d.val) j = digit k i j % 2 := by decide
  intro x
  obtain ⟨i, hi⟩ := parities k (Replication.Fourteen.rem2 (x 0)) (Replication.Fourteen.rem2 (x 1))
    (Replication.Fourteen.rem2 (x 2)) (Replication.Fourteen.rem2 (x 3))
  refine ⟨digit k i, ⟨i,rfl⟩, fun j => ?_⟩
  rw [← hi j]
  fin_cases j <;> simp [Replication.Fourteen.rem2,row] <;> omega

theorem costs (k : Fin 3) :
    len q = 30 ∧ (∀ j, 0 < q j) ∧ ∀ i, (∀ j, 0 < contact k i j) ∧
      0 < len (contact k i) ∧ len (contact k i) ≤ 29 := by
  simp only [len,val4]
  revert k
  decide

lemma maximum (k : Fin 3) (x : P) (hx : x ∈ D k) (e : x ≠ q) : value ones x < value ones q := by
  change len _ < len _
  rw [(costs k).1]
  rcases decompose hx with ⟨i,rfl⟩|h|rfl
  · exact lt_of_le_of_lt ((costs k).2.2 i).2.2 (by decide)
  · contradiction
  · simp [length4]

end Graviterra.Smooth

