module
public import TetraStereo.FourTable
public import Mathlib.Tactic.FinCases
/-! Graviterra · Exact count for the four-probe fractional example. -/
@[expose] public noncomputable section
open Finset
open scoped Classical
namespace Graviterra.Isolation.Four


def result (z : Subjects) := outcome 11 100 (z.val.val 0) (z.val.val 1) (z.val.val 2) (z.val.val 3)
theorem range (z : Subjects) :
    0 < z.val.val 0 + z.val.val 1 + z.val.val 2 + z.val.val 3 ∧
    z.val.val 0 + z.val.val 1 + z.val.val 2 + z.val.val 3 ≤ 100 := by
  simpa [Fin.sum_univ_succ,add_assoc] using And.intro z.property z.val.property

theorem classified (z : Subjects) : clear (result z) ∧
    (won (result z) ↔ ∀ i, z.val.val i = z.val.val 0) := by
  have h := ranked 11 100 (z.val.val 0) (z.val.val 1) (z.val.val 2) (z.val.val 3)
    (by decide) (by positivity) (by positivity) (by positivity) (by positivity)
    (by exact_mod_cast (range z).1) (by exact_mod_cast (range z).2) (by decide)
  refine ⟨h.1,h.2.trans ?_⟩
  constructor
  · intro e i
    fin_cases i <;> simp <;> omega
  intro e
  simp [e]

def winners : {z : Subjects // won (result z)} ≃ Fin 25 where
  toFun z := ⟨z.val.val.val 0-1,by
    have h := (classified z.val).2.mp z.property
    have hh := range z.val
    rw [h 1,h 2,h 3] at hh
    omega⟩
  invFun i := by
    let z : Ball 4 100 := ⟨fun _ => i.val+1,by simp;omega⟩
    let w : Subjects := ⟨z,by simp [z]⟩
    exact ⟨w,(classified w).2.mpr (fun _ => rfl)⟩
  left_inv z := by
    have h := (classified z.val).2.mp z.property
    have hh := range z.val
    rw [h 1,h 2,h 3] at hh
    refine Subtype.ext (Subtype.ext (Subtype.ext ?_))
    funext j
    change z.val.val.val 0 - 1 + 1 = z.val.val.val j
    rw [h j]
    omega
  right_inv i := by
    apply Fin.ext
    change i.val+1-1 = i.val
    omega

theorem check_100 : Nat.card Subjects = 4598125 ∧
    Nat.card {z : Subjects // won (result z)} = 25 ∧ (∀ z, clear (result z)) := by
  exact ⟨census, (Nat.card_congr winners).trans (Nat.card_fin _),fun z => (classified z).1⟩

end Graviterra.Isolation.Four
