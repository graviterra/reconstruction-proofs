module
public import TetraStereo.FramingIncrease
public import TetraStereo.FramingOrdinal
/-! # Graviterra · Equal sizes can give different prices

Michael J Reale, Ph.D. and ChatGPT Astra (AI).
-/
@[expose] public noncomputable section
open Finset Matrix
namespace Graviterra.Isolation.Framing.Examples

def tri (a b c : ℤ) : Word 2
  | none => a
  | some j => if j = 0 then b else c

def cycle : Gaps 2 2
  | none => tri (-3) 2 1
  | some j => if j = 0 then tri 1 (-3) 2 else tri 2 1 (-3)

def alternating := pair (tri (-1) 1 (-1))

def supportRows : Gaps 1 2 := fun a i =>
  if i = none then tri 1 (-1) 2 a else tri (-1) 1 2 a

def externalRow : Gaps 0 2 := fun a _ => tri 1 2 (-1) a

theorem orders : (∀ i a b, ext cycle i a = ext cycle i b → a = b) ∧
    (∀ i a b, ext alternating i a = ext alternating i b → a = b) ∧
    (∀ i a b, ext supportRows i a = ext supportRows i b → a = b) ∧
    (∀ i a b, ext externalRow i a = ext externalRow i b → a = b) := by
  constructor
  · decide
  constructor
  · decide
  constructor <;> decide

theorem equilibrium : EqTest cycle (fun _ => 1) := by
  refine ⟨Matrix.of fun a i => (cycle a i:ℝ),fun _ => 1,fun _ => zero_lt_one,?_,?_,?_⟩
  · rintro (_|i)
    · norm_num [Fintype.sum_option,Fin.sum_univ_two,cycle,tri]
    fin_cases i <;> norm_num [Fintype.sum_option,Fin.sum_univ_two,cycle,tri]
  · rintro (_|i)
    · norm_num [Fintype.sum_option,Fin.sum_univ_two,cycle,tri]
    fin_cases i <;> norm_num [Fintype.sum_option,Fin.sum_univ_two,cycle,tri]
  intro i a b h
  cases a <;> cases b <;> simp only [ext,Option.elim,of_apply] at * <;> exact_mod_cast h

theorem linear : ∃ K : ℤ, 0 < K ∧ ∀ B, size (d:=2) (fun _ => 1) ≤ B →
    ∃ f, respects cycle f ∧ isolates f (fun _ => 1) B ∧
      (∀ w, valid B w → strict f w) ∧ ∀ a i, |f a i|^2 ≤ K*B^2 :=
  upper equilibrium (fun _ => zero_lt_one) (by decide) le_rfl

theorem alternating_equilibrium {x : Word 2} (hx : ∀ i, 0 < x i) : EqTest alternating x := by
  apply Flow.two _ _ hx
  · unfold Flow.straddles; decide
  · decide

theorem quadratic : Cover supportRows ∧ (∀ i, ∃ a, externalRow a i < 0) := by
  constructor
  · constructor
    · decide
    · decide
    · unfold exclusive; decide
  · decide

end Graviterra.Isolation.Framing.Examples

