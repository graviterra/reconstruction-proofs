module
public import TetraStereo.LawRecognition
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-! Graviterra · Prescribed laws in aggregate and difference coordinates. -/
@[expose] public noncomputable section
open Finset Module Graviterra.Absorption
open scoped Classical IntermediateField
namespace Graviterra.Laws
variable {I : Type} [Fintype I] {α : ℝ} {Q : I → I → ℚ} {D : Option I → Option I → ℚ}

variable [DecidableEq I]

def undo (a : I) (x : Option I → ℚ) : Option I → ℚ
  | none => x (some a) + x none/2
  | some i => if i=a then x (some a) - x none/2 else x (some i)

omit [Fintype I] in
theorem pull_undo (a : I) (x : Option I → ℚ) : pull a (undo a x) = x := by
  ext i
  cases i with
  | none => simp [pull,undo]
  | some i =>
    by_cases h : i=a
    · subst i; simp [pull,undo]
    · simp [pull,undo,h]

omit [Fintype I] in
theorem transform_onto (a : I) : Function.Surjective (transform a) := by
  intro A
  let Y i j := undo a (fun k => A k j) i
  refine ⟨fun i => undo a (Y i),?_⟩
  ext i j
  simp only [transform,pull_undo,Y]

theorem existence (a : I) (h : IsAlgebraic ℚ α)
    (hd : (minpoly ℚ α).natDegree = Fintype.card I)
    (x y : Option I → ℝ) (hx : ∑ i,x i = 1) (hy : ∑ i,y i = 1)
    (hx' : ∀ i, 0 < x i) (hy' : ∀ i, 0 < y i) :
    (∃ D, (∀ j, j ≠ a → D (some j) (some j) = 0) ∧
      whole α D (physical a) y ∧ whole α (tr D) (physical a) x ∧
      Single α D (physical a) y) ↔
      FieldLaw α (pack a x) ∧ FieldLaw α (pack a y) ∧
      ∃ E F G l, Tests α a (pack a x) (pack a y) E F G l := by
  constructor
  · rintro ⟨D,hD⟩
    obtain ⟨u,v,E,F,G,l,e,_⟩ := (recognition a h hd x y hx hy hx' hy' (D := D)).mp hD
    exact ⟨u,v,E,F,G,l,e⟩
  · rintro ⟨u,v,E,F,G,l,e⟩
    obtain ⟨D,hD⟩ := transform_onto a (assemble E F G l)
    exact ⟨D,(recognition a h hd x y hx hy hx' hy').mpr ⟨u,v,E,F,G,l,e,hD⟩⟩

omit [Fintype I] [DecidableEq I] in
theorem parameter_unique (a j : I) (hj : j ≠ a) (E : I → I → ℚ) (F G : I → ℚ)
    {l m : ℚ} (h : F j * G j ≠ 0) (hl : ∀ k, k ≠ a → E k k + l * F k * G k = 0)
    (hm : ∀ k, k ≠ a → E k k + m * F k * G k = 0) : l = m := by
  apply mul_right_cancel₀ h
  linarith [hl j hj,hm j hj]
end Graviterra.Laws

