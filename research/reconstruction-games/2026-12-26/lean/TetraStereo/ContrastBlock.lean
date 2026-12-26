module
public import TetraStereo.LawGap
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
/-! Graviterra · The cost of splitting a duplicate action. -/
open Finset Matrix Graviterra.Laws Graviterra.Absorption
open scoped Classical
@[expose] public noncomputable section
namespace Graviterra.Construction
variable {n : ℕ} {α H : ℝ} {B : Table n}

def coreTable (D : Table n) : Mat n ℚ := Matrix.of (base D)

def splitMatrix (D : Table n) (s : ℝ) : Matrix (Index n) (Index n) ℝ :=
  Matrix.of fun i j => match j with
  | none => augment (fun k => (output D k:ℝ)) 1 i
  | some l => (D i (some l):ℝ) - s * (extQ (coarse 0) i (some l):ℝ)

theorem split_det (D : Table n) (s : ℝ) (h : D none none ≠ 0) :
    (splitMatrix D s).det = (cast (coreTable D) - s • mask n ℝ).det := by
  let A : Mat n ℝ := Matrix.of fun i j =>
    (D (some i) (some j):ℝ) - s * (coarse 0 i j:ℝ)
  let X : Matrix (Fin (n+1)) Unit ℝ := Matrix.of fun i _ => (output D i:ℝ)
  let Y : Matrix Unit (Fin (n+1)) ℝ := Matrix.of fun _ j => (D none (some j):ℝ)
  let e : Index n ≃ Fin (n+1) ⊕ Unit := Equiv.optionEquivSumPUnit _
  have he : splitMatrix D s = (Matrix.fromBlocks A X Y 1).submatrix e e := by
    ext i j
    cases i <;> cases j <;> simp [splitMatrix,e,augment,A,X,Y,extQ]
  rw [he,Matrix.det_submatrix_equiv_self,Matrix.det_fromBlocks_one₂₂]
  congr 1
  ext i j
  rw [← cast_mask]
  simp [A,X,Y,Matrix.mul_apply,coreTable,cast,mask,coarse,base,output,tr]
  have he' : (D none none:ℝ) ≠ 0 := by exact_mod_cast h
  field_simp
  ring

theorem bound_pull {L : ℝ} (f g : Index n → ℚ)
    (h : ∀ i, |(f i:ℝ) - α * (g i:ℝ)| ≤ L) (i) :
    |((pull (0:Fin (n+1)) f i:ℚ):ℝ) - α * ((pull (0:Fin (n+1)) g i:ℚ):ℝ)| ≤ 2*L := by
  have h0 := abs_le.mp (h none)
  have h1 := abs_le.mp (h (some 0))
  have hL := (abs_nonneg _).trans (h none)
  cases i with
  | none =>
    simp only [pull,Rat.cast_sub,abs_le]
    constructor <;> linarith
  | some i =>
    by_cases he : i = 0
    · subst i
      simp only [pull,↓reduceIte,Rat.cast_div,Rat.cast_add,Rat.cast_ofNat,abs_le]
      constructor <;> linarith
    · simp only [pull,he,↓reduceIte]
      linarith [h (some i)]

theorem bound_entries (hw : ∀ i j, |(B i j:ℝ) - α * (physical 0 i j:ℝ)| ≤ H) (i j) :
    |(transform 0 B i j:ℝ) - α * (extQ (coarse 0) i j:ℝ)| ≤ 4*H := by
  rw [← physical_eq]
  apply le_trans _ (le_of_eq (show 2*(2*H) = 4*H by ring))
  exact bound_pull _ _ (fun k => bound_pull (B k) (physical 0 k) (hw k) j) i

theorem core_eq {D : Table n} {y : Index n → ℝ}
    (hr : whole α D (extQ (coarse 0)) y) (h : D none none ≠ 0) :
    cast (coreTable D) *ᵥ agg y = α • (mask n ℝ *ᵥ agg y) := by
  have e := hr
  rw [exact_form h] at e
  have g := ((split_iff h _ _ _).mp e).1
  rw [← cast_mask]
  exact funext g

theorem split_small (hH : 0 < H)
    (hw : ∀ i j, |(B i j:ℝ) - α * (physical 0 i j:ℝ)| ≤ H)
    (i) (j : Fin (n+1)) :
    |splitMatrix (transform 0 B) (α+H) i (some j)| ≤ 5*H := by
  have e := abs_le.mp (bound_entries hw i (some j))
  have h : extQ (coarse (0:Fin (n+1))) i (some j) = 0 ∨
      extQ (coarse (0:Fin (n+1))) i (some j) = 1 := by
    cases i with
    | none => exact Or.inl rfl
    | some i => simp only [extQ,coarse];split <;> simp
  simp only [splitMatrix,Matrix.of_apply,abs_le,add_mul]
  rcases h with h|h <;> rw [h] at e ⊢ <;> push_cast at e ⊢ <;> constructor <;> linarith

theorem output_size (hw : ∀ i j, |(B i j:ℝ) - α * (physical 0 i j:ℝ)| ≤ H)
    (e : transform 0 B none none ≠ 0) (i : Fin (n+1)) :
    |(output (transform 0 B) i:ℝ)| * |(transform 0 B none none:ℝ)| ≤ 4*H := by
  rw [← abs_mul,output,Rat.cast_div,div_mul_cancel₀ _ (by exact_mod_cast e)]
  simpa [extQ] using bound_entries hw (some i) none

end Graviterra.Construction

