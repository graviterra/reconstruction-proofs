module
public import TetraStereo.AsymptoticElimination
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
@[expose] public section
open Finset
namespace Graviterra.Transfer.IntegralKernel
variable {I : Type} [Fintype I]

open Matrix
variable {J F : Type} [Fintype J] [DecidableEq I] [DecidableEq J] [Field F]
variable (A : Matrix I J F) (P : Matrix J I F)

variable {L : Type} [DecidableEq F]
def directions (cols : List J) := cols.map (@Sum.inl J J) ++ cols.map (@Sum.inr J J)
def eqRows (cols : List J) (coords : List L) :=
  cols.flatMap fun j => coords.map (fun t => (j,t))

omit [Fintype J] [DecidableEq J] in
theorem directions_full {cols : List J} (hc : ∀ j, j ∈ cols) : ∀ k, k ∈ directions cols := by
  rintro (k|k) <;> simp [directions,hc]

omit [Fintype J] [DecidableEq J] in
theorem eqRows_full {cols : List J} {coords : List L} (hc : ∀ j, j ∈ cols)
    (ht : ∀ t, t ∈ coords) : ∀ k, k ∈ eqRows cols coords := by
  rintro ⟨j,t⟩
  exact List.mem_flatMap.mpr ⟨j,hc j,List.mem_map_of_mem (ht t)⟩

/-- Finite construction over any field supplied with coordinate extraction.
The output consists of a split on the column space and two integer tests
per column. No rank, integer generators or denominators have to be supplied. -/
def compile (rows : List I) (cols : List J) (coords : List L) (repr : F → L → ℚ) :
    Matrix J I F × ((J ⊕ J) → J → ℤ) :=
  let S := sweep A rows cols
  let Q := S * A
  (S, projected (directions cols) (eqRows cols coords)
    (fun i j => repr (Q i j)) (repr 1))

/-- Concrete finite-index invocation. -/
def table {m n d : ℕ} (D : Matrix (Fin m) (Fin n) F) (repr : F → Fin d → ℚ) :=
  compile D (List.finRange m) (List.finRange n) (List.finRange d) repr


end Graviterra.Transfer.IntegralKernel
