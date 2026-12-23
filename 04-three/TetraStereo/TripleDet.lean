module
public import TetraStereo.Placement
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section
/-!
# Graviterra · A triple of greatest lattice volume
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/
noncomputable section
namespace Graviterra.Frontier
open Finset Replication.FiniteBudget Graviterra.Criterion
open scoped Classical
variable {I D : Type} [Fintype D]
variable {N : ℕ} {w : I → D → ℕ} {q : D → ℕ}
set_option maxHeartbeats 1600000


def tripleDet (e : Fin 3 ≃ D) (w : I → D → ℕ) (X Y Z : I) : ℤ :=
  Matrix.det (Matrix.of fun i j : Fin 3 => (w (![X,Y,Z] i) (e j) : ℤ))

omit [Fintype D] in
lemma expand_three (e : Fin 3 ≃ D) (w : I → D → ℕ) (X Y Z R : I) :
    (tripleDet e w X Y Z : ℝ) • counts (w R) =
    (tripleDet e w R Y Z : ℝ) • counts (w X) +
    (tripleDet e w X R Z : ℝ) • counts (w Y) +
    (tripleDet e w X Y R : ℝ) • counts (w Z) := by
  ext i
  obtain ⟨j,rfl⟩ := e.surjective i
  fin_cases j <;> simp [tripleDet,Matrix.det_fin_three,counts] <;> ring

lemma triple_nz (law : SectorLaw w) (e : Fin 3 ≃ D)
    (X Y Z : I) (dis : [X,Y,Z].Nodup) : tripleDet e w X Y Z ≠ 0 := by
  have dim : Fintype.card D = 3 := (Fintype.card_congr e.symm).trans (Fintype.card_fin _)
  let t : Fin 3 → I := ![X,Y,Z]
  have inj : Function.Injective t := by
    simp at dis
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [t] at h ⊢ <;> grind
  choose f z cross using law.expose
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => counts (w (t i)) (e j)
  have onto (i : Fin 3) : ∃ r : Fin 3 → ℝ, ∀ j, ∑ m, r m * A m j = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
    obtain ⟨a,b,c,h⟩ := triangle dim (fun i => counts (w (t i))) (f ∘ t) (fun i => z _)
      (fun _ _ ne => cross _ _ (fun k => ne (inj k))) (fun j => if i = e.symm j then 1 else 0)
    refine ⟨![a,b,c],fun j => ?_⟩
    simpa [Fin.sum_univ_succ,A,Matrix.one_apply,add_assoc] using congrFun h (e j)
  choose r hr using onto
  have eq : Matrix.of r * A = 1 := by
    ext i j
    exact hr i j
  have nz := Matrix.det_ne_zero_of_left_inverse eq
  intro zero
  apply nz
  simpa [A,t,tripleDet,Matrix.det_fin_three,counts] using congrArg (Int.cast (R:=ℝ)) zero

end Graviterra.Frontier
end
