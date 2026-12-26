module
public import TetraStereo.AxisRotate
/-! Graviterra · Spectral packing for the price of isolation. -/
@[expose] public noncomputable section
open Matrix Finset
open scoped Classical
namespace Graviterra.Isolation.Axis
variable {d k R H : ℕ} {B : ℤ} {x : Word d} {g : Gaps d k}
variable {A D : Mat k d} {U : Mat k k}


theorem herm (A : Mat k d) : (A*Aᵀ).IsHermitian := by
  rw [IsHermitian,conjTranspose_eq_transpose_of_trivial,transpose_mul,transpose_transpose]

def singular (A : Mat k d) (i : Fin k) := Real.sqrt ((herm A).eigenvalues i)

theorem svd (A : Mat k d) :
    ∃ U : Mat k k, U * Uᵀ = 1 ∧ Uᵀ * U = 1 ∧
      ∀ i, ∑ j, ((Uᵀ*A) i j)^2 = (herm A).eigenvalues i := by
  let U := (herm A).eigenvectorUnitary
  have h : star (U: Mat k k) * (A*Aᵀ) * (U : Mat k k) = diagonal (RCLike.ofReal ∘ (herm A).eigenvalues) := by
    simpa only [Unitary.conjStarAlgAut_star_apply] using (herm A).conjStarAlgAut_star_eigenvectorUnitary
  have hl := Unitary.coe_star_mul_self U
  have hr := Unitary.coe_mul_star_self U
  simp only [star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial] at h hl hr
  refine ⟨U,hr,hl,fun i => ?_⟩
  let G := (U:Mat k k)ᵀ * A
  have e : G * Gᵀ = diagonal ((herm A).eigenvalues) := by
    unfold G
    rw [transpose_mul,transpose_transpose,←Matrix.mul_assoc,Matrix.mul_assoc _ A]
    simpa using h
  change (∑ j, (G i j)^2) = _
  simpa only [Matrix.mul_apply,transpose_apply,←sq,diagonal_apply_eq] using
    congrArg (fun M => M i i) e

theorem width_le {f : Fin k → ℝ} (h : ∀ i, ∑ j, (D i j)^2 = f i) (i : Fin k) :
    width D i ≤ (d:ℝ)*Real.sqrt (f i) := by
  have ht (j : Fin d) : |D i j| ≤ Real.sqrt (f i) := by
    rw [← Real.sqrt_sq_eq_abs,←h]
    exact Real.sqrt_le_sqrt (single_le_sum (f:=fun a => (D i a)^2) (fun _ _ => sq_nonneg _)
      (mem_univ j))
  simpa [width] using sum_le_sum (s:=univ) (fun j _ => ht j)

theorem Spaced.spectrum (h : Spaced A R) (hr : 0 < R) :
    ((R:ℝ)+1)^d ≤ ∏ i, (2*((k:ℝ)*(d*singular A i))+1) := by
  obtain ⟨U,hu,_,hs⟩ := svd A
  have e : A = U * (Uᵀ*A) := by rw [←Matrix.mul_assoc,hu,Matrix.one_mul]
  refine (h.rotated hr e hu).trans (prod_le_prod₀ ?_ ?_)
  · intro i _
    unfold width
    positivity
  intro i _
  have ht : width (Uᵀ*A) i ≤ (d:ℝ)*singular A i := width_le hs i
  gcongr

end Graviterra.Isolation.Axis
