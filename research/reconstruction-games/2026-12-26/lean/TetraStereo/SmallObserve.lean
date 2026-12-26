module
public import TetraStereo.SmallVisible

@[expose] public section
/-! Graviterra · Observability with an explicit determinant bound. -/
noncomputable section
namespace Graviterra.Absorption.Small
open Finset Matrix Graviterra.Construction
variable {n k : ℕ} {B : Scale (n+1)} {α : ℝ}


theorem det_boundC {m : ℕ} {S : Scale m} {A : Sq m ℂ}
    (h : ∀ i j, ‖A i j‖ ≤ S.w k) :
    ‖A.det‖ ≤ S.w (k+1) := by
  have hp := S.pos k
  rw [det_apply]
  apply le_trans (norm_sum_le _ _)
  apply le_trans (b := ∑ _σ : Equiv.Perm (Fin m), S.w k ^ m)
  · apply sum_le_sum
    intro σ _
    rw [Units.smul_def,zsmul_eq_mul,norm_mul,Complex.norm_intCast,←Int.cast_abs,
      Equiv.Perm.sign_abs,Int.cast_one,one_mul,norm_prod]
    simpa using Finset.prod_le_prod₀ (s := univ) (fun i _ => norm_nonneg _)
      (fun i _ => h (σ i) i)
  · simp only [sum_const,card_univ,nsmul_eq_mul]
    apply le_trans (mul_le_mul_of_nonneg_right (S.finbound k) (by positivity))
    rw [←pow_add]
    exact S.power _ (by omega)

theorem observe {T : Mat n ℝ} {a : Vec n ℂ} {l : ℕ}
    (h : ∀ j, Seen B k T (a j))
    (hl : 1 ≤ B.w l * ‖(vandermonde a).det‖) (hle : l ≤ k) :
    1 ≤ B.w (k+3)*|(obs T).det| := by
  choose v hv h0 hb using h
  let U : Mat n ℂ := Matrix.of fun i j => v j i
  have he : obs (cmplx T) * U = (Matrix.vandermonde a)ᵀ * diagonal (fun j => U 0 j) := by
    ext i j
    change (cmplx T^i.val *ᵥ v j) 0 = _
    rw [eigen_power (hv j),Matrix.mul_diagonal]
    simp [Matrix.vandermonde_apply,U]
  have hobs : obs (cmplx T) = Complex.ofRealHom.mapMatrix (obs T) := by
    ext i j
    change ((T.map Complex.ofRealHom)^i.val) 0 j = _
    rw [← Matrix.map_pow];rfl
  have heq := congrArg (fun A => ‖Matrix.det A‖) he
  simp only [hobs,det_mul,det_transpose,det_diagonal,← RingHom.map_det,
    show ∀ x, Complex.ofRealHom x = (x:ℂ) from fun _ => rfl,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,norm_prod] at heq
  have hp := B.pos k
  have hprod : 1 ≤ B.w k ^ (n+1) * (∏ j, ‖U 0 j‖) := by
    simpa [prod_mul_distrib,U] using
      Finset.one_le_prod₀ (s := univ) (f := fun j => B.w k * ‖v j 0‖) (fun i _ => h0 i)
  have hm := one_le_mul_of_one_le_of_one_le hl hprod
  rw [mul_mul_mul_comm,←heq,mul_comm |(obs T).det|,←mul_assoc] at hm
  have hU : ‖U.det‖ ≤ B.w (k+1) := det_boundC (fun i j => hb j i)
  apply le_trans hm
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have hpow := B.power (k := n+1) k (by omega)
  exact B.mul (B.mul (B.mono (hle.trans (by omega))) hpow (by positivity))
    (hU.trans (B.mono (by omega))) (norm_nonneg _)

end Graviterra.Absorption.Small
