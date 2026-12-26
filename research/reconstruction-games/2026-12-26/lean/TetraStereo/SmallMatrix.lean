module
public import TetraStereo.SmallScale

@[expose] public section
/-! Graviterra · Stability of matrix powers and inverses. -/
noncomputable section
namespace Graviterra.Absorption.Small
open Finset Matrix
variable {m k l : ℕ} {ε : ℝ} {B : Scale m}
abbrev Sq (m : ℕ) (K : Type) := Matrix (Fin m) (Fin m) K

def Close (ε : ℝ) (B : Scale m) (k : ℕ) (A D : Sq m ℝ) : Prop :=
  ∀ i j, Track ε (B.w k) (A i j) (D i j)

namespace Close
variable {A D : Sq m ℝ}

theorem bump (h : Close ε B k A D) (he : 0 ≤ ε) (hkl : k ≤ l) : Close ε B l A D :=
  fun i j => (h i j).bump he hkl

theorem determinant (h : Close ε B k A D) (he : 0 ≤ ε) :
    Track ε (B.w (k+1)) A.det D.det := by
  rw [det_apply,det_apply]
  let R := B.w k
  have hsign (σ : Equiv.Perm (Fin m)) :
      Track ε 1 ((Equiv.Perm.sign σ : ℤ) : ℝ) ((Equiv.Perm.sign σ : ℤ) : ℝ) :=
    Track.fixed he (by rw [← Int.cast_abs,Equiv.Perm.sign_abs,Int.cast_one])
  simp only [Units.smul_def,zsmul_eq_mul]
  have h' (σ : Equiv.Perm (Fin m)) := (hsign σ).mul
    (Track.prod he (fun i => h (σ i) i) univ) he
  apply (Track.sum h').mono he
  simp only [card_univ,Fintype.card_fin,mul_one]
  have hp := B.pos k
  have hR := B.lo k
  calc
    _ ≤ R^m * (R * ((R^2)^m)) := by
      refine mul_le_mul (B.finbound k) (mul_le_mul hR ?_ (by positivity) hp.le)
        (by positivity) (pow_nonneg hp.le _)
      exact pow_le_pow_left₀ (by positivity) (by rw [sq];gcongr) _
    _ = R^(m+(1+2*m)) := by simp [pow_add,pow_mul]
    _ ≤ _ := B.power _ (by omega)

theorem adj (h : Close ε B k A D) (he : 0 ≤ ε) :
    Close ε B (k+1) A.adjugate D.adjugate := by
  intro i j
  rw [adjugate_apply,adjugate_apply]
  apply determinant _ he
  intro x y
  by_cases e : x = j
  · subst x
    rw [updateRow_self,updateRow_self]
    exact Track.fixed he (by simp [Pi.single_apply];split <;>
      simp [B.one k,(B.pos k).le])
  · rw [updateRow_ne e,updateRow_ne e]
    exact h x y

theorem inverse (h : Close ε B k A D) (he : 0 ≤ ε)
    (hs : 1 ≤ B.w (k+1)*|A.det|) (hsmall : ε*B.w (k+2) ≤ 1) :
    D.det ≠ 0 ∧ Close ε B (k+3) A⁻¹ D⁻¹ := by
  have hd := h.determinant he
  have hb := (mul_le_mul_of_nonneg_left (B.power (k := 3) (k+1) (by omega)) he).trans hsmall
  have hi := (hd.inv (B.lo _) he hs hb).mono he (B.power (k+1) (by omega))
  refine ⟨(hd.robust (B.lo _) hs hb).1,?_⟩
  intro i j
  simp only [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul]
  exact hi.times (((h.adj he) i j).bump he (by omega)) he

theorem powers (h : Close ε B k A D) (he : 0 ≤ ε) (a : ℕ) (ha : a ≤ 2*m) :
    Close ε B (k+1) (A^a) (D^a) := by
  let R := B.w k
  have h2 := B.lo k
  have hp := B.pos k
  have aux (b : ℕ) (i j : Fin m) :
      Track ε (R^(3*b)) ((A^b) i j) ((D^b) i j) := by
    induction b generalizing i j with
    | zero =>
      rw [pow_zero,pow_zero,Matrix.one_apply]
      exact Track.fixed he (by split <;> simp)
    | succ b ih =>
      rw [pow_succ',pow_succ',Matrix.mul_apply,Matrix.mul_apply]
      refine (Track.sum fun x => (h i x).mul (ih x j) he).mono he ?_
      rw [Fintype.card_fin, show 3*(b+1)=3+3*b by omega,pow_add,← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hp.le _)
      rw [pow_succ,sq,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (B.dim k) h2 (by norm_num) hp.le) hp.le
  exact fun i j => (aux a i j).mono he (B.power k (by omega))

end Close
end Graviterra.Absorption.Small
