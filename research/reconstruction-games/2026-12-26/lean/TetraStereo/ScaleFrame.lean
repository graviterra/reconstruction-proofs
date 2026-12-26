module
public import TetraStereo.ConstructionExact
public import TetraStereo.ContrastGrowth
/-! Graviterra · Simultaneous sharp contrast and law prescription. -/
open Matrix Filter Topology Finset Graviterra.Laws Graviterra.Absorption
open scoped Classical
@[expose] public noncomputable section
namespace Graviterra.Construction
variable {n : ℕ}
theorem scale_start (T : Mat n ℝ) (h : Stair T) {a : ℝ} (ha : a ≠ 0)
    (h' : Stair (a • T)) : a^n • start (a • T) = start T := by
  have ev (S : Mat n ℝ) (hs : Stair S) :
      obs S *ᵥ start S = Pi.single (Fin.last n) 1 := by
    rw [start,mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (stair_observable hs)),one_mulVec]
  have ho : IsUnit (obs T) := (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (stair_observable h))
  apply Matrix.mulVec_injective_of_isUnit ho
  rw [ev T h, Matrix.mulVec_smul]
  ext i
  have e := congrFun (ev (a • T) h') i
  have he : a^i.val * (obs T *ᵥ start (a • T)) i = (Pi.single (Fin.last n) 1 : Vec n ℝ) i := by
    simpa [mulVec,dotProduct,obs,smul_pow,mul_sum,mul_assoc] using e
  by_cases hi : i = Fin.last n
  · subst i;simpa using he
  · rw [Pi.single_eq_of_ne hi] at he ⊢
    simp [(mul_eq_zero.mp he).resolve_left (pow_ne_zero _ ha)]

def scaledFrame (T : Mat n ℝ) (a : ℝ) : Mat n ℝ :=
  Matrix.of fun i j => (((a • T)^j.val) *ᵥ start T) i

theorem frame_scaled (T : Mat n ℝ) (h : Stair T) {a : ℝ} (ha : a ≠ 0)
    (h' : Stair (a • T)) : a^n • frame (a • T) = scaledFrame T a := by
  ext i j
  simp only [scaledFrame,frame,Matrix.of_apply,Matrix.smul_apply]
  rw [←scale_start T h ha h',Matrix.mulVec_smul]
  rfl


def scaledRestore (c : Vec n ℝ) (T : Mat n ℝ) (a : ℝ) : Mat n ℝ :=
  a^n • (a • T) + Matrix.of fun i j => if j = 0 then
    ((scaledFrame T a *ᵥ c) - (a • T) *ᵥ (fun k => scaledFrame T a k (Fin.last n))) i else 0

theorem restore_scaled (c : Vec n ℝ) (T : Mat n ℝ) (h : Stair T) {a : ℝ} (ha : a ≠ 0)
    (h' : Stair (a • T)) : a^n • restore c (a • T) = scaledRestore c T a := by
  rw [scaledRestore,← frame_scaled T h ha h',restore,smul_add]
  congr 1
  ext i j
  by_cases hj : j = 0
  · simp only [Matrix.smul_apply,Matrix.of_apply,hj,↓reduceIte,applyError,Matrix.smul_mulVec]
    simp [mulVec,dotProduct,mul_sub,mul_sum,mul_left_comm]
  · simp [hj]

theorem restore_cont (c : Vec n ℝ) (T : Mat n ℝ) : Continuous (scaledRestore c T) := by
  have hf : Continuous (scaledFrame T) := by
    refine continuous_matrix fun i j => ?_
    simp only [scaledFrame,Matrix.of_apply,mulVec,dotProduct]
    fun_prop
  refine continuous_matrix fun i j => ?_
  simp only [scaledRestore,Matrix.add_apply,Matrix.smul_apply,Matrix.of_apply,
    Pi.sub_apply,mulVec,dotProduct]
  split <;> fun_prop

theorem continuous_R (c : Vec n ℝ) (L : Mat n ℝ) (y : Vec (n+1) ℝ) :
    ∃ R : ℝ → Vec (n+1) ℝ, Continuous R ∧
      ∀ a, a ≠ 0 → R a = a^n • (erased (defect a L c) ᵥ* contrast y) := by
  refine ⟨fun a => erased ((scaledRestore c (rigidShift L) a)ᵀ * L) ᵥ* contrast y,?_,fun a ha => ?_⟩
  · have h := restore_cont c (rigidShift L)
    apply continuous_pi;intro i
    simp only [vecMul,dotProduct,erased,Matrix.mul_apply,Matrix.transpose_apply]
    fun_prop
  have h : Stair (rigidShift L) := by simpa using rigid_stair L one_ne_zero
  dsimp only
  rw [← restore_scaled c _ h ha (rigid_stair L ha)]
  ext i
  simp [erased,defect,vecMul,dotProduct,Matrix.mul_apply,mul_sum,sum_mul,mul_assoc]

end Graviterra.Construction

