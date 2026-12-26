module
public import TetraStereo.ConstructionStair
/-! Graviterra • one extra continuing pair, in reversed staircase coordinates. -/
open Matrix Filter Topology
namespace Graviterra.Construction
@[expose] public noncomputable section
variable {n : ℕ} {K : Type} [Field K]

abbrev penult (n : ℕ) := (Fin.last n).castSucc

def shearMask (n : ℕ) (d : K) : Mat (n+1) K := Matrix.of fun i j =>
  (if i=j then 1 else 0) + if i=penult n ∧ j=Fin.last _ then d else 0

theorem shear_mul (d : K) (T : Mat (n+1) K) (i j) :
    (T * shearMask n d) i j = T i j + if j = Fin.last _ then T i (penult n)*d else 0 := by
  by_cases hj : j = Fin.last (n+1) <;>
    simp [Matrix.mul_apply,shearMask,hj,mul_add,Finset.sum_add_distrib]

theorem shear_cancel (d : K) : shearMask n d * shearMask n (-d) = 1 := by
  ext i j
  rw [shear_mul]
  have h : penult n ≠ Fin.last (n+1) := Fin.castSucc_ne_last _
  simp only [shearMask,Matrix.of_apply,Matrix.one_apply]
  split_ifs <;> simp_all

def pattern (n : ℕ) (K : Type) [Field K] : Mat (n+1+1) K :=
  Matrix.of fun i j => Fin.cases 1 (fun a =>
    Fin.cases 1 (fun b => 1-shearMask n 1 a b) j) i

theorem extra_binary (i j) : pattern n K i j = 0 ∨ pattern n K i j = 1 := by
  refine Fin.cases (by simp [pattern]) (fun k => ?_) i
  refine Fin.cases (by simp [pattern]) (fun l => ?_) j
  have h : penult n ≠ Fin.last (n+1) := Fin.castSucc_ne_last _
  simp only [pattern,Matrix.of_apply, Fin.cases_succ,shearMask]
  split_ifs <;> simp_all

theorem shear_cast : cast (shearMask n (1:ℚ)) = shearMask n 1 := by
  ext i j
  simp only [cast,Matrix.map_apply,shearMask,Matrix.of_apply]
  split_ifs <;> simp

theorem pattern_cast : cast (pattern n ℚ) = pattern n ℝ := by
  ext i j
  refine Fin.cases (by simp [cast,pattern]) (fun k => ?_) i
  refine Fin.cases (by simp [cast,pattern]) (fun l => ?_) j
  simp [pattern,cast,show ∀ a b, ((shearMask n (1:ℚ) a b : ℚ):ℝ) = shearMask n 1 a b from
    fun a b => congrFun (congrFun shear_cast a) b]

def direction (n : ℕ) (e : K) : Matrix (Fin (n+1+1)) (Fin (n+1+1+1)) K :=
  Matrix.of fun i j => Fin.cases (-e) (fun k => if i=k then 1 else 0) j

theorem pattern_unit : IsUnit (pattern n K) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro v w hv
  change pattern n K *ᵥ v = pattern n K *ᵥ w at hv
  have hh (x : Vec (n+1+1) K) :
      (pattern n K *ᵥ x) 0 = x 0 + ∑ i : Fin (n+1+1), x i.succ := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ,pattern]
  have hh' (x : Vec (n+1+1) K) (i : Fin (n+1+1)) :
      (pattern n K *ᵥ x) i.succ = (pattern n K *ᵥ x) 0 -
        (shearMask n 1 *ᵥ (fun j => x j.succ)) i := by
    rw [hh]
    simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,pattern,Matrix.of_apply,
      Fin.cases_succ,Fin.cases_zero,one_mul,sub_mul,Finset.sum_sub_distrib]
    ring
  have hu : shearMask n (1:K) *ᵥ (fun i => v i.succ) = shearMask n 1 *ᵥ (fun i => w i.succ) := by
    ext i
    have h := congrFun hv i.succ
    rw [hh',hh',hv,sub_right_inj] at h
    exact h
  have ha := congrArg (fun x => shearMask n (-1:K) *ᵥ x) hu
  simp only [Matrix.mulVec_mulVec,show shearMask n (-1:K) * shearMask n 1 = 1 by
    simpa using shear_cancel (n := n) (-1:K),Matrix.one_mulVec] at ha
  funext i
  refine Fin.cases ?_ (fun k => congrFun ha k) i
  have hz := congrFun hv 0
  rw [hh,hh,ha,add_left_inj] at hz
  exact hz


def lowerLift (n : ℕ) (e : ℝ) : Mat (n+1) ℝ :=
  -(shearMask n (-1) * (1 + Matrix.of fun _ _ => e))

def extraLift (n : ℕ) (e : ℝ) : Matrix (Fin (n+1+1+1)) (Fin (n+1+1)) ℝ :=
  Matrix.of fun i j => Fin.cases (-e - ∑ k, lowerLift n e k j) (fun k => lowerLift n e k j) i

def extraK (n : ℕ) (e : ℝ) := direction n e * extraLift n e

theorem extraK_zero : extraK n 0 = -shearMask n (-1) := by
  have h₀ : lowerLift n 0 = -shearMask n (-1) := by
    change -(shearMask n (-1:ℝ) * (1 + 0)) = _
    simp
  ext i j
  rw [extraK,Matrix.mul_apply, Fin.sum_univ_succ]
  simp [direction,extraLift,h₀]

theorem extraLift_head (j : Fin (n+1+1)) :
    extraLift n 0 0 j = if j = Fin.last _ then 0 else 1 := by
  have h₀ : lowerLift n 0 = -shearMask n (-1) := by
    change -(shearMask n (-1:ℝ) * (1 + 0)) = _
    simp
  by_cases hj : j = Fin.last _
  · simp [extraLift,h₀,shearMask,hj, Finset.sum_add_distrib]
  · simp [extraLift,h₀,shearMask,hj]

theorem pattern_lift (n : ℕ) (e : ℝ) :
    pattern n ℝ * extraLift n e = (direction n e)ᵀ := by
  have hu : shearMask n 1 * lowerLift n e = -(1 + Matrix.of fun _ _ => e) := by
    rw [lowerLift,Matrix.mul_neg,←Matrix.mul_assoc,
      shear_cancel (1:ℝ),Matrix.one_mul]
  ext i j
  rw [Matrix.mul_apply,Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun k => ?_) i
  · simp [pattern,extraLift,direction]
  · simp only [pattern,extraLift,direction,Matrix.of_apply,Fin.cases_succ,
      Fin.cases_zero,Matrix.transpose_apply,one_mul,sub_mul,Finset.sum_sub_distrib]
    rw [← Matrix.mul_apply,hu]
    simp [Matrix.one_apply,eq_comm]

theorem direction_zero (n : ℕ) (e : ℝ) : direction n e *ᵥ rightLaw (n+1+1) e = 0 := by
  ext i
  rw [Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
  simp [rightLaw,direction]

theorem continuous_extraLift (n : ℕ) : Continuous (extraLift n) := by
  have hl : Continuous (lowerLift n) := by
    exact (continuous_const.mul (continuous_const.add (continuous_matrix fun _ _ =>
      continuous_id))).neg
  refine continuous_matrix fun i j => ?_
  refine Fin.cases ?_ (fun k => ?_) i <;>
    simp only [extraLift,Matrix.of_apply,Fin.cases_zero,Fin.cases_succ] <;> fun_prop

theorem continuous_direction (n : ℕ) : Continuous (direction n : ℝ → _) := by
  refine continuous_matrix fun i j => ?_
  refine Fin.cases ?_ (fun k => ?_) j <;>
    simp only [direction,Matrix.of_apply,Fin.cases_zero,Fin.cases_succ] <;> fun_prop

theorem continuous_extraK (n : ℕ) : Continuous (extraK n) :=
  (continuous_direction n).matrix_mul (continuous_extraLift n)


def rowTrial (a : ℝ) (c : Vec (n+1) ℝ) (r : ℝ) :=
  -((trial a c r)ᵀ * shearMask n 1)

theorem rowTrial_k (a : ℝ) (c : Vec (n+1) ℝ) (r : ℝ) :
    rowTrial a c r * extraK n 0 = (trial a c r)ᵀ := by
  rw [extraK_zero,rowTrial,neg_mul_neg,Matrix.mul_assoc,shear_cancel,Matrix.mul_one]

theorem rowTrial_cont (a : ℝ) (c : Vec (n+1) ℝ) : Continuous (rowTrial a c) := by
  have ht : Continuous (trial a c) := by
    refine Continuous.add ?_ continuous_const
    refine continuous_matrix fun i j => ?_
    simp only [seed,Matrix.of_apply]
    split_ifs <;> fun_prop
  exact (ht.matrix_transpose.mul continuous_const).neg

theorem rowTrial_diag {a : ℝ} (ha : a ≠ 0) (c : Vec (n+1) ℝ) (ht : (companion c).trace ≠ 0)
    (r : ℝ) (i) : rowTrial a c r i i = 0 := by
  rw [rowTrial,Matrix.neg_apply,shear_mul]
  simp only [Matrix.transpose_apply, mul_one, neg_eq_zero]
  by_cases h : i = Fin.last _
  · subst i
    have h₀ : Fin.last (n+1) ≠ 0 := Fin.ne_of_val_ne (by simp)
    simp [trial,restore_unchanged _ _ _ _ h₀,seed,penult,Fin.ext_iff]
  rw [ite_eq_right h,add_zero]
  by_cases hi : i = 0
  · subst i; exact trial_head ha c ht r
  simp [trial,restore_unchanged _ _ _ _ hi,seed,h]

theorem rowTrial_corner (a : ℝ) (c : Vec (n+1) ℝ) (r : ℝ) (hn : n ≠ 0) :
    rowTrial a c r (penult n) (Fin.last _) = 0 := by
  rw [rowTrial,Matrix.neg_apply,shear_mul]
  simp only [Matrix.transpose_apply, mul_one, neg_eq_zero]
  · have hp : penult n ≠ 0 := Fin.ne_of_val_ne (by simp [penult,hn])
    simp [trial,restore_unchanged _ _ _ _ hp,seed,penult,Fin.ext_iff]

    omega

theorem extraK_det : (extraK n 0).det ≠ 0 := by
  have he : extraK n 0 * (-shearMask n 1) = 1 := by
    rw [extraK_zero,neg_mul_neg]
    simpa using shear_cancel (n := n) (-1:ℝ)
  intro h
  have he' := congrArg Matrix.det he
  rw [Matrix.det_mul,h,zero_mul,Matrix.det_one] at he'
  exact zero_ne_one he'

theorem extraK_col (i : Fin (n+1+1)) :
    extraK n 0 i 0 = if i = 0 then -1 else 0 := by
  have h : (0 : Fin (n+1+1)) ≠ Fin.last _ := Fin.ne_of_val_ne (by simp)
  by_cases hi : i=0 <;> simp [extraK_zero,shearMask,h,hi]

theorem extra_near (hn : n ≠ 0) {a : ℝ} (ha : a ≠ 0) (c : Vec (n+1) ℝ)
    (ht : (companion c).trace ≠ 0)
    (V : Set (ℝ × Mat (n+1) ℝ)) (hv : V ∈ 𝓝 (0,rowTrial a c 0)) :
    ∀ᶠ e in 𝓝 (0:ℝ), ∃ (D F : Mat (n+1) ℝ), (e,D) ∈ V ∧ (∀ i, D i i = 0) ∧
      D (penult n) (Fin.last _) = 0 ∧ F.det ≠ 0 ∧
      (D*extraK n e)ᵀ * F = F * companion c := by
  have hst := seed_stair (n := n) ha ht
  have hh := feedback_near c (extraK n) (rowTrial a c) (continuous_extraK n)
    (rowTrial_cont a c) extraK_det
    (by rw [rowTrial_k,trial_zero,Matrix.transpose_transpose]
        exact stair_observable (stair_restore c hst))
    extraK_col (fun r => rowTrial_diag ha c ht r 0)
    (fun r => by rw [rowTrial_k,Matrix.trace_transpose,trial_trace ha c ht])
    (by rw [rowTrial_k,trial_zero,Matrix.transpose_transpose];exact restore_fixed c hst) V hv
  filter_upwards [hh] with e he
  obtain ⟨r,D,F,hv',h₀,hD,hd,he⟩ := he
  refine ⟨D,F,hv',fun i => ?_,?_,hd,he⟩
  · by_cases hi : i=0
    · exact hi.symm ▸ h₀
    rw [hD i i hi,rowTrial_diag ha c ht r]
  · have hp : penult n ≠ 0 := Fin.ne_of_val_ne (by simp [penult,hn])
    rw [hD _ _ hp,rowTrial_corner a c r hn]

