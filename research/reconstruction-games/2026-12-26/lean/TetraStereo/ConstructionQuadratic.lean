module
public import TetraStereo.ConstructionLower
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases

/-! Graviterra • direct symmetric bounded construction for the two-continuation mask. -/
open Matrix Polynomial
namespace Graviterra.Construction
@[expose] public noncomputable section

theorem rational_approach (α δ b : ℝ) (hd : δ ≠ 0) (hb : 0 < b) :
    ∃ (q : ℚ) (t : ℝ), 0 < t ∧ t < b ∧ (q:ℝ) = α - δ*t := by
  rcases lt_or_gt_of_ne hd with h|h
  · obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show α < α - δ*b by nlinarith)
    refine ⟨q,(α-q)/δ,div_pos_of_neg_of_neg (by linarith) h,
      (div_lt_iff_of_neg h).mpr (by linarith),?_⟩
    field_simp
    ring
  · obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show α - δ*b < α by nlinarith)
    refine ⟨q,(α-q)/δ,div_pos (by linarith) h,
      (div_lt_iff₀ h).mpr (by linarith),?_⟩
    field_simp
    ring

theorem quadratic_data (α : ℝ) (ha : Irrational α) (hd : (minpoly ℚ α).natDegree = 2) :
    ∃ T N : ℚ, α^2 - T*α + N = 0 ∧ 2*α - T ≠ 0 := by
  have hi : IsIntegral ℚ α := by
    by_contra h
    rw [minpoly.eq_zero h,natDegree_zero] at hd
    omega
  have hm : (minpoly ℚ α).coeff 2 = 1 := by
    rw [← hd,(minpoly.monic hi).coeff_natDegree]
  refine ⟨-(minpoly ℚ α).coeff 1,(minpoly ℚ α).coeff 0,?_,?_⟩
  · have he := minpoly.aeval ℚ α
    rw [aeval_eq_sum_range, hd] at he
    simp [Finset.sum_range_succ,Algebra.smul_def,hm] at he
    push_cast
    linarith
  · intro h
    apply ha
    refine ⟨-(minpoly ℚ α).coeff 1 / 2,?_⟩
    push_cast at h ⊢
    linarith

def symmetricReward (q r s : ℚ) : Mat 2 ℚ :=
  !![2*r-q, q, r; q, 0, s; r, s, 0]

def symmetricLaw (t : ℝ) : Vec 2 ℝ := ![1, t/(2*(1-2*t)), t/(1-3*t)]

theorem symmetric_rapid (η t : ℝ) (ht : 0 < t) (hs : t < 1/8) (he : t < η/2) :
    Eligible (symmetricLaw t) η := by
  have h₁ : 0 < 1-2*t := by linarith
  have h₂ : 0 < 1-3*t := by linarith
  have hη : 0 < η := by linarith
  have ha : 0 < t/(2*(1-2*t)) := by positivity
  have hb : 0 < t/(1-3*t) := by positivity
  have hsum : 1 ≤ ∑ i, symmetricLaw t i := by
    simp [symmetricLaw,Fin.sum_univ_succ]
    linarith
  constructor
  · intro i
    fin_cases i <;> simp [symmetricLaw,ha,hb]
  · intro i
    refine lt_of_lt_of_le ?_ (le_mul_of_one_le_right hη.le hsum)
    fin_cases i <;> simp [symmetricLaw]
    · rw [div_lt_iff₀ (by positivity)]
      nlinarith
    · rw [div_lt_iff₀ h₂]
      nlinarith

theorem rational_formula (α : ℝ) (T N q : ℚ) (hp : α^2 - T*α + N = 0)
    (hd : 2*α - T ≠ 0) (t : ℝ) (ht : t < 1/8) (hq : (q:ℝ) = α-(2*α-T)*t) :
    let s := 3*q-T
    let r := (s*q-N)/(2*(s-q))
    (s:ℝ) - α = (2*α-T)*(1-3*t) ∧
    (r:ℝ) - α = -((2*α-T)*t*(1-3*t))/(2*(1-2*t)) := by
  dsimp only
  push_cast
  rw [hq]
  constructor
  · ring
  · have h₁ : 0 < 1-2*t := by linarith
    have h₂ : 3*(α - (2*α - T)*t) - T - (α-(2*α-T)*t) =
        (2*α-T)*(1-2*t) := by ring
    rw [h₂]
    generalize hh : 2*α - (T:ℝ) = d at hd ⊢
    generalize hk : 1 - 2*t = k at h₁ ⊢
    field_simp
    rw [← hh, ← hk]
    linear_combination -hp


def centeredSymmetric (d t : ℝ) : Mat 2 ℝ :=
  let a := -d*t
  let b := -(d*t*(1-3*t))/(2*(1-2*t))
  let c := d*(1-3*t)
  !![2*b-a,a,b; a,0,c; b,c,0]

theorem centered_equalizes (d t : ℝ) (hs : t < 1/8) :
    centeredSymmetric d t *ᵥ symmetricLaw t = 0 := by
  have h₁ : 0 < 1-2*t := by linarith
  have h₂ : 0 < 1-3*t := by linarith
  funext i
  fin_cases i <;>
    simp [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,centeredSymmetric,symmetricLaw] <;>
    generalize hh : 1-2*t = k at h₁ ⊢ <;>
    generalize hg : 1-3*t = j at h₂ ⊢ <;> field_simp <;>
    (try rw [← hh]) <;> (try rw [← hg]) <;> ring

theorem centered_bound (d t : ℝ) (hp : 0 < t) (hs : t < 1/8) (i j) :
    |centeredSymmetric d t i j| ≤ 3*|d| := by
  let a := -d*t
  let b := -(d*t*(1-3*t))/(2*(1-2*t))
  let c := d*(1-3*t)
  have hd : 0 ≤ |d| := abs_nonneg _
  have h₁ : 0 < 1-2*t := by linarith
  have h₂ : 0 < 1-3*t := by linarith
  have ha : |a| ≤ |d| := by
    rw [show a = _ from rfl,abs_mul,abs_neg,abs_of_pos hp]
    exact mul_le_of_le_one_right hd (by linarith)
  have hc : |c| ≤ |d| := by
    rw [show c = _ from rfl,abs_mul,abs_of_pos h₂]
    exact mul_le_of_le_one_right hd (by linarith)
  have hb : |b| ≤ |d| := by
    rw [show b = _ from rfl,abs_div,abs_neg,abs_mul,abs_mul,abs_of_pos hp,abs_of_pos h₂,
      abs_of_pos (by positivity : 0 < 2*(1-2*t)),mul_assoc,mul_div_assoc]
    exact mul_le_of_le_one_right hd ((div_le_iff₀ (by positivity)).mpr (by nlinarith))
  have hq : |2*b-a| ≤ 3*|d| := by
    have hbt : |2*b| = 2*|b| := by simp [abs_mul]
    linarith [abs_sub (2*b) a]
  change |(!![2*b-a,a,b; a,0,c; b,c,0] : Mat 2 ℝ) i j| ≤ _
  fin_cases i <;> fin_cases j <;> simp <;> linarith


theorem bounded_quadratic (α : ℝ) (ha : Irrational α) (hd : (minpoly ℚ α).natDegree = 2) :
    ∃ A : ℝ, 0 < A ∧ ∀ η : ℝ, 0 < η →
      ∃ (B : Mat 2 ℚ) (x : Vec 2 ℝ), Bᵀ = B ∧ Legal (mask 2 ℚ) B ∧ Eligible x η ∧
        cast B *ᵥ x = α • (mask 2 ℝ *ᵥ x) ∧ x ᵥ* cast B = α • (x ᵥ* mask 2 ℝ) ∧
        ∀ i j, |cast B i j - α * mask 2 ℝ i j| ≤ A := by
  obtain ⟨T,N,hp,hd'⟩ := quadratic_data α ha hd
  let d := 2*α-T
  have hpos : 0 < |d| := abs_pos.mpr hd'
  refine ⟨3*|d|,by positivity,fun η hη => ?_⟩
  obtain ⟨q,t,ht,h,hq⟩ := rational_approach α d (min (1/8) (η/2)) hd' (by positivity)
  obtain ⟨hs,he⟩ := lt_min_iff.mp h
  let s := 3*q-T
  let r := (s*q-N)/(2*(s-q))
  let B := symmetricReward q r s
  have hr : (s:ℝ) - α = d*(1-3*t) ∧ (r:ℝ) - α = -(d*t*(1-3*t))/(2*(1-2*t)) :=
    rational_formula α T N q hp hd' t hs hq
  have hb : Bᵀ = B := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hw : cast B - α • mask 2 ℝ = centeredSymmetric d t := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B,symmetricReward,cast,mask,centeredSymmetric] <;>
      linarith [hr.1,hr.2]
  have hx : cast B *ᵥ symmetricLaw t = α • (mask 2 ℝ *ᵥ symmetricLaw t) := by
    have hz := centered_equalizes d t hs
    rw [← hw,Matrix.sub_mulVec, Matrix.smul_mulVec,sub_eq_zero] at hz
    exact hz
  refine ⟨B,symmetricLaw t,hb,?_,symmetric_rapid η t ht hs he,hx,?_,?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [mask,B,symmetricReward]
  · have hbt : (cast B)ᵀ = cast B := by rw [show (cast B)ᵀ = cast Bᵀ from rfl,hb]
    rw [← Matrix.mulVec_transpose, ← Matrix.mulVec_transpose, hbt,mask_transpose,hx]
  · intro i j
    change |(cast B - α • mask 2 ℝ) i j| ≤ _
    rw [hw]
    exact centered_bound d t ht hs i j

