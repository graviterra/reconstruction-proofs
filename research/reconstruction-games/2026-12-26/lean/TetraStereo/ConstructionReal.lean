module
public import TetraStereo.ConstructionSpectrum

/-! Graviterra • the masked real matrix and its two positive equalizers. -/
open Matrix
namespace Graviterra.Construction
@[expose] public noncomputable section
variable {n : ℕ}

def beta (n : ℕ) (e : ℝ) := e * (2-e) / (1 + n*e*(1-e))
def leftLift (n : ℕ) (e : ℝ) : Matrix (Fin (n+1)) (Fin n) ℝ :=
  Matrix.of fun i j => Fin.cases (-(1-e)/(1-n*e))
    (fun k => (if k=j then 1 else 0) + e/(1-n*e)) i
def rightLift (n : ℕ) (e : ℝ) : Matrix (Fin n) (Fin (n+1)) ℝ :=
  Matrix.of fun i j => Fin.cases (-e*(1-n*beta n e))
    (fun k => (if i=k then 1 else 0) - beta n e) j

def realTable (α e : ℝ) (Z : Matrix (Fin n) (Fin n) ℝ) : Mat n ℝ :=
  α • (1 : Mat n ℝ) + leftLift n e * (Z * rightLift n e)

def rightLaw (n : ℕ) (e : ℝ) : Vec n ℝ := Fin.cases 1 (fun _ => e)
def leftLaw (n : ℕ) (e : ℝ) : Vec n ℝ := Fin.cases (1-n*e) (fun _ => e)
def Small (n : ℕ) (e η : ℝ) : Prop := 0 < e ∧ e < 1 ∧ n * e < 1 ∧ e < η

theorem beta_small {e η : ℝ} (h : Small n e η) :
    0 < beta n e ∧ (n:ℝ) * beta n e < 1 := by
  obtain ⟨hp,he,hn,_⟩ := h
  have hden : 0 < 1 + (n:ℝ)*e*(1-e) := by positivity
  unfold beta
  constructor
  · exact div_pos (mul_pos hp (by linarith)) hden
  · rw [← mul_div_assoc,div_lt_iff₀ hden]
    linarith

theorem left_sum (e : ℝ) : ∑ j, leftLaw n e j = 1 := by
  simp [Fin.sum_univ_succ,leftLaw]
theorem right_sum (e : ℝ) : ∑ j, rightLaw n e j = 1 + n * e := by
  simp [Fin.sum_univ_succ,rightLaw]

theorem left_eligible {e η : ℝ} (h : Small n e η) : Eligible (leftLaw n e) η := by
  obtain ⟨hp,_,hn,he⟩ := h
  constructor
  · intro i
    refine Fin.cases ?_ (fun k => ?_) i <;> simp [leftLaw, *]
  · intro i
    rw [left_sum]
    simpa [leftLaw] using he

theorem right_eligible {e η : ℝ} (h : Small n e η) : Eligible (rightLaw n e) η := by
  obtain ⟨hp,_,_,he⟩ := h
  constructor
  · intro i
    refine Fin.cases ?_ (fun k => ?_) i <;> simp [rightLaw, *]
  · intro i
    rw [right_sum]
    have hpos : 0 < η := hp.trans he
    simp only [rightLaw,Fin.cases_succ]
    exact he.trans_le (le_mul_of_one_le_right hpos.le (by simp; positivity))

theorem lift_product {e η : ℝ} (h : Small n e η) :
    rightLift n e * leftLift n e = 1 := by
  obtain ⟨hp,he,hn,_⟩ := h
  have hden : 0 < 1 + (n:ℝ)*e*(1-e) := by positivity
  have hne : 0 < 1 - (n:ℝ)*e := by linarith
  ext i j
  simp only [Matrix.mul_apply,Fin.sum_univ_succ,rightLift,leftLift,Matrix.of_apply,
    Fin.cases_zero,Fin.cases_succ,sub_mul,Finset.sum_sub_distrib, ite_mul,one_mul,zero_mul,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true,Matrix.one_apply]
  simp only [← Finset.mul_sum, Finset.sum_add_distrib,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold beta
  generalize ht : 1 - (n:ℝ)*e = t at hne ⊢
  field_simp [hne.ne']
  rw [← ht]
  ring

theorem lifted_right (α e : ℝ) (Z : Matrix (Fin n) (Fin n) ℝ) :
    realTable α e Z *ᵥ rightLaw n e = α • rightLaw n e := by
  have hz : rightLift n e *ᵥ rightLaw n e = 0 := by
    ext i
    simp [rightLift,rightLaw,Matrix.mulVec,dotProduct,Fin.sum_univ_succ, sub_mul,
      Finset.sum_sub_distrib]
    ring
  rw [realTable, Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
    ← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,hz,Matrix.mulVec_zero,
    Matrix.mulVec_zero,add_zero]

theorem lifted_left {e η : ℝ} (h : Small n e η) (α : ℝ) (Z : Matrix (Fin n) (Fin n) ℝ) :
    (leftLaw n e ᵥ* mask n ℝ) ᵥ* realTable α e Z = α • (leftLaw n e ᵥ* mask n ℝ) := by
  have hz : (leftLaw n e ᵥ* mask n ℝ) ᵥ* leftLift n e = 0 := by
    ext i
    rw [Matrix.vecMul,dotProduct,Fin.sum_univ_succ]
    change ((leftLaw n e ᵥ* mask n ℝ) 0 * leftLift n e 0 i +
      ∑ j : Fin n, (leftLaw n e ᵥ* mask n ℝ) j.succ * leftLift n e j.succ i) = 0
    simp only [mask_row,left_sum]
    simp [leftLift,leftLaw, ← Finset.mul_sum, Finset.sum_add_distrib]
    have hn := sub_pos.mpr h.2.2.1
    generalize ht : 1 - (n:ℝ)*e = t at hn ⊢
    field_simp [hn.ne']
    rw [← ht]
    ring
  rw [realTable, Matrix.vecMul_add, Matrix.vecMul_smul, Matrix.vecMul_one,
    ← Matrix.vecMul_vecMul,hz, Matrix.zero_vecMul, add_zero]

def Balanced (b : ℝ) (Z : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i, Z i i = b * ∑ j, Z i j

theorem lifted_mask {e η : ℝ} (h : Small n e η) (α : ℝ) (Z : Matrix (Fin n) (Fin n) ℝ)
    (hb : Balanced (beta n e) Z) : Masked (realTable α e Z) := by
  let W := Z * rightLift n e
  have hw (i : Fin n) : W i i.succ = 0 := by
    simp [W,Matrix.mul_apply,rightLift,mul_sub,Finset.sum_sub_distrib,
      ← Finset.sum_mul,hb i,mul_comm]
  intro j
  refine Fin.cases (by simp) (fun k hk => ?_) j
  have heq (i : Fin n) : ∑ a, leftLift n e a i = leftLift n e k.succ i -
      if k=i then 1 else 0 := by
    simp [leftLift,Fin.sum_univ_succ,Finset.sum_add_distrib]
    have hn := sub_pos.mpr h.2.2.1
    generalize ht : 1 - (n:ℝ)*e = t at hn ⊢
    field_simp [hn.ne']
    rw [← ht]
    ring
  change ∑ a, (α • (1 : Mat n ℝ) + leftLift n e * W) a k.succ =
    (α • (1 : Mat n ℝ) + leftLift n e * W) k.succ k.succ
  simp only [Matrix.add_apply, Matrix.smul_apply,smul_eq_mul, Matrix.one_apply,
    Matrix.mul_apply,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun a i => leftLift n e a i * W i k.succ)]
  simp [← Finset.sum_mul,heq,sub_mul, Finset.sum_sub_distrib, hw]

theorem visible_alpha (α e : ℝ) (Z : Matrix (Fin n) (Fin n) ℝ) :
    ∃ v : Vec n ℂ, cmplx (realTable α e Z) *ᵥ v = (α:ℂ) • v ∧ v 0 ≠ 0 := by
  refine ⟨Complex.ofRealHom ∘ rightLaw n e,?_,by simp [rightLaw]⟩
  funext i
  rw [cmplx, ← RingHom.map_mulVec,lifted_right]
  simp

theorem visible_lift {e η : ℝ} (h : Small n e η) (α : ℝ)
    {Z : Matrix (Fin n) (Fin n) ℝ} {δ : ℂ} {x : Fin n → ℂ}
    (hv : Z.map Complex.ofRealHom *ᵥ x = δ • x) (hx : ∑ j, x j ≠ 0) :
    ∃ v : Vec n ℂ, cmplx (realTable α e Z) *ᵥ v = ((α:ℂ) + δ) • v ∧ v 0 ≠ 0 := by
  let F := (leftLift n e).map Complex.ofRealHom
  let G := (rightLift n e).map Complex.ofRealHom
  have hgf : G * F = 1 := by
    unfold G F
    rw [← Matrix.map_mul,lift_product h,Matrix.map_one] <;> simp
  have ht : cmplx (realTable α e Z) =
      (α:ℂ) • (1 : Mat n ℂ) + F * (Z.map Complex.ofRealHom * G) := by
    unfold F G cmplx realTable
    rw [← Matrix.map_mul,← Matrix.map_mul]
    ext i j
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      map_add, map_mul, Matrix.one_apply]
    split <;> simp
  refine ⟨F *ᵥ x, ?_, ?_⟩
  · rw [ht, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, add_smul,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec x G F,hgf,Matrix.one_mulVec,hv, Matrix.mulVec_smul]
  · have hne := sub_pos.mpr h.2.2.1
    simp [F,leftLift, Matrix.mulVec, dotProduct, ← Finset.mul_sum,hx]
    constructor
    · exact_mod_cast sub_ne_zero.mpr h.2.1.ne
    · exact_mod_cast hne.ne'

