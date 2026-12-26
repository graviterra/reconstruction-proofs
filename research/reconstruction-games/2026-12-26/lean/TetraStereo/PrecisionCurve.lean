module
public import TetraStereo.PrecisionPath
/-! Graviterra · Arithmetic precision for simultaneous law prescription. -/
@[expose] public noncomputable section
open Matrix Finset Filter Topology
open scoped Classical
namespace Graviterra.Construction.Precision
open Graviterra.Absorption.Small
variable {n k m : ℕ} {ε : ℝ}

open Graviterra.Laws Graviterra.Absorption
theorem exact_split (α a : ℝ) (ha : a ≠ 0) (M : Mat (n+1) ℝ) (P R x y : Vec (n+1) ℝ)
    (hx : 0 < x 0) (hy : 0 < y 0) (χ ψ : ℝ) (hP : P ⬝ᵥ x = 0) (hR : R ⬝ᵥ y = 0)
    (E : Mat (n+1) ℝ) (hE : E = α • mask (n+1) ℝ + a • M + vecMulVec P R)
    (hm : ∀ i, i ≠ 0 → M i i = 0) :
    let F := force ((a/a^(n+2)) • P) χ x
    let G := force ((-a⁻¹) • R) ψ y
    Legal (mask (n+1) ℝ) (E + adjust F G (a^(n+2))) ∧
      -(F ⬝ᵥ x) = χ ∧ -(G ⬝ᵥ y) = ψ ∧
      (exposePoint ((E,F,G,a^(n+2)),x,y)).1 = translated α a (blocksAt M P (a^n • R)
        (Pi.single 0 (χ/x 0)) (Pi.single 0 (ψ/y 0)) (a^(n+1))) := by
  intro F G
  refine ⟨?_,force_sum hx (by rw [smul_dotProduct,hP,smul_zero]) _,
    force_sum hy (by rw [smul_dotProduct,hR,smul_zero]) _,?_⟩
  · intro i j hz
    obtain ⟨rfl,hi⟩ := (mask_zero_iff _ _).mp hz
    rw [hE]
    simp [hm i hi,vecMulVec,adjust,F,G,force,Pi.single_apply,hi,hz]
    field_simp
    ring
  rw [hE]
  simp only [exposePoint,translated,blocksAt,Prod.mk.injEq]
  refine ⟨?_,?_,?_,?_⟩
  · ext i j
    simp [vecMulVec,adjust,F,G,force,pow_succ]
    field_simp
    ring
  · ext i
    simp [F,force,pow_succ]
    field_simp
  · ext i
    simp [G,force,pow_succ]
    field_simp
  · ring

theorem curve (α : ℝ) (ha : Irrational α) (hd : (minpoly ℚ α).natDegree = n+1+1)
    {x y : Vec (n+1) ℝ} (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (χ ψ : ℝ) :
    ∃ (N : ℝ) (T₀ : ℝ → Mat (n+1) ℝ) (F₀ G₀ : ℝ → Vec (n+1) ℝ),
    0 < N ∧ reg T₀ ∧ (∀ i, MeromorphicAt (fun a => F₀ a i) 0) ∧
    (∀ i, MeromorphicAt (fun a => G₀ a i) 0) ∧ ∀ᶠ a in 𝓝[>] (0:ℝ),
    let T := T₀ a
    let F := F₀ a
    let G := G₀ a
    (obs T).det ≠ 0 ∧ T * frame T = frame T * cast (companion
        (fun i => -(minpoly ℚ α).coeff i.val)) ∧
      T *ᵥ y = α • y ∧ (x ᵥ* mask (n+1) ℝ) ᵥ* T = α • (x ᵥ* mask (n+1) ℝ) ∧
      Legal (mask (n+1) ℝ) (mask (n+1) ℝ*T + adjust F G (a^(n+2))) ∧
      -(F ⬝ᵥ x) = χ ∧ -(G ⬝ᵥ y) = ψ ∧
      ∀ i j, |reward (exposePoint ((mask (n+1) ℝ*T,F,G,a^(n+2)),x,y)).1 i j -
        α * (physical 0 i j:ℝ)| < a * N := by
  obtain ⟨c,hc⟩ := near_law α ha hd hx hy
  let L := bottom (centered x y)
  let M := (contrast x)ᵀ * (((rigidShift L)ᵀ * L) * contrast y)
  let P := (contrast x)ᵀ *ᵥ Pi.single 0 1
  obtain ⟨U,hU,hud⟩ := continuous_R c L y
  let p a := blocksAt M P (U a) (Pi.single 0 (χ/x 0)) (Pi.single 0 (ψ/y 0)) (a^(n+1))
  let N : ℝ := 1 + ∑ i, ∑ j, |reward (p 0) i j|
  have hN : 0 < N := by unfold N;positivity
  have hg : ∀ᶠ a in 𝓝 (0:ℝ), ∀ i j, |reward (p a) i j| < N := by
    simp only [eventually_all]
    intro i j
    have hct : Continuous (fun a => |reward (p a) i j|) := by
      simp only [p,blocksAt,reward,Matrix.sub_apply,vecMulVec,Matrix.of_apply,
        Pi.sub_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul]
      fun_prop
    apply hct.continuousAt.eventually_lt continuousAt_const
    have h₁ := single_le_sum (f := fun j => |reward (p 0) i j|) (fun _ _ => abs_nonneg _) (mem_univ j)
    have h₂ := single_le_sum (f := fun i => ∑ j, |reward (p 0) i j|)
      (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ i)
    exact (h₁.trans h₂).trans_lt (lt_add_of_pos_left _ zero_lt_one)
  let T₀ a := lawTable α x y (defect a L c)
  let F₀ (a : ℝ) := force ((a/a^(n+2)) • P) χ x
  let G₀ (a : ℝ) := force ((-a⁻¹) • (erased (defect a L c) ᵥ* contrast y)) ψ y
  refine ⟨N,T₀,F₀,G₀,hN,reg.target _ _ _ _ _,?_,?_,?_⟩
  · intro i
    simp only [F₀,force,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    fun_prop
  · intro i
    simp only [G₀,force,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,vecMul,dotProduct,erased]
    apply MeromorphicAt.fun_sub _ (by fun_prop)
    apply MeromorphicAt.fun_mul (by fun_prop)
    apply MeromorphicAt.fun_sum
    intro j _
    apply MeromorphicAt.fun_mul (reg.defect_reg L c 0 j)
    fun_prop
  filter_upwards [hc,hg.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
    with a hh hv hp
  obtain ⟨ho,hf⟩ := hh
  have ha' : 0 < a := hp
  let D := defect a L c
  let R := erased D ᵥ* contrast y
  let T := lawTable α x y D
  have hP : P ⬝ᵥ x = 0 := by
    unfold P
    rw [Matrix.mulVec_transpose,←Matrix.dotProduct_mulVec,
      contrast_mul (hx 0),dotProduct_zero]
  have hR : R ⬝ᵥ y = 0 := by
    unfold R
    rw [←Matrix.dotProduct_mulVec,contrast_mul (hy 0),dotProduct_zero]
  have hM (i) (hi : i ≠ 0) : M i i = 0 := by
    revert hi
    refine Fin.cases (by simp) (fun j _ => ?_) i
    simp [M,Matrix.mul_apply,contrast,Function.swap]
    simpa [Matrix.mul_apply] using rigid_diagonal L (bottom_nonzero hx hy) j
  have hE : mask (n+1) ℝ * T = α • mask (n+1) ℝ + a • M + vecMulVec P R := by
    unfold T
    rw [law_expansion, show D = a • ((rigidShift L)ᵀ * L) +
      vecMulVec (Pi.single 0 1) (erased D) from defect_decomp a L c,
      Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul, Matrix.vecMulVec_mul,
      Matrix.mul_vecMulVec,← add_assoc]
  obtain ⟨hL,h₁,h₂,he⟩ := exact_split α a ha'.ne' M P R x y (hx 0) (hy 0)
    χ ψ hP hR _ hE hM
  refine ⟨ho,hf,law_right _ _ _ (hy 0) D,law_left _ _ _ (hx 0) D,hL,h₁,h₂,fun i j => ?_⟩
  have hy' := hv i j
  simp only [p,hud a ha'.ne'] at hy'
  rw [he,translated_reward,abs_mul,abs_of_pos ha']
  exact mul_lt_mul_of_pos_left hy' ha'

end Graviterra.Construction.Precision


