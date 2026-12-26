module
public import TetraStereo.ConstructionApprox
/-! Graviterra • dense two-sided equalizers with a vanishing transformed reward error. -/
open Matrix Filter Topology
namespace Graviterra.Construction
@[expose] public noncomputable section
variable {n : ℕ}

abbrev Output (n : ℕ) := Aux n ℝ × Vec n ℝ × ℝ × Vec n ℝ × ℝ

def exposePoint (p : Point n) : Output n :=
  let E := p.1.1
  let F := p.1.2.1
  let G := p.1.2.2.1
  let l := p.1.2.2.2
  ((E + adjust F G l,l • F,l • G,l),p.2.1,-(F ⬝ᵥ p.2.1),p.2.2,-(G ⬝ᵥ p.2.2))

theorem expose_cont : Continuous (exposePoint (n := n)) := by
  have ht : Continuous (fun p : Point n => adjust p.1.2.1 p.1.2.2.1 p.1.2.2.2) := by
    refine continuous_matrix fun i j => ?_
    simp only [adjust,Matrix.of_apply]
    fun_prop
  change Continuous (fun p : Point n => exposePoint p)
  simp only [exposePoint,dotProduct]
  fun_prop

def force (w : Vec n ℝ) (z : ℝ) (u : Vec n ℝ) : Vec n ℝ := w - Pi.single 0 (z/u 0)

theorem force_sum {u w : Vec n ℝ} (hu : 0 < u 0) (h : w ⬝ᵥ u = 0) (z : ℝ) :
    -(force w z u ⬝ᵥ u) = z := by
  rw [force,sub_dotProduct,h,single_dotProduct,div_mul_cancel₀ _ hu.ne',zero_sub,neg_neg]

def vanish (α : ℝ) (M : Mat n ℝ) (P : Vec n ℝ) (x y : Vec n ℝ)
    (χ ψ a : ℝ) : Output n :=
  ((α • mask n ℝ + a • M - vecMulVec (a • P) (Pi.single 0 (ψ/y 0)),a • P,0,0),
    x,χ,y,ψ)

theorem vanish_cont (α : ℝ) (M : Mat n ℝ) (P : Vec n ℝ) (x y : Vec n ℝ) (χ ψ : ℝ) :
    Continuous (vanish α M P x y χ ψ) := by
  have ht : Continuous (fun a : ℝ => vecMulVec (a • P) (Pi.single (0:Fin (n+1)) (ψ/y 0))) := by
    refine continuous_matrix fun i j => ?_
    simp only [vecMulVec,Matrix.of_apply]
    fun_prop
  unfold vanish
  fun_prop

theorem erase_term (α a : ℝ) (ha : a ≠ 0) (M : Mat n ℝ) (P R x y : Vec n ℝ)
    (hx : 0 < x 0) (hy : 0 < y 0) (χ ψ : ℝ) (hP : P ⬝ᵥ x = 0) (hR : R ⬝ᵥ y = 0)
    (E : Mat n ℝ) (hE : E = α • mask n ℝ + a • M + vecMulVec P R)
    (hm : ∀ i, i ≠ 0 → M i i = 0)
    (V : Set (Output n)) (hv : V ∈ 𝓝 (vanish α M P x y χ ψ a)) :
    ∃ F G : Vec n ℝ, ∃ l : ℝ, 0 < l ∧ Legal (mask n ℝ) (E + adjust F G l) ∧
      -(F ⬝ᵥ x) = χ ∧ -(G ⬝ᵥ y) = ψ ∧ exposePoint ((E,F,G,l),x,y) ∈ V := by
  let F := fun l : ℝ => force ((a/l) • P) χ x
  let G := force ((-a⁻¹) • R) ψ y
  let U : Vec n ℝ := Pi.single (0 : Fin (n+1)) (χ/x 0)
  let p : ℝ → Output n := fun l =>
    ((E + vecMulVec (a • P - l • U) G,a • P - l • U,l • G,l),x,χ,y,ψ)
  have hc : Continuous p := by
    have h : Continuous (fun l : ℝ => vecMulVec (a • P - l • U) G) := by
      refine continuous_matrix fun i j => ?_
      simp only [vecMulVec,Matrix.of_apply]
      fun_prop
    unfold p
    fun_prop
  have h₀ : p 0 = vanish α M P x y χ ψ a := by
    simp only [p,vanish,zero_smul,sub_zero]
    congr 2
    rw [hE]
    ext i j
    simp [G,force,vecMulVec,Pi.single_apply]
    split_ifs <;> field_simp <;> ring
  have hne : ∀ᶠ l in 𝓝 (0:ℝ), p l ∈ V := hc.continuousAt.tendsto (by rw [h₀];exact hv)
  obtain ⟨l,hl,hlv⟩ := (show ∀ᶠ l in 𝓝[>] (0:ℝ), 0 < l ∧ p l ∈ V from
    (eventually_mem_nhdsWithin.and (hne.filter_mono nhdsWithin_le_nhds))).exists
  have hel : l • F l = a • P - l • U := by
    unfold F force U
    rw [smul_sub, smul_smul,mul_div_cancel₀ _ hl.ne']
  refine ⟨F l,G,l,hl,?_,?_⟩
  · intro i j hz
    obtain ⟨rfl,hi⟩ := (mask_zero_iff _ _).mp hz
    rw [hE]
    simp [hm i hi,vecMulVec,adjust,F,G,force,Pi.single_apply,hi,hz]
    field_simp
    ring
  · have hf : -(F l ⬝ᵥ x) = χ := force_sum hx (by rw [smul_dotProduct,hP,smul_zero]) _
    have hg : -(G ⬝ᵥ y) = ψ := force_sum hy (by rw [smul_dotProduct,hR,smul_zero]) _
    have hadj : adjust (F l) G l = vecMulVec (l • F l) G := rfl
    refine ⟨hf,hg,?_⟩
    rw [exposePoint]
    simp only [hf,hg,hadj,hel]
    exact hlv


theorem exact_law (α : ℝ) (ha : Irrational α) (hd : (minpoly ℚ α).natDegree = n+1+1)
    {x y : Vec (n+1) ℝ} (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (χ ψ : ℝ) (V : Set (Output (n+1)))
    (hvopen : IsOpen V) (hV : V ∈ 𝓝 ((α • mask (n+1) ℝ,0,0,0),x,χ,y,ψ)) :
    ∃ (T : Mat (n+1) ℝ) (F G : Vec (n+1) ℝ) (l : ℝ), 0 < l ∧
      (obs T).det ≠ 0 ∧ T * frame T = frame T * cast (companion
        (fun i => -(minpoly ℚ α).coeff i.val)) ∧
      T *ᵥ y = α • y ∧ (x ᵥ* mask (n+1) ℝ) ᵥ* T = α • (x ᵥ* mask (n+1) ℝ) ∧
      Legal (mask (n+1) ℝ) (mask (n+1) ℝ*T + adjust F G l) ∧
      -(F ⬝ᵥ x) = χ ∧ -(G ⬝ᵥ y) = ψ ∧
      exposePoint ((mask (n+1) ℝ*T,F,G,l),x,y) ∈ V := by
  obtain ⟨c,hc⟩ := near_law α ha hd hx hy
  let L := bottom (centered x y)
  let M := (contrast x)ᵀ * (((rigidShift L)ᵀ * L) * contrast y)
  let P := (contrast x)ᵀ *ᵥ Pi.single 0 1
  have hv : ∀ᶠ a in 𝓝 (0:ℝ), vanish α M P x y χ ψ a ∈ V :=
    (vanish_cont α M P x y χ ψ).continuousAt.tendsto (by
      simpa [vanish] using hV)
  obtain ⟨a,⟨ho,hf⟩,hV',ha'⟩ :=
    (hc.and ((hv.filter_mono nhdsWithin_le_nhds).and (eventually_mem_nhdsWithin))).exists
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
  obtain ⟨F,G,l,hl,hLeg,hf₁,hg₁,hpt⟩ := erase_term α a (show 0 < a from ha').ne' M P R x y
    (hx 0) (hy 0) χ ψ hP hR _ hE hM V (hvopen.mem_nhds hV')
  exact ⟨T,F,G,l,hl,ho,hf,law_right _ _ _ (hy 0) D,law_left _ _ _ (hx 0) D,
    hLeg,hf₁,hg₁,hpt⟩

theorem dense_law (α : ℝ) (ha : Irrational α) (hd : (minpoly ℚ α).natDegree = n+1+1)
    {x y : Vec (n+1) ℝ} (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (χ ψ : ℝ) (V : Set (Output (n+1)))
    (hvopen : IsOpen V) (hV : V ∈ 𝓝 ((α • mask (n+1) ℝ,0,0,0),x,χ,y,ψ)) :
    ∃ (q : Aux (n+1) ℚ) (X Y : Vec (n+1) ℝ),
      exposePoint (liftAux q,X,Y) ∈ V ∧ 0 < q.2.2.2 ∧
      Legal (mask (n+1) ℚ) (q.1 + adjust q.2.1 q.2.2.1 q.2.2.2) ∧
      cast q.1 *ᵥ Y = α • (mask (n+1) ℝ *ᵥ Y) ∧ X ᵥ* cast q.1 = α • (X ᵥ* mask (n+1) ℝ) := by
  obtain ⟨T,F,G,l,hl,ho,hf,hr,hleft,hLeg,_,_,hpt⟩ := exact_law α ha hd hx hy
    χ ψ V hvopen hV
  let p : Point (n+1) := ((mask (n+1) ℝ*T,F,G,l),x,y)
  have hv₁ : ∀ᶠ r in 𝓝 p, exposePoint r ∈ V := expose_cont.continuousAt.tendsto
    (show V ∈ 𝓝 (exposePoint p) from (hvopen.mem_nhds hpt))
  have hv₂ : ∀ᶠ r in 𝓝 p, 0 < r.1.2.2.2 :=
    continuousAt_const.eventually_lt (show ContinuousAt (fun r : Point (n+1) =>
      r.1.2.2.2) p by fun_prop) hl
  obtain ⟨q,X,Y,⟨h₁,h₂⟩,hL,h₃,h₄⟩ := augmented_density _ ho hf α x y
    hr hleft F G l hLeg _ (hv₁.and hv₂)
  exact ⟨q,X,Y,h₁,by exact_mod_cast (show 0 < (q.2.2.2:ℝ) from h₂),hL,h₃,h₄⟩

