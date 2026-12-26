module
public import TetraStereo.ConstructionDegree

/-!
Graviterra • persistence under rational realization for arbitrary invertible masks
with a universally absorbing first column, including any open reward constraints.
-/
open Matrix Filter Topology
namespace Graviterra.Construction
@[expose] public noncomputable section
variable {n : ℕ} {K : Type} [Field K]

lemma mul_cast (P T : Mat n ℚ) : cast (P*T) = cast P * cast T := by
  unfold cast
  rw [Matrix.map_mul]

lemma cast_mask : cast (mask n ℚ) = mask n ℝ := by
  ext i j
  by_cases hi : i=j <;> by_cases hj : j=0 <;> simp [mask,cast,hi,hj]

lemma unit_mask : IsUnit (mask n K) :=
  Matrix.vecMul_surjective_iff_isUnit.mp (fun y => ⟨_,mask_unrow y⟩)

def Legal (Q B : Mat n K) := ∀ i j, Q i j = 0 → B i j = 0

def project (Q B : Mat n K) : Mat n K := Matrix.of fun i j => Q i j * B i j

lemma project_fixed {Q B : Mat n K} (hq : ∀ i j, Q i j = 0 ∨ Q i j = 1)
    (hb : Legal Q B) : project Q B = B := by
  ext i j
  rcases hq i j with h|h <;> simp [project,h]
  exact (hb i j h).symm

lemma project_cast (Q B : Mat n ℚ) : cast (project Q B) = project (cast Q) (cast B) := by
  ext i j; simp [project,cast]

theorem rational_any {T : Mat n ℝ} (Q : Mat n ℚ) (hq : IsUnit Q)
    (he : ∀ i j, cast Q i j = 0 ∨ cast Q i j = 1)
    (h0 : ∀ i, Q i 0 ≠ 0)
    (hm : Legal (cast Q) (cast Q * T)) (ho : (obs T).det ≠ 0)
    (C : Mat n ℚ) (hs : ∀ (j : Fin n) i, C i j.castSucc = if i = j.succ then 1 else 0)
    (V : Set (Mat n ℝ)) (hv : V ∈ 𝓝 (frame T)) :
    ∃ (S : Mat n ℚ) (F : Mat n ℝ),
      Legal Q (Q * S) ∧ F ∈ V ∧ F.det ≠ 0 ∧ cast S * F = F * cast C := by
  have h1 : ∀ᶠ A in 𝓝 T, frame A ∈ V := (frame_cont ho).tendsto hv
  have h2 : ∀ᶠ A in 𝓝 T, (obs A).det ≠ 0 := obs_cont.matrix_det.continuousAt.eventually_ne ho
  let f : Mat n ℝ → Mat n ℝ := fun X => cast Q⁻¹ * project (cast Q) X
  have hf : Continuous f := by
    have hg : Continuous (project (cast Q)) := by
      refine continuous_matrix fun i j => ?_
      simp only [project,Matrix.of_apply]
      fun_prop
    exact continuous_const.mul hg
  have he₁ : cast Q⁻¹ * cast Q = 1 := by
    rw [← mul_cast, Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det Q |>.mp hq)]
    ext i j; by_cases h : i=j <;> simp [cast,h,Matrix.one_apply]
  have hfix : f (cast Q * T) = T := by
    unfold f
    rw [project_fixed he hm,← Matrix.mul_assoc,he₁,one_mul]
  have hc : Tendsto f (𝓝 (cast Q * T)) (𝓝 T) := by
    simpa only [hfix] using (hf.tendsto (cast Q * T))
  obtain ⟨U,hU,hopen,hmem⟩ := mem_nhds_iff.mp (hc (h1.and h2))
  obtain ⟨A,hA⟩ := dense_cast.exists_mem_open hopen ⟨cast Q * T,hmem⟩
  have ha := hU hA
  let X := Q⁻¹ * project Q A
  have hx : cast X = f (cast A) := by unfold X f; rw [mul_cast,project_cast]
  change frame (f (cast A)) ∈ V ∧ (obs (f (cast A))).det ≠ 0 at ha
  rw [← hx] at ha
  let c : Vec n ℚ := fun i => C i (Fin.last n)
  refine ⟨restore c X,frame (cast X),?_,ha.1,frame_det ha.2,?_⟩
  · intro i j hj
    have hj' : j ≠ 0 := by rintro rfl;exact h0 i hj
    have he₂ : Q * X = project Q A := by
      unfold X
      rw [Matrix.mul_nonsing_inv_cancel_left _ _ (Matrix.isUnit_iff_isUnit_det Q |>.mp hq)]
    rw [Matrix.mul_apply]
    simp only [restore_unchanged _ _ _ _ hj']
    rw [← Matrix.mul_apply,he₂]
    simp [project,hj]
  · rw [restore_cast]
    refine restore_conjugates _ _ _ ?_ (fun _ => rfl) ha.2
    intro j i
    by_cases h : i = j.succ <;> simp [cast, hs,h]


theorem approx_any {T : Mat n ℝ} (Q : Mat n ℚ) (hq : IsUnit Q)
    (he : ∀ i j, cast Q i j = 0 ∨ cast Q i j = 1)
    (h0 : ∀ i, Q i 0 ≠ 0)
    (hm : Legal (cast Q) (cast Q * T)) (ho : (obs T).det ≠ 0)
    (C : Mat n ℚ) (hs : ∀ (j : Fin n) i, C i j.castSucc = if i = j.succ then 1 else 0)
    (hc : T * frame T = frame T * cast C)
    (α η : ℝ) (v z : Vec n ℝ) (hv : Eligible v η) (hz : Eligible z η)
    (hr : T *ᵥ v = α • v)
    (hl : (z ᵥ* cast Q) ᵥ* T = α • (z ᵥ* cast Q))
    (D : Set (Mat n ℝ)) (hD : D ∈ 𝓝 (cast Q * T)) :
    ∃ (B : Mat n ℚ) (x y : Vec n ℝ), Legal Q B ∧ cast B ∈ D ∧ Eligible x η ∧
      Eligible y η ∧ cast B *ᵥ y = α • (cast Q *ᵥ y) ∧
      x ᵥ* cast B = α • (x ᵥ* cast Q) := by
  let F := frame T
  have hF : IsUnit F.det := isUnit_iff_ne_zero.mpr (frame_det ho)
  let u := F⁻¹ *ᵥ v
  let l := z ᵥ* cast Q
  let w := l ᵥ* F
  have hvr : F *ᵥ u = v := by
    rw [show u = _ from rfl, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hF, Matrix.one_mulVec]
  have hwl : w ᵥ* F⁻¹ = l := by
    dsimp only [w]
    rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hF, Matrix.vecMul_one]
  have huv : cast C *ᵥ u = α • u := by
    apply Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det F).mpr hF)
    rw [Matrix.mulVec_mulVec, ← hc, ← Matrix.mulVec_mulVec, Matrix.mulVec_smul, hvr,hr]
  have huw : w ᵥ* cast C = α • w := by
    dsimp only [w,l,F]
    rw [Matrix.vecMul_vecMul,hc.symm, ← Matrix.vecMul_vecMul,hl,Matrix.smul_vecMul]
  have hq' := (Matrix.isUnit_iff_isUnit_det Q).mp hq
  have h1 : cast (1 : Mat n ℚ) = 1 := by
    ext i j
    by_cases h : i=j <;> simp [cast,h,Matrix.one_apply]
  have hq₁ : cast Q * cast Q⁻¹ = 1 := by rw [← mul_cast,Matrix.mul_nonsing_inv _ hq',h1]
  have hq₂ : cast Q⁻¹ * cast Q = 1 := by rw [← mul_cast,Matrix.nonsing_inv_mul _ hq',h1]
  let V : Set (Mat n ℝ) := {A | Eligible (A *ᵥ u) η ∧
    Eligible ((w ᵥ* A⁻¹) ᵥ* cast Q⁻¹) η ∧ cast Q * (A * cast C * A⁻¹) ∈ D}
  have hvN : V ∈ 𝓝 F := by
    have hrC : Continuous (fun A : Mat n ℝ => A *ᵥ u) :=
      continuous_id.matrix_mulVec continuous_const
    have hlC : Continuous (fun A : Mat n ℝ => (w ᵥ* A) ᵥ* cast Q⁻¹) :=
      (continuous_const.matrix_vecMul continuous_id).matrix_vecMul continuous_const
    have hI : ContinuousAt Inv.inv F :=
      continuousAt_matrix_inv _ (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ (isUnit_iff_ne_zero.mp hF))
    have huN : {x : Vec n ℝ | Eligible x η} ∈ 𝓝 (F *ᵥ u) :=
      (open_eligible _).mem_nhds (by rw [hvr];exact hv)
    have hwN : {x : Vec n ℝ | Eligible x η} ∈ 𝓝 ((w ᵥ* F⁻¹) ᵥ* cast Q⁻¹) :=
      (open_eligible _).mem_nhds (by
        rw [hwl,show l = _ from rfl, Matrix.vecMul_vecMul,hq₁, Matrix.vecMul_one]; exact hz)
    have h₁ : {A : Mat n ℝ | Eligible (A *ᵥ u) η} ∈ 𝓝 F := hrC.continuousAt.tendsto huN
    have h₂ : {A : Mat n ℝ | Eligible ((w ᵥ* A⁻¹) ᵥ* cast Q⁻¹) η} ∈ 𝓝 F :=
      (hlC.continuousAt.comp (f := Inv.inv) hI).tendsto hwN
    have h₃ : {A : Mat n ℝ | cast Q * (A * cast C * A⁻¹) ∈ D} ∈ 𝓝 F := by
      have ha : ContinuousAt (fun A : Mat n ℝ => cast Q * (A * cast C * A⁻¹)) F :=
        continuousAt_const.mul ((continuousAt_id.mul continuousAt_const).mul hI)
      have hD' : D ∈ 𝓝 (cast Q * (F * cast C * F⁻¹)) := by
        rw [← hc,Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hF,mul_one]
        exact hD
      exact ha.tendsto hD'
    exact inter_mem h₁ (inter_mem h₂ h₃)
  obtain ⟨S,A,hS,hAV,hAd,hAS⟩ := rational_any Q hq he h0 hm ho C hs V hvN
  have hd := isUnit_iff_ne_zero.mpr hAd
  refine ⟨Q * S,(w ᵥ* A⁻¹) ᵥ* cast Q⁻¹,A *ᵥ u,hS,?_,hAV.2.1,hAV.1,?_,?_⟩
  · rw [mul_cast]
    have hD' := hAV.2.2
    rw [← hAS,Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hd,mul_one] at hD'
    exact hD'
  · rw [mul_cast,← Matrix.mulVec_mulVec,Matrix.mulVec_mulVec _ (cast S) A,hAS,
      ← Matrix.mulVec_mulVec,huv,Matrix.mulVec_smul, Matrix.mulVec_smul]
  · have ha : A⁻¹ * cast S = cast C * A⁻¹ := by
      calc
        _ = A⁻¹ * (cast S * A) * A⁻¹ := by simp [← Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_right _ _ hd]
        _ = _ := by rw [hAS,Matrix.nonsing_inv_mul_cancel_left _ _ hd]
    rw [mul_cast,← Matrix.vecMul_vecMul,Matrix.vecMul_vecMul _ _ (cast Q),hq₂,Matrix.vecMul_one,
      Matrix.vecMul_vecMul,ha,← Matrix.vecMul_vecMul,huw,Matrix.smul_vecMul]

