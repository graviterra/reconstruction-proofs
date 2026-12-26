module
public import TetraStereo.ConstructionLaw
/-! Graviterra • density of exact rational Schur data. -/
open Matrix Filter Topology
namespace Graviterra.Construction
@[expose] public noncomputable section
variable {n : ℕ} {K : Type} [Field K]

abbrev Aux (n : ℕ) (K : Type) := Mat n K × Vec n K × Vec n K × K
abbrev Point (n : ℕ) := Aux n ℝ × Vec n ℝ × Vec n ℝ
def liftAux (q : Aux n ℚ) : Aux n ℝ :=
  (cast q.1,castv q.2.1,castv q.2.2.1,(q.2.2.2:ℝ))

theorem denseAux : DenseRange (liftAux (n := n)) := by
  have h : DenseRange (castv (n := n)) :=
    DenseRange.piMap (fun _ => Rat.denseRange_cast)
  exact dense_cast.prodMap (h.prodMap (h.prodMap Rat.denseRange_cast))

def adjust (x y : Vec n K) (l : K) : Mat n K := Matrix.of fun i j => l*x i*y j
def decode (q : Aux n K) : Mat n K :=
  (mask n K)⁻¹ * (project (mask n K) q.1 - adjust q.2.1 q.2.2.1 q.2.2.2)

lemma decode_cast (q : Aux n ℚ) : cast (decode q) = decode (liftAux q) := by
  rw [decode,mul_cast,inv_cast,cast_mask,decode]
  congr 1
  ext i j
  by_cases h : i=j <;> by_cases hj : j=0 <;> simp [project,liftAux,adjust,cast,castv,mask,h,hj]

lemma decode_cont : Continuous (decode (n := n) (K := ℝ)) := by
  refine continuous_const.mul (continuous_matrix fun i j => ?_)
  simp only [Matrix.sub_apply,project,adjust,Matrix.of_apply]
  fun_prop

lemma restore_legal (q : Aux n ℚ) (b : Vec n ℚ) :
    Legal (mask n ℚ)
      (mask n ℚ * restore b (decode q) + adjust q.2.1 q.2.2.1 q.2.2.2) := by
  intro i j h
  have hj := ((mask_zero_iff _ _).mp h).2
  rw [Matrix.add_apply,Matrix.mul_apply]
  simp only [restore_unchanged _ _ _ _ hj]
  rw [← Matrix.mul_apply,decode,Matrix.mul_nonsing_inv_cancel_left _ _
    ((Matrix.isUnit_iff_isUnit_det _).mp unit_mask)]
  simp [project,h]

theorem transfer {T : Mat n ℝ} (b : Vec n ℚ)
    (ho : (obs T).det ≠ 0) (hc : T * frame T = frame T * cast (companion b))
    (α : ℝ) (x y : Vec n ℝ)
    (hr : T *ᵥ y = α • y)
    (hl : (x ᵥ* mask n ℝ) ᵥ* T = α • (x ᵥ* mask n ℝ)) :
    ∃ (X Y : Mat n ℝ → Vec n ℝ), ContinuousAt X T ∧ ContinuousAt Y T ∧ X T = x ∧ Y T = y ∧
      ∀ U, (obs U).det ≠ 0 →
        let B := mask n ℝ * restore (castv b) U
        B *ᵥ Y U = α • (mask n ℝ *ᵥ Y U) ∧ X U ᵥ* B = α • (X U ᵥ* mask n ℝ) := by
  let F := frame T
  have hF : IsUnit F.det := isUnit_iff_ne_zero.mpr (frame_det ho)
  let u := F⁻¹ *ᵥ y
  let l := x ᵥ* mask n ℝ
  let w := l ᵥ* F
  have hvr : F *ᵥ u = y := by
    unfold u
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hF, Matrix.one_mulVec]
  have hwl : w ᵥ* F⁻¹ = l := by
    dsimp only [w]
    rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hF, Matrix.vecMul_one]
  have huv : cast (companion b) *ᵥ u = α • u := by
    apply Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det F).mpr hF)
    rw [Matrix.mulVec_mulVec, ← hc, ← Matrix.mulVec_mulVec, Matrix.mulVec_smul, hvr,hr]
  have huw : w ᵥ* cast (companion b) = α • w := by
    dsimp only [w,l,F]
    rw [Matrix.vecMul_vecMul,hc.symm, ← Matrix.vecMul_vecMul,hl,Matrix.smul_vecMul]
  let X := fun U => unrow (w ᵥ* (frame U)⁻¹)
  let Y := fun U => frame U *ᵥ u
  have hrC : Continuous (fun A : Mat n ℝ => A *ᵥ u) := continuous_id.matrix_mulVec continuous_const
  have hlC : Continuous (fun A : Mat n ℝ => unrow (w ᵥ* A)) := by
    refine continuous_pi fun i => ?_
    simp only [unrow]
    split <;> fun_prop
  have hI : ContinuousAt Inv.inv F :=
    continuousAt_matrix_inv _ (by rw [Ring.inverse_eq_inv'];exact continuousAt_inv₀ (isUnit_iff_ne_zero.mp hF))
  refine ⟨X,Y,hlC.continuousAt.comp (f := fun U => (frame U)⁻¹) (hI.comp (f := frame) (frame_cont ho)),
    hrC.continuousAt.comp (frame_cont ho),?_,hvr,?_⟩
  · change unrow (w ᵥ* F⁻¹) = x
    rw [hwl,unrow_mask]
  intro U h
  let S := restore (castv b) U
  have hAS : S * frame U = frame U * cast (companion b) := by
    refine restore_conjugates _ _ _ ?_ (fun i => by simp [cast,companion,castv]) h
    intro j i
    by_cases he : i = j.succ <;> simp [cast,companion_step,he]
  have hd := isUnit_iff_ne_zero.mpr (frame_det h)
  dsimp only [X,Y]
  constructor
  · rw [← Matrix.mulVec_mulVec,Matrix.mulVec_mulVec _ _ (frame U),hAS,
      ← Matrix.mulVec_mulVec,huv,Matrix.mulVec_smul, Matrix.mulVec_smul]
  · have ha : (frame U)⁻¹ * S = cast (companion b) * (frame U)⁻¹ := by
      calc
        _ = (frame U)⁻¹ * (S * frame U) * (frame U)⁻¹ := by
          simp [← Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_right _ _ hd]
        _ = _ := by rw [hAS,Matrix.nonsing_inv_mul_cancel_left _ _ hd]
    rw [← Matrix.vecMul_vecMul,mask_unrow,Matrix.vecMul_vecMul,ha,
      ← Matrix.vecMul_vecMul,huw,Matrix.smul_vecMul]


lemma companion_cast (b : Vec n ℚ) : companion (castv b) = cast (companion b) := by
  ext i j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · simp [cast,castv,companion]
  · by_cases h : i=k.succ <;> simp [cast,castv,companion,h]

theorem augmented_density {T : Mat n ℝ} (b : Vec n ℚ)
    (ho : (obs T).det ≠ 0) (hc : T * frame T = frame T * cast (companion b))
    (α : ℝ) (x y : Vec n ℝ)
    (hr : T *ᵥ y = α • y)
    (hl : (x ᵥ* mask n ℝ) ᵥ* T = α • (x ᵥ* mask n ℝ))
    (f g : Vec n ℝ) (l : ℝ)
    (hL : Legal (mask n ℝ) (mask n ℝ * T + adjust f g l))
    (V : Set (Point n)) (hV : V ∈ 𝓝 ((mask n ℝ*T,f,g,l),x,y)) :
    ∃ (q : Aux n ℚ) (X Y : Vec n ℝ), (liftAux q,X,Y) ∈ V ∧
      Legal (mask n ℚ) (q.1 + adjust q.2.1 q.2.2.1 q.2.2.2) ∧
      cast q.1 *ᵥ Y = α • (mask n ℝ *ᵥ Y) ∧ X ᵥ* cast q.1 = α • (X ᵥ* mask n ℝ) := by
  obtain ⟨X,Y,hX,hY,hx,hy,hXY⟩ := transfer b ho hc α x y hr hl
  let p : Aux n ℝ := (mask n ℝ * T + adjust f g l,f,g,l)
  have hp : decode p = T := by
    simp only [p,decode,project_fixed mask_entries hL,add_sub_cancel_right]
    rw [Matrix.nonsing_inv_mul_cancel_left _ _ ((Matrix.isUnit_iff_isUnit_det _).mp unit_mask)]
  have hf : orbit (castv b) T = T := by
    rw [orbit,companion_cast,←hc,Matrix.mul_assoc,Matrix.mul_nonsing_inv _
      (isUnit_iff_ne_zero.mpr (frame_det ho)),Matrix.mul_one]
  have hd : Tendsto decode (𝓝 p) (𝓝 T) := hp ▸ (decode_cont.tendsto p)
  have h₁ : ∀ᶠ r in 𝓝 p, (obs (decode r)).det ≠ 0 :=
    hd.eventually (obs_cont.matrix_det.continuousAt.eventually_ne ho)
  have h₂ : ∀ᶠ r in 𝓝 p,
      ((mask n ℝ * orbit (castv b) (decode r),r.2),X (decode r),Y (decode r)) ∈ V := by
    have hm := tendsto_const_nhds (x := mask n ℝ) |>.mul ((orbit_cont (castv b) ho).tendsto.comp hd)
    have ht := (hm.prodMk_nhds ((continuous_snd.tendsto p))).prodMk_nhds
      ((hX.tendsto.comp hd).prodMk_nhds (hY.tendsto.comp hd))
    rw [hf,hx,hy] at ht
    exact ht hV
  obtain ⟨U,hU,hopen,hmem⟩ := mem_nhds_iff.mp (h₁.and h₂)
  obtain ⟨r,hr'⟩ := denseAux.exists_mem_open hopen ⟨p,hmem⟩
  obtain ⟨h₁',h₂'⟩ := hU hr'
  let q : Aux n ℚ := (mask n ℚ * restore b (decode r),r.2)
  have he : cast q.1 = mask n ℝ * restore (castv b) (decode (liftAux r)) := by
    simp only [q,mul_cast,cast_mask,restore_cast,decode_cast]
  refine ⟨q,X (decode (liftAux r)),Y (decode (liftAux r)),?_,restore_legal r b,?_⟩
  · rw [liftAux,he,←orbit_eq _ h₁']
    exact h₂'
  · rw [he]
    exact hXY _ h₁'

