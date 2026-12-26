module
public import TetraStereo.PrecisionDecode
/-! Graviterra · Arithmetic precision for simultaneous law prescription. -/
@[expose] public noncomputable section
open Matrix Finset Filter Topology
open scoped Classical
namespace Graviterra.Construction.Precision
open Graviterra.Absorption.Small
variable {n k m : ℕ} {ε : ℝ}

open Graviterra.Absorption
variable {B : Scale (n+1)} {α : ℝ}

theorem transport {c : Vec n ℚ} (hc : Grid B 0 (companion c))
    {X : Mat n ℝ} {A : Mat n ℚ} (hA : Grid B 64 A)
    (he : 0 ≤ ε) (hs : ε*B.w 60 ≤ 1) (ha : Close ε B 6 X (cast A))
    (hd : 1 ≤ B.w 0*|(obs X).det|)
    (hf : X*frame X = frame X*cast (companion c))
    {x y : Vec n ℝ} (hx : ∀ i, |x i| ≤ B.w 0) (hy : ∀ i, |y i| ≤ B.w 0)
    (hr : X *ᵥ y = α • y) (hl : (x ᵥ* mask n ℝ) ᵥ* X = α • (x ᵥ* mask n ℝ)) :
    let D := mask n ℚ * restore c A
    Grid B 75 D ∧ Close ε B 26 (mask n ℝ * X) (cast D) ∧
    ∃ l r, Close.Law ε B 26 x l ∧ Close.Law ε B 26 y r ∧
      cast D *ᵥ r = α • (mask n ℝ *ᵥ r) ∧ l ᵥ* cast D = α • (l ᵥ* mask n ℝ) := by
  have ho : (obs X).det ≠ 0 := fun e => by norm_num [e] at hd
  obtain ⟨hg,hf',hi⟩ := ha.frames he
    (hd.trans (mul_le_mul_of_nonneg_right (B.mono (by decide)) (abs_nonneg _)))
    (Scale.small hs he (by decide))
  have hAo : (obs A).det ≠ 0 := by
    intro e
    apply hg
    rw [← obs_cast]
    change (liftQ (obs A)).det = _
    rw [← rat_det,e,Rat.cast_zero]
  let S := restore c A
  have hS : S * frame A = frame A * companion c :=
    restore_conjugates _ _ _ (companion_step c) (fun _ => by simp [companion]) hAo
  let F := frame X
  let G := frame (Construction.cast A)
  let C := Construction.cast (companion c)
  let u := F⁻¹ *ᵥ y
  let w := (x ᵥ* mask n ℝ) ᵥ* F
  have hF : IsUnit F.det := isUnit_iff_ne_zero.mpr (frame_det ho)
  have hvr : F *ᵥ u = y := by
    unfold u
    rw [mulVec_mulVec, mul_nonsing_inv _ hF, one_mulVec]
  have huv : C *ᵥ u = α • u := by
    apply Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det F).mpr hF)
    rw [mulVec_mulVec,show F*C=X*F from hf.symm,← mulVec_mulVec,mulVec_smul,hvr,hr]
  have huw : w ᵥ* C = α • w := by
    unfold w
    rw [vecMul_vecMul,show F*C=X*F from hf.symm,← vecMul_vecMul,hl,smul_vecMul]
  have hAS : Construction.cast S * G = G * C := by
    unfold G C
    rw [←frame_cast]
    exact (map_mul liftQ _ _).symm.trans
      ((congrArg liftQ hS).trans (map_mul liftQ _ _))

  have H : Close ε B 17 F G := hf'.bump he (by decide)
  have I : Close ε B 17 F⁻¹ G⁻¹ := hi
  have W : Close ε B 17 C C := Close.fixed he ((hc.bump (by decide : 0 ≤ 17)).1)
  have L : Close.Law ε B 17 x x := fun i => Track.fixed he ((hx i).trans (B.mono (by decide)))
  have R : Close.Law ε B 17 y y := fun i => Track.fixed he ((hy i).trans (B.mono (by decide)))
  have vf := (I.mv R he).left he
  have y' := (H.bump he (show 17 ≤ 19 by decide)).mv vf he
  rw [mulVec_mulVec,mul_nonsing_inv _ hF,one_mulVec] at y'
  have xd := (Close.mask_fixed B 17 he).vm L he
  have xf := ((H.bump he (show 17 ≤ 19 by decide)).vm xd he).left he
  have x' := (((I.bump he (show 17 ≤ 21 by decide)).vm xf he).reduce he)
  rw [vecMul_vecMul _ F, mul_nonsing_inv _ hF,vecMul_one,unrow_mask] at x'
  have hmask : cast (mask n ℚ * S) = mask n ℝ * cast S := by rw [mul_cast,cast_mask]
  refine ⟨restore_grid hc hA hAo,?_,unrow (w ᵥ* G⁻¹),G *ᵥ u,x',y'.bump he (by decide),?_,?_⟩
  · have hclose := product (product H W he) (I.bump he (by decide)) he
    have hfc : F * C = X * F := hf.symm
    have hu : IsUnit G.det := isUnit_iff_ne_zero.mpr (frame_det hg)
    rw [hfc,mul_nonsing_inv_cancel_right _ _ hF,←hAS,
      mul_nonsing_inv_cancel_right _ _ hu] at hclose
    rw [hmask]
    exact (product (Close.mask_fixed B _ he) hclose he).bump he (by decide)
  · rw [hmask,← mulVec_mulVec,mulVec_mulVec _ (Construction.cast S) G,hAS,
      ← mulVec_mulVec,huv,mulVec_smul,mulVec_smul]
  · have hu : IsUnit G.det := isUnit_iff_ne_zero.mpr (frame_det hg)
    have ha' : G⁻¹ * Construction.cast S = C * G⁻¹ := by
      calc
        _ = G⁻¹ * (Construction.cast S * G) * G⁻¹ := by
          simp [← Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_right _ _ hu]
        _ = _ := by rw [hAS,Matrix.nonsing_inv_mul_cancel_left _ _ hu]
    rw [hmask,← vecMul_vecMul,mask_unrow,vecMul_vecMul,ha',← vecMul_vecMul,huw,smul_vecMul]

end Graviterra.Construction.Precision
