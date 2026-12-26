module
public import TetraStereo.SmallApprox

@[expose] public section
/-! Graviterra · Rational realization at controlled height. -/
noncomputable section
namespace Graviterra.Absorption.Small
open Finset Matrix Graviterra.Construction
variable {n k : ℕ} {B : Scale (n+1)} {α : ℝ}

theorem Grid.masked (B : Scale (n+1)) (k : ℕ) : Grid B k (mask n ℚ) := by
  refine ⟨fun i j => ?_,1,by decide,by simpa using B.one k,fun i j => ?_⟩
  · rcases mask_entries (K := ℚ) i j with h|h <;> simp [h,B.one _,(B.pos _).le]
  · rcases mask_entries (K := ℚ) i j with h|h <;> rw [h]
    · exact Den.zero _
    · exact Den.one _

def Rapid (B : Scale (n+1)) (D : Mat n ℚ) (α : ℝ) : Prop :=
  ∃ x y, Favored B x ∧ Favored B y ∧ (minimal D).rowEqual x α ∧ (minimal D).colEqual y α

theorem Rapid.equalizers {D : Mat n ℚ} (h : Rapid B D α) : (minimal D).Equalizers α := by
  obtain ⟨x,y,_,_,hx,hy⟩ := h
  exact ⟨x,y,hx,hy⟩

theorem real_to_equalizers {D : Mat n ℚ} {x y : Vec n ℝ}
    (hb : ∀ i j, mask n ℝ i j = 0 → D i j = 0)
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (ux : Favored B x) (uy : Favored B y)
    (hr : Construction.cast D *ᵥ y = α • (mask n ℝ *ᵥ y))
    (hl : x ᵥ* Construction.cast D = α • (x ᵥ* mask n ℝ)) :
    Rapid B D α := by
  refine ⟨x,y,ux,uy,⟨hx,fun _ => ⟨0,fun ⟨e,f⟩ => f e.symm⟩,fun j => ?_⟩,
    hy,fun _ => ⟨0,by simp [minimal]⟩,fun i => ?_⟩
  · have hh := congrFun hl j
    change (∑ i, x i * Construction.cast D i j) = α * ∑ i, x i * mask n ℝ i j at hh
    rw [← sub_eq_zero.mpr hh,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by rw [entry _ hb]; ring
  · have hh := congrFun hr i
    change (∑ j, Construction.cast D i j * y j) = α * ∑ j, mask n ℝ i j * y j at hh
    rw [← sub_eq_zero.mpr hh,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by rw [entry _ hb]; ring

theorem quant {c : Vec n ℚ} (hc : Grid B k (companion c))
    {X : Mat n ℝ} (hm : Masked X) (hb : ∀ i j, |X i j| ≤ B.w k)
    (hd : 1 ≤ B.w k*|(obs X).det|)
    (hf : X*frame X = frame X*Construction.cast (companion c))
    {x y : Vec n ℝ} (hx : Close.Large B k x) (hy : Close.Large B k y)
    (ux : Focus B x) (uy : Focus B y)
    (hr : X *ᵥ y = α • y) (hl : (x ᵥ* mask n ℝ) ᵥ* X = α • (x ᵥ* mask n ℝ)) :
    ∃ D : Mat n ℚ, Grid B (k+37) D ∧ Rapid B D α := by
  obtain ⟨ε,A,he,hs,hmA,hA,ha⟩ := approximate B k X hm hb
  have ho : (obs X).det ≠ 0 := fun e => by norm_num [e] at hd
  obtain ⟨hg,hf',hi⟩ := ha.frames he
    (hd.trans (mul_le_mul_of_nonneg_right (B.mono (by omega)) (abs_nonneg _)))
    (Scale.small hs he (by omega))
  have hAo : (obs A).det ≠ 0 := by
    intro e
    apply hg
    rw [← obs_cast]
    change (liftQ (obs A)).det = _
    rw [← rat_det,e,Rat.cast_zero]
  let S := restore c A
  have hS : S * frame A = frame A * companion c :=
    restore_conjugates _ _ _ (companion_step c) (fun _ => by simp [companion]) hAo
  have ht := hA.orbit hAo
  have grid : Grid B (k+35) S := by
    have hS' := congrArg (· * (frame A)⁻¹) hS
    rw [Matrix.mul_nonsing_inv_cancel_right _ _ (isUnit_iff_ne_zero.mpr (frame_det hAo))] at hS'
    rw [hS']
    exact (ht.mul (hc.bump (by omega))).mul (ht.inv (frame_det hAo))
  refine ⟨mask n ℚ * S,(Grid.masked _ _).mul grid,?_⟩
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
  obtain ⟨hy',hx',uy',ux'⟩ := Close.transfer (hf'.bump he (by omega)) hi (frame_det ho) he
    (Scale.small hs he (by omega)) (hx.mono (by omega)) (hy.mono (by omega)) ux uy
  have hmask : Construction.cast (mask n ℚ * S) = mask n ℝ * Construction.cast S := by
    unfold Construction.cast
    rw [← RingHom.mapMatrix_apply, map_mul, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply]
    congr 1
    ext i j
    by_cases e : i=j <;> by_cases f : j=0 <;> simp [mask,e,f]
  apply real_to_equalizers (x := unrow (w ᵥ* G⁻¹)) (y := G *ᵥ u) _ hx' hy' ux' uy'
  · rw [hmask,← mulVec_mulVec,mulVec_mulVec _ (Construction.cast S) G,hAS,
      ← mulVec_mulVec,huv,mulVec_smul,mulVec_smul]
  · have hu : IsUnit G.det := isUnit_iff_ne_zero.mpr (frame_det hg)
    have ha' : G⁻¹ * Construction.cast S = C * G⁻¹ := by
      calc
        _ = G⁻¹ * (Construction.cast S * G) * G⁻¹ := by
          simp [← Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_right _ _ hu]
        _ = _ := by rw [hAS,Matrix.nonsing_inv_mul_cancel_left _ _ hu]
    rw [hmask,← vecMul_vecMul,mask_unrow,vecMul_vecMul,ha',← vecMul_vecMul,huw,smul_vecMul]
  · intro i j h
    exact masked_zero (restore_mask c hmA) _ _ ((mask_zero_iff _ _).mpr ((mask_zero_iff _ _).mp h))

end Graviterra.Absorption.Small
