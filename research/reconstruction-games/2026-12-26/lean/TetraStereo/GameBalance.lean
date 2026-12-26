module
public import TetraStereo.GameField

@[expose] public section
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
noncomputable section
open Module Matrix Finset Filter Topology

namespace Graviterra.Absorption
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

private theorem balance_real (v w : ι → ℝ) (h : w ⬝ᵥ v = 1) (hw : (∑ i, w i) ≠ 0) :
    ∃ S : Matrix ι ι ℝ, IsUnit S.det ∧ S *ᵥ v = 1 ∧
      (1 : ι → ℝ) ᵥ* S = (Fintype.card ι : ℝ) • w := by
  let n : ℝ := Fintype.card ι
  have hn : n ≠ 0 := by unfold n; positivity
  let r : ι → ℝ := fun i => (1 + (∑ j, v j)/n) * w i - 1/n
  let S := (1 : Matrix ι ι ℝ) - vecMulVec v w + vecMulVec 1 r
  have act (z : ι → ℝ) (i : ι) :
      (S *ᵥ z) i = z i - (w ⬝ᵥ z) * v i + r ⬝ᵥ z := by
    simp [S,add_mulVec,sub_mulVec,vecMulVec_mulVec, mul_comm]
    rfl
  have col : (1 : ι → ℝ) ᵥ* S = n • w := by
    ext i
    simp only [S,vecMul_add,vecMul_sub,vecMul_one,vecMul_vecMulVec,one_dotProduct,
      Pi.add_apply,Pi.sub_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,r]
    simp only [sum_const,card_univ,nsmul_eq_mul,mul_one]
    change 1 - _ + n * _ = _
    field_simp
    ring
  refine ⟨S, ?_, ?_, col⟩
  · rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
    suffices ∀ z, S *ᵥ z = 0 → z = 0 by
      intro a b hab
      exact sub_eq_zero.mp (this (a-b) (by rw [mulVec_sub,hab,sub_self]))
    intro z hz
    have hz' := congrArg (fun a => (1 : ι → ℝ) ⬝ᵥ a) hz
    simp only [dotProduct_mulVec,col,smul_dotProduct,smul_eq_mul,dotProduct_zero] at hz'
    have hwz := (mul_eq_zero.mp hz').resolve_left hn
    have hc (i : ι) : z i = -(r ⬝ᵥ z) := by
      have hi := act z i
      rw [hz,hwz,zero_mul,sub_zero,Pi.zero_apply] at hi
      exact eq_neg_of_add_eq_zero_left hi.symm
    have ht : (∑ i, w i) * -(r ⬝ᵥ z) = 0 := by
      rw [sum_mul]
      convert hwz using 1
      exact sum_congr rfl fun i _ => by rw [← hc]
    ext i
    exact (hc i).trans ((mul_eq_zero.mp ht).resolve_left hw)
  · have hr : r ⬝ᵥ v = 1 := by
      simp only [r,dotProduct, sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum]
      change (1 + _ / n) * (w ⬝ᵥ v) - _ = _
      rw [h]
      ring
    ext i
    rw [act,h,hr]
    simp

private def positiveAt (v w : ι → ℝ) (S : Matrix ι ι ℝ) : Prop :=
  IsUnit S.det ∧ (∀ i, 0 < (w ᵥ* S⁻¹) i) ∧
    ∀ i, (∑ j, (S *ᵥ v) j) / ((Fintype.card ι : ℝ)+1) < (S *ᵥ v) i

private theorem balance_rat (v w : ι → ℝ) (h : w ⬝ᵥ v = 1) (hw : (∑ i, w i) ≠ 0) :
    ∃ S : Matrix ι ι ℚ, positiveAt v w (liftQ S) := by
  obtain ⟨A,hA,hv,hu⟩ := balance_real v w h hw
  have hd : DenseRange (liftQ (ι := ι)) := by
    have d : DenseRange (fun u : ι → ℚ => fun i => (u i : ℝ)) :=
      DenseRange.piMap (fun _ => Rat.denseRange_cast)
    exact DenseRange.piMap (fun _ => d)
  apply hd.mem_nhds (x := A) (s := {S | positiveAt v w S})
  have det : Continuous fun S : Matrix ι ι ℝ => S.det := continuous_id.matrix_det
  have ci : ContinuousAt (fun S : Matrix ι ι ℝ => S⁻¹) A := by
    apply continuousAt_matrix_inv
    simp_rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv by ext; exact Ring.inverse_eq_inv _]
    exact continuousAt_id.inv₀ hA.ne_zero
  have cv : Continuous fun S : Matrix ι ι ℝ => S *ᵥ v :=
    continuous_id.matrix_mulVec continuous_const
  have cw : Continuous fun S : Matrix ι ι ℝ => w ᵥ* S :=
    continuous_const.matrix_vecMul continuous_id
  have d1 : ∀ᶠ S in 𝓝 A, IsUnit S.det :=
    (det.continuousAt.eventually_ne hA.ne_zero).mono fun _ hn => isUnit_iff_ne_zero.mpr hn
  have d2 : ∀ᶠ S in 𝓝 A, ∀ i, 0 < (w ᵥ* S⁻¹) i := by
    rw [eventually_all]
    intro i
    apply (((continuous_apply i).comp cw).continuousAt.comp ci).eventually (lt_mem_nhds _)
    have hn : 0 < (Fintype.card ι : ℝ) := by positivity
    have e := congrArg (fun t => (t ᵥ* A⁻¹) i) hu
    simp only [vecMul_vecMul, mul_nonsing_inv A hA, vecMul_one, Pi.one_apply,
      smul_vecMul, Pi.smul_apply, smul_eq_mul] at e
    change 0 < (w ᵥ* A⁻¹) i
    exact pos_of_mul_pos_right (by rw [← e]; norm_num) hn.le
  have d3 : ∀ᶠ S in 𝓝 A, ∀ i,
      (∑ j, (S *ᵥ v) j) / ((Fintype.card ι : ℝ)+1) < (S *ᵥ v) i := by
    rw [eventually_all]
    intro i
    have fl : Continuous fun S : Matrix ι ι ℝ =>
        (∑ j, (S *ᵥ v) j) / ((Fintype.card ι : ℝ)+1) :=
      (continuous_finsetSum _ fun j _ => (continuous_apply j).comp cv).div_const _
    exact fl.continuousAt.eventually_lt ((continuous_apply i).comp cv).continuousAt
      (by simp [hv, div_lt_one (by positivity : 0 < (Fintype.card ι : ℝ)+1)])
  exact d1.and (d2.and d3)


def total (ι : Type) [DecidableEq ι] : Matrix ι ι ℚ :=
  1 + Matrix.of (fun _ _ => 1)

omit [Nonempty ι] in
private theorem total_mul (z : ι → ℝ) (i : ι) :
    (liftQ (total ι) *ᵥ z) i = z i + ∑ j, z j := by
  rw [total,map_add,map_one,add_mulVec,one_mulVec]
  simp [mulVec,dotProduct]

omit [Nonempty ι] in
private theorem inv_lift (A : Matrix ι ι ℚ) (hu : IsUnit (liftQ A).det) :
    liftQ A⁻¹ = (liftQ A)⁻¹ := by
  have hu' : IsUnit A.det := by
    rw [isUnit_iff_ne_zero]
    intro he
    apply hu.ne_zero
    change ((algebraMap ℚ ℝ).mapMatrix A).det = 0
    rw [← RingHom.map_det, he,map_zero]
  calc
    _ = liftQ A⁻¹ * (liftQ A * (liftQ A)⁻¹) := by rw [mul_nonsing_inv _ hu, mul_one]
    _ = _ := by rw [← Matrix.mul_assoc, ← map_mul, nonsing_inv_mul _ hu',map_one,one_mul]

theorem balance (α : ℝ) (T : Matrix ι ι ℚ) (v w : ι → ℝ)
    (hv : liftQ T *ᵥ v = α • v) (hw : w ᵥ* liftQ T = α • w)
    (h : w ⬝ᵥ v = 1) (hs : (∑ i, w i) ≠ 0) :
    ∃ (B : Matrix ι ι ℚ) (x y : ι → ℝ), (∀ i, 0 < x i) ∧ (∀ i, 0 < y i) ∧
      liftQ B *ᵥ y = α • (liftQ (total ι) *ᵥ y) ∧
      x ᵥ* liftQ B = α • (x ᵥ* liftQ (total ι)) := by
  obtain ⟨S,hS,hx,hy⟩ := balance_rat v w h hs
  let q := liftQ S *ᵥ v
  let t := (∑ i, q i) / ((Fintype.card ι : ℝ)+1)
  let y := fun i => q i - t
  have he : liftQ (total ι) *ᵥ y = liftQ S *ᵥ v := by
    ext i
    rw [total_mul]
    change q i - t + ∑ j, (q j - t) = q i
    rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
    unfold t
    field_simp
    ring
  refine ⟨S*T*S⁻¹*total ι,w ᵥ* (liftQ S)⁻¹,y,hx,fun i => sub_pos.mpr (hy i), ?_, ?_⟩
  · simp only [map_mul,inv_lift S hS,← mulVec_mulVec, he]
    rw [mulVec_mulVec v, nonsing_inv_mul _ hS, one_mulVec, hv, mulVec_smul]
  · simp only [map_mul,inv_lift S hS,← vecMul_vecMul]
    rw [vecMul_vecMul w, nonsing_inv_mul _ hS, vecMul_one,hw,smul_vecMul,smul_vecMul]

end Graviterra.Absorption

