module
public import TetraStereo.PencilAffine

/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
@[expose] public noncomputable section
open Module Matrix Finset Filter Topology
open scoped IntermediateField
namespace Graviterra.Absorption.Pencil

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

structure Change (ε : ℝ) (w : I → ℝ) (A : Matrix I I ℚ) (x : I → ℝ) : Prop where
  inv : IsUnit (liftQ A).det
  exactLaw : x ᵥ* liftQ A = w
  sum : ∑ i, x i = 1
  pos : ∀ i, 0 < x i
  close : ∀ i, |(Fintype.card I : ℝ)*x i - 1| < ε

/-- Obtain the law and its change of variables in an arbitrary neighborhood
of the rank-one map. Approximation takes place in the rational moment slice. -/
theorem near (w : I → ℝ) (t : I → ℚ) (h : w ⬝ᵥ up t = 1)
    (hw : (∑ i, w i) ≠ 0) {ε : ℝ} (he : 0 < ε)
    {U : Set (Matrix I I ℝ)} (hU : U ∈ 𝓝 (vecMulVec (1:I → ℝ) w)) :
    ∃ (S : Matrix I I ℚ) (x : I → ℝ), Change ε w S x ∧ liftQ S ∈ U := by
  obtain ⟨V,hVU,hV,h0⟩ := mem_nhds_iff.mp hU
  have hV' : ∀ᶠ s in 𝓝 0, frame (up t) w s ∈ V :=
    (continuous_frame (up t) w).continuousAt (hV.mem_nhds (by rwa [frame_zero]))
  obtain ⟨s,hs,hps⟩ := ((hV'.filter_mono nhdsWithin_le_nhds).and
    (eventually_mem_nhdsWithin (s := Set.Ioi (0:ℝ)))).exists
  let A := frame (up t) w s
  have hs' : 0 < s := hps
  obtain ⟨hA,hti,hw'⟩ := frame_properties (up t) w h hw s hs'.ne'
  have det : Continuous fun S : Matrix I I ℝ => S.det := continuous_id.matrix_det
  have ci : ContinuousAt (fun S : Matrix I I ℝ => S⁻¹) A := by
    apply continuousAt_matrix_inv
    simp_rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv by ext; exact Ring.inverse_eq_inv _]
    exact continuousAt_id.inv₀ hA.ne_zero
  have cw : Continuous fun S : Matrix I I ℝ => w ᵥ* S :=
    continuous_const.matrix_vecMul continuous_id
  have d1 : ∀ᶠ S in 𝓝 A, IsUnit S.det :=
    (det.continuousAt.eventually_ne hA.ne_zero).mono fun _ hn => isUnit_iff_ne_zero.mpr hn
  have d2 : ∀ᶠ S in 𝓝 A, ∀ i, 0 < (w ᵥ* S⁻¹) i ∧
      |(Fintype.card I : ℝ)*(w ᵥ* S⁻¹) i - 1| < ε := by
    rw [eventually_all]
    intro i
    have cn : ContinuousAt (fun S : Matrix I I ℝ => (w ᵥ* S⁻¹) i) A :=
      ((continuous_apply i).comp cw).continuousAt.comp ci
    have hn : 0 < (Fintype.card I : ℝ) := by positivity
    have e := congrArg (fun v => (v ᵥ* A⁻¹) i) hw'
    change ((1 : I → ℝ) ᵥ* A ᵥ* A⁻¹) i = _ at e
    simp only [vecMul_vecMul, mul_nonsing_inv A hA, vecMul_one, Pi.one_apply,
      smul_vecMul, Pi.smul_apply, smul_eq_mul] at e
    have hi : 0 < (w ᵥ* A⁻¹) i := pos_of_mul_pos_right (by rw [← e]; norm_num) hn.le
    refine (cn.eventually (lt_mem_nhds hi)).and ?_
    have cc : ContinuousAt (fun S : Matrix I I ℝ =>
        |(Fintype.card I : ℝ)*(w ᵥ* S⁻¹) i - 1|) A :=
      ((continuousAt_const.mul cn).sub continuousAt_const).abs
    exact cc.eventually (gt_mem_nhds (by simpa [←e]))
  have d3 : ∀ᶠ S in 𝓝 A, S ∈ U := mem_of_superset (hV.mem_nhds hs) hVU
  obtain ⟨S,⟨hu,hS,hx⟩,hSt⟩ := constrained w t h A hti (d3.and (d1.and d2))
  let x := w ᵥ* (liftQ S)⁻¹
  have hxe : x ᵥ* liftQ S = w := by
    unfold x; rw [vecMul_vecMul,nonsing_inv_mul _ hS,vecMul_one]
  refine ⟨S,x,⟨hS,hxe,?_,fun i => (hx i).1,fun i => (hx i).2⟩,hu⟩
  exact calc
    _ = x ⬝ᵥ (1 : I → ℝ) := (dotProduct_one x).symm
    _ = 1 := by rw [← hSt,dotProduct_mulVec,hxe,h]

end Graviterra.Absorption.Pencil
