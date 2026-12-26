module
public import TetraStereo.GameUniform

@[expose] public section
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
noncomputable section
open Module Matrix Finset Filter Topology

namespace Graviterra.Absorption
open scoped Classical
open Game
variable {I : Type} [Fintype I] [Nonempty I] [DecidableEq I]

private def mixColumns (t : ℝ) (z : I → ℝ) := t • (1 : Matrix I I ℝ) + vecMulVec z 1

private def good (B Q S : Matrix I I ℝ) :=
  ∀ i j, 0 < (B*S) i j ∧ (B*S) i j < (Q*S) i j

omit [Nonempty I] [DecidableEq I] in
private theorem good_open (B Q : Matrix I I ℝ) : IsOpen {S | good B Q S} := by
  simp only [good,Set.ofPred_forall]
  apply isOpen_iInter_of_finite
  intro i
  apply isOpen_iInter_of_finite
  intro j
  have h (A : Matrix I I ℝ) : Continuous fun S : Matrix I I ℝ => (A*S) i j :=
    (continuous_apply _).comp ((continuous_apply _).comp
      (continuous_const.matrix_mul continuous_id))
  exact (isOpen_lt continuous_const (h B)).inter (isOpen_lt (h B) (h Q))

theorem positive_pencil (α : ℝ) (ha : 0 < α) (hb : α < 1) (B : Matrix I I ℚ)
    (x y : I → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hr : liftQ B *ᵥ y = α • (liftQ (total I) *ᵥ y))
    (hl : x ᵥ* liftQ B = α • (x ᵥ* liftQ (total I))) :
    ∃ (D Q : Matrix I I ℚ) (v : I → ℝ), (∀ i, 0 < v i) ∧
      (∀ i j, 0 < D i j ∧ D i j < Q i j) ∧
      liftQ D *ᵥ v = α • (liftQ Q *ᵥ v) ∧ x ᵥ* liftQ D = α • (x ᵥ* liftQ Q) ∧
      (∀ i, 0 < x i) := by
  let A := liftQ B
  let P := liftQ (total I)
  have hs : 0 < ∑ i, y i := sum_pos (fun i _ => hy i) univ_nonempty
  have hg : good A P (mixColumns 0 y) := by
    intro i j
    have e (M : Matrix I I ℝ) : (M * mixColumns 0 y) i j = (M *ᵥ y) i := by
      simp [mixColumns,Matrix.mul_apply,Matrix.mulVec,dotProduct]
    have h : 0 < (P *ᵥ y) i := by
      dsimp [P,total]
      rw [map_add,map_one,add_mulVec,one_mulVec]
      simpa [mulVec,dotProduct] using add_pos (hy i) hs
    rw [e,e,show A *ᵥ y = α • (P *ᵥ y) from hr,Pi.smul_apply,smul_eq_mul]
    exact ⟨mul_pos ha h,mul_lt_of_lt_one_left h hb⟩
  have ct : Continuous (fun t : ℝ => mixColumns t y) :=
    (continuous_id.smul continuous_const).add continuous_const
  have E : ∀ᶠ t : ℝ in 𝓝 0, good A P (mixColumns t y) :=
    ct.continuousAt ((good_open A P).mem_nhds hg)
  obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff.mp E
  obtain ⟨s,hs₀,hε'⟩ := exists_rat_btwn hε
  have h₀ : good A P (mixColumns s y) := he (by rwa [Real.dist_eq,sub_zero,abs_of_pos hs₀])
  let d (z : I → ℝ) := ((s:ℝ)+∑ i, z i)
  let u (z : I → ℝ) := d z • y - (∑ i,y i) • z
  have S : ∀ᶠ z in 𝓝 y, good A P (mixColumns s z) ∧ 0 < d z ∧ ∀ i, 0 < u z i := by
    have c : Continuous (mixColumns (s:ℝ) (I := I)) := by
      unfold mixColumns
      exact continuous_const.add (continuous_id.matrix_vecMulVec continuous_const)
    have cd : Continuous d := continuous_const.add (continuous_finsetSum _ fun i _ => continuous_apply i)
    have cu : Continuous u := by unfold u; fun_prop
    refine (c.continuousAt.eventually ((good_open A P).mem_nhds h₀)).and
      ((cd.continuousAt.eventually (lt_mem_nhds (add_pos hs₀ hs))).and ?_)
    rw [eventually_all]
    intro i
    refine ((continuous_apply i).comp cu).continuousAt.eventually (lt_mem_nhds ?_)
    change 0 < u y i
    simp [u,d,add_mul,hs₀,hy]
  have hd : DenseRange (fun z : I → ℚ => fun i => (z i : ℝ)) :=
    DenseRange.piMap (fun _ => Rat.denseRange_cast)
  obtain ⟨r,hgood,_,hv⟩ := hd.mem_nhds S
  let z (i) := (r i : ℝ)
  let L := s • (1 : Matrix I I ℚ) + vecMulVec r 1
  have L' : liftQ L = mixColumns s z := by
    ext i j; simp [L,mixColumns,z,Matrix.one_apply,apply_ite Rat.cast]
  have ev : liftQ L *ᵥ u z = ((s:ℝ)*d z) • y := by
    rw [L',mixColumns,add_mulVec,smul_mulVec,one_mulVec,vecMulVec_mulVec,one_dotProduct]
    ext i
    simp [u,d,sum_sub_distrib,← mul_sum]
    ring
  refine ⟨B*L,total I*L,u z,hv,?_,?_,?_,hx⟩
  · intro i j
    have e := hgood i j
    change 0 < (liftQ B * mixColumns s z) i j ∧
      (liftQ B * mixColumns s z) i j < (liftQ (total I) * mixColumns s z) i j at e
    rw [← L',← map_mul,← map_mul] at e
    simpa using e
  · rw [map_mul,map_mul,← mulVec_mulVec,← mulVec_mulVec,ev,mulVec_smul,mulVec_smul,hr,smul_comm]
  · rw [map_mul,map_mul,← vecMul_vecMul,← vecMul_vecMul,hl,smul_vecMul]
end Graviterra.Absorption

