module
public import TetraStereo.Normalize
public import TetraStereo.TransportProof
public import TetraStereo.Witness

/-! Graviterra · Simultaneous realization of the two determinant estimates.
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra. -/
@[expose] public section
noncomputable section
namespace Graviterra.FirstWin
open Matrix Graviterra.EdgeIndex Graviterra.Height Graviterra.Criterion Graviterra.Adapter
open scoped Classical
set_option maxHeartbeats 1600000

/-- Retain a fifth contact as well as the four anchors in the first smooth model. -/
private theorem sample :
    ∃ P H C g, Geometry (pregrid (1 : Edge)) P H C ![3, 7, 9, 11] g ∧
      ![2, 6, 7, 9] ∈ C := by
  have reg : (1 : Edge).det ≠ 0 := by simp
  have one : edge (1 : Edge) = 1 := by
    ext i j
    by_cases e : i = j <;> simp [edge, Matrix.one_apply, e]
  have idp (a) : pull (1 : Edge) a = counts a := by
    have e := apply_pull reg a
    rw [one, Matrix.one_mulVec] at e
    exact e
  let z := Models.natPt Models.q
  let w := Models.w 0
  have conf : Config 29 w z := primal_iff.mpr (Models.geometric 0)
  obtain ⟨P,H,hP,hH⟩ := class_sets reg
  obtain ⟨g,hg⟩ := transport_exposed conf reg
  have ez : pull (1 : Edge) z = ![3, 7, 9, 11] := by
    rw [idp]
    funext i
    fin_cases i <;> norm_num [counts,z,Models.natPt,Models.q,Replication.Fourteen.row]
  rw [← ez]
  refine ⟨P,H,contact_set 1 w,g,⟨integer_lattice _,hP,hH,?_,?_,?_,
    fun _ lu => transport_parity conf reg lu,fun _ lu => transport_empty conf reg lu,hg⟩,?_⟩
  · intro u hu
    obtain ⟨a,_,rfl⟩ := (vertices_iff _ _ _ _).mp hu
    exact pull_mem reg a
  · intro u hu i
    obtain ⟨a,ha,rfl⟩ := (vertices_iff _ _ _ _).mp hu
    rw [idp,idp]
    have hb := (Models.digit_bound 0 _ ((Models.member 0 a).mp ha) i).2
    change (a i : ℤ) ≤ Models.q i at hb
    have he : a i ≤ z i := by change a i ≤ (Models.q i).toNat; omega
    exact Nat.cast_le.mpr he
  · have key : ∀ j : Fin 4, ∃ i : Fin 14, ∀ l,
        Models.natPt Models.q l = Models.w 0 i l + (if l = j then 1 else 0) := by
      decide +kernel
    intro j
    obtain ⟨i,hi⟩ := key j
    refine (Adapter.member _ _ _).mpr ⟨i, ?_⟩
    rw [idp,idp]
    funext l
    simp only [counts,Pi.sub_apply,unit,z,w,hi l]
    split <;> simp
  · refine (Adapter.member _ _ _).mpr ⟨2, ?_⟩
    rw [idp]
    funext i
    fin_cases i <;> norm_num [counts,w,Models.w,Models.natPt,Models.contact,
      Models.q,Models.deficit,Replication.Fourteen.row]

/-- The relation among five contacts has unequal coefficient sums, 29 and 24. -/
private theorem obstruction (ℓ : Point →ₗ[ℝ] ℝ)
    (hw : ℓ ![2, 6, 7, 9] = 1)
    (ha : ∀ i, ℓ (![3, 7, 9, 11] - unit i) = 1) : False := by
  let a := fun i => (![3, 7, 9, 11] : Point) - unit i
  have eq : (29 : ℝ) • (![2, 6, 7, 9] : Point) =
      (14 : ℝ) • a 0 - (6 : ℝ) • a 1 + (13 : ℝ) • a 2 + (3 : ℝ) • a 3 := by
    funext i
    simp only [a, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, unit]
    fin_cases i <;> norm_num
  have e := congrArg ℓ eq
  simp only [map_sub, map_add, map_smul, smul_eq_mul, hw, show ∀ i, ℓ (a i) = 1 from ha] at e
  norm_num at e

/-- One integer lattice realizes every premise of both estimates at once.
The supporting forms are indexed by contacts. No linear functional on the
index space takes the constant value one on those contacts. -/
theorem rank_four_witness :
    ∃ (V : Set (Row 4)) (c : Row 4 →ₗ[ℝ] ℝ) (h : Row 4 → Row 4 →ₗ[ℝ] ℝ)
      (D A : Sq 4) (x t : Row 4),
      Configuration (grid 4) V (pole 3) c h ∧
      drop 3 '' (grid 4 : Set (Row 4)) = (grid 3 : Set (Row 3)) ∧
      x = ![3, 7, 9, 11] ∧ D.det = 1 ∧ D *ᵥ x = pole 3 ∧ D.det ≠ 0 ∧
      (∀ i, 1 < x i) ∧ (∀ i, pole 3 - D.col i ∈ V) ∧
      A = anchors D x ∧ A.det = -29 ∧ t = (29 : ℝ)⁻¹ • x ∧
      (∀ i, A.col i ∈ V) ∧ A.det ≠ 0 ∧ (∀ i, 0 < t i) ∧ A *ᵥ t = pole 3 ∧
      ¬ ∃ ℓ : Row 4 →ₗ[ℝ] ℝ, ∀ v ∈ V, ℓ v = 1 := by
  obtain ⟨P,H,C,g,r,extra⟩ := sample
  have oneReg : (1 : Edge).det ≠ 0 := by simp
  obtain ⟨B,det,gr,top⟩ := top_first r oneReg
  rw [← gr] at r
  have reg : B.det ≠ 0 := by rw [det]; exact oneReg
  let D := edge B
  let x : Point := ![3, 7, 9, 11]
  let V := D.mulVecLin '' (C : Set Point)
  have d : D.det = 1 := by simp [D,det_edge,det]
  obtain ⟨c,h,cfg⟩ := norm_config r reg
  rw [top] at cfg
  have rays (i : Fin 4) : pole 3 - D.col i ∈ V := by
    refine ⟨x - unit i,r.axes i,?_⟩
    have eq : unit i = Pi.single i (1:ℝ) := by
      ext j
      by_cases e : j = i
      · subst j; simp [unit]
      simp [unit,e]
    change D *ᵥ (x - unit i) = _
    rw [Matrix.mulVec_sub,show D *ᵥ x = pole 3 from top,eq,Matrix.mulVec_single_one]
  have ht : height x = 29 := by norm_num [height,x,Fin.sum_univ_succ]
  have da : (anchors D x).det = -29 := by rw [det_anchors,d,ht]; norm_num
  refine ⟨V,c,h,D,anchors D x,x,(29:ℝ)⁻¹ • x,cfg,grid_projection 3,rfl,d,top,
    regular reg,top_large r,rays,rfl,da,rfl,?_,?_,?_,?_,?_⟩
  · intro i
    rw [col_anchors,show D *ᵥ x = pole 3 from top]
    exact rays i
  · rw [da]; norm_num
  · intro i
    exact mul_pos (by norm_num : (0:ℝ) < 29⁻¹) (zero_lt_one.trans (top_large r i))
  · rw [Matrix.mulVec_smul,sum_anchors,ht,inv_smul_smul₀ (by norm_num : (29:ℝ) ≠ 0)]
    exact top
  · rintro ⟨ℓ,hℓ⟩
    exact obstruction (ℓ.comp D.mulVecLin) (hℓ _ ⟨_,extra,rfl⟩)
      (fun i => hℓ _ ⟨_,r.axes i,rfl⟩)

#print axioms rank_four_witness

end Graviterra.FirstWin
