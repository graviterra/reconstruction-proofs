module
public import TetraStereo.ConstructionThreshold
/-! Graviterra • a direct staircase for arbitrary prescribed coarse laws. -/
open Matrix Filter Topology
namespace Graviterra.Construction
@[expose] public noncomputable section
variable {n : ℕ}

def contrast (u : Vec n ℝ) : Matrix (Fin n) (Fin (n+1)) ℝ := Matrix.of fun i j =>
  Fin.cases (-u i.succ/u 0) (fun k => if i=k then 1 else 0) j

def basisLift (u : Vec n ℝ) := (mask n ℝ)⁻¹ * (contrast u)ᵀ

def reduced (u v : Vec n ℝ) := contrast v * basisLift u

def centered (u v : Vec n ℝ) : Mat n ℝ := Matrix.of fun i j =>
  mask n ℝ i j - (mask n ℝ *ᵥ v) i * (u ᵥ* mask n ℝ) j / (u ⬝ᵥ (mask n ℝ *ᵥ v))

def bottom (M : Mat n ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => M i.succ j.succ

theorem contrast_mul {u : Vec n ℝ} (hu : 0 < u 0) :
    contrast u *ᵥ u = 0 := by
  ext i
  rw [Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
  simp [contrast]
  field_simp
  ring

theorem mask_pos {u : Vec n ℝ} (hu : ∀ i, 0 < u i) (j) : 0 < (u ᵥ* mask n ℝ) j := by
  rw [Matrix.vecMul,dotProduct]
  refine Finset.sum_pos' (fun k _ => mul_nonneg (hu k).le ?_)
    ⟨0,Finset.mem_univ 0,mul_pos (hu 0) ?_⟩
  · rcases mask_entries (K := ℝ) k j with h|h <;> simp [h]
  · have : mask n ℝ 0 j = 1 := by simp [mask];tauto
    rw [this];exact zero_lt_one

theorem mask_pos' {v : Vec n ℝ} (hv : ∀ i, 0 < v i) (i) : 0 < (mask n ℝ *ᵥ v) i := by
  simpa only [←Matrix.mulVec_transpose,mask_transpose] using mask_pos hv i

theorem mask_dot_pos {u v : Vec n ℝ} (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) :
    0 < u ⬝ᵥ (mask n ℝ *ᵥ v) :=
  Finset.sum_pos (fun i _ => mul_pos (hu i) (mask_pos' hv i)) Finset.univ_nonempty

theorem bottom_nonzero {u v : Vec n ℝ} (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i)
    (i : Fin n) : bottom (centered u v) i i ≠ 0 := by
  have ht := div_pos (mul_pos (mask_pos' hv i.succ) (mask_pos hu i.succ)) (mask_dot_pos hu hv)
  rw [bottom,Matrix.of_apply,centered,Matrix.of_apply,show mask n ℝ i.succ i.succ = 0 by
    simp [mask],zero_sub]
  exact neg_ne_zero.mpr ht.ne'

theorem centered_left {u v : Vec n ℝ} (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) :
    u ᵥ* centered u v = 0 := by
  ext i
  rw [Matrix.vecMul,dotProduct]
  simp only [centered, Matrix.of_apply, mul_sub,Finset.sum_sub_distrib,
    ←mul_div_assoc, ←mul_assoc, ←Finset.sum_div,←Finset.sum_mul]
  change (u ᵥ* mask n ℝ) i - (u ⬝ᵥ (mask n ℝ *ᵥ v)) * (u ᵥ* mask n ℝ) i /
    (u ⬝ᵥ (mask n ℝ *ᵥ v)) = 0
  rw [mul_comm,mul_div_cancel_right₀ _ (mask_dot_pos hu hv).ne',sub_self]

theorem full_tail {u v : Vec n ℝ} (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i)
    (i : Fin (n+1)) (j : Fin n) :
    ((contrast u)ᵀ * bottom (centered u v)) i j = centered u v i j.succ := by
  rw [Matrix.mul_apply]
  refine Fin.cases ?_ (fun k => ?_) i
  · have h := congrFun (centered_left hu hv) j.succ
    rw [Matrix.vecMul,dotProduct,Fin.sum_univ_succ,Pi.zero_apply] at h
    simp only [Matrix.transpose_apply, contrast, Matrix.of_apply,Fin.cases_zero,bottom,
      div_mul_eq_mul_div,neg_mul,← Finset.sum_div, Finset.sum_neg_distrib]
    rw [div_eq_iff (hu 0).ne']
    linarith
  · simp [contrast,bottom]

theorem inverse_reduced {u v : Vec n ℝ} (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) :
    bottom (centered u v) * reduced u v = 1 := by
  apply mul_eq_one_comm.mpr
  have hQ := (Matrix.isUnit_iff_isUnit_det _).mp (unit_mask (K := ℝ) (n := n))
  have eq (j : Fin n) : ((contrast u)ᵀ * bottom (centered u v))ᵀ j =
      (mask n ℝ)ᵀ j.succ - ((u ᵥ* mask n ℝ) j.succ / (u ⬝ᵥ (mask n ℝ *ᵥ v))) •
        (mask n ℝ *ᵥ v) := by
    funext i
    rw [Matrix.transpose_apply,full_tail hu hv,Pi.sub_apply, Pi.smul_apply,
      Matrix.transpose_apply,smul_eq_mul,centered,Matrix.of_apply,div_mul_eq_mul_div,mul_comm]
  rw [reduced,basisLift,Matrix.mul_assoc, Matrix.mul_assoc]
  ext i j
  change (contrast v *ᵥ (mask n ℝ)⁻¹ *ᵥ
    ((contrast u)ᵀ * bottom (centered u v))ᵀ j) i = _
  rw [eq,Matrix.mulVec_sub,Matrix.mulVec_smul,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _
    hQ,Matrix.one_mulVec,Matrix.mulVec_sub,Matrix.mulVec_smul,contrast_mul (hv 0),
    smul_zero,sub_zero]
  have h : (mask n ℝ)⁻¹ *ᵥ (mask n ℝ)ᵀ j.succ = Pi.single j.succ 1 := by
    funext k
    change ((mask n ℝ)⁻¹ * mask n ℝ) k j.succ = _
    rw [Matrix.nonsing_inv_mul _ hQ,Matrix.one_apply,Pi.single_apply]
  rw [h,Matrix.mulVec_single]
  simp [contrast,Matrix.one_apply,Function.swap]


theorem lift_head {u : Vec n ℝ} (hu : ∀ i, 0 < u i) (i : Fin n) :
    0 < basisLift u 0 i := by
  let e : Vec n ℝ := Pi.single 0 1
  have hi : (mask n ℝ)⁻¹ 0 = unrow e := by
    have h := mask_unrow e
    have hQ := (Matrix.isUnit_iff_isUnit_det _).mp (unit_mask (K := ℝ) (n := n))
    have h' := congrArg (fun v => v ᵥ* (mask n ℝ)⁻¹) h
    simp only [Matrix.vecMul_vecMul,Matrix.mul_nonsing_inv _ hQ,Matrix.vecMul_one,e,
      Matrix.single_vecMul,one_smul] at h'
    exact h'.symm
  rw [basisLift,Matrix.mul_apply,Fin.sum_univ_succ]
  simp [hi,unrow,e,contrast]
  have hn : (1:ℝ) ≤ n := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have : (1-(n:ℝ)) * (-u i.succ/u 0) ≥ 0 := mul_nonneg_of_nonpos_of_nonpos (by linarith)
    (div_nonpos_of_nonpos_of_nonneg (by linarith [hu i.succ]) (hu _).le)
  linarith

def offset (L : Mat n ℝ) (j : Fin n) := -L j.castSucc j.succ / L j.succ j.succ

def rigidShift (L : Mat n ℝ) : Mat n ℝ := Matrix.of fun i j =>
  Fin.cases 0 (fun k => (if i=k.castSucc then 1 else 0) +
    if i=k.succ then offset L k else 0) j

theorem rigid_stair (L : Mat n ℝ) {a : ℝ} (ha : a ≠ 0) : Stair (a • rigidShift L) := by
  intro j
  refine ⟨a,a*offset L j,ha,fun i => ?_⟩
  simp [rigidShift,mul_add]

theorem rigid_diagonal (L : Mat n ℝ) (hl : ∀ i, L i i ≠ 0) (i : Fin (n+1)) :
    ((rigidShift L)ᵀ * L) i i = 0 := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [Matrix.mul_apply,rigidShift,Function.swap]
  · simp [Matrix.mul_apply,rigidShift,Function.swap,add_mul,Finset.sum_add_distrib,
      offset,div_mul_cancel₀ _ (hl _)]

def erased (T : Mat n ℝ) (j : Fin (n+1)) := T 0 j
def defect (a : ℝ) (L : Mat n ℝ) (c : Vec n ℝ) :=
  (restore c (a • rigidShift L))ᵀ * L

theorem defect_decomp (a : ℝ) (L : Mat n ℝ) (c : Vec n ℝ) :
    defect a L c = a • ((rigidShift L)ᵀ * L) +
      vecMulVec (Pi.single 0 1) (erased (defect a L c)) := by
  ext i j
  by_cases hi : i=0
  · subst i
    simp [erased, Matrix.mul_apply, vecMulVec,rigidShift,Function.swap]
  · simp only [defect,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
      vecMulVec, Matrix.of_apply,Pi.single_eq_of_ne hi,zero_mul,add_zero,Matrix.mul_apply,
      Matrix.transpose_apply,restore_unchanged _ _ _ _ hi,Finset.mul_sum,mul_assoc]


def checkRows (u : Vec (n+1) ℝ) (L : Mat n ℝ) (s : ℂ) (a : ℝ) : Mat n ℂ :=
  Matrix.of fun i j => if i = 0 then (basisLift u 0 j : ℂ)
    else (a:ℂ) * ((rigidShift L) j i:ℂ) - if i=j then s else 0

theorem near_visible {u : Vec (n+1) ℝ} (hu : ∀ i, 0 < u i) (L : Mat n ℝ)
    (s : ℂ) (hs : s ≠ 0) :
    ∀ᶠ a in 𝓝 (0:ℝ), ∀ (c : Vec n ℝ) (x : Vec n ℂ),
      cmplx (restore c (a • rigidShift L))ᵀ *ᵥ x = s • x → x ≠ 0 →
      ((basisLift u).map Complex.ofRealHom *ᵥ x) 0 ≠ 0 := by
  have hc : Continuous (checkRows u L s) := by
    refine continuous_matrix fun i j => ?_
    simp only [checkRows, Matrix.of_apply]
    split_ifs <;> fun_prop
  have hd : (checkRows u L s 0).det ≠ 0 := by
    have h : (checkRows u L s 0).IsUpperTriangular := by
      intro i j hij
      change j < i at hij
      have h₀ : i ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) hij)
      simp [checkRows,h₀,hij.ne']
    rw [Matrix.det_of_isUpperTriangular h]
    refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    by_cases hi : i=0
    · simp [checkRows,hi,(lift_head hu 0).ne']
    · simp [checkRows,hi,hs]
  filter_upwards [hc.matrix_det.continuousAt.eventually_ne hd] with a h c x hx hne hz
  apply h
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨x,hne,?_⟩
  funext i
  by_cases hi : i=0
  · subst i
    simpa [Matrix.mulVec,dotProduct,checkRows] using hz
  · have hh := congrFun hx i
    simp only [Matrix.mulVec,dotProduct,cmplx,Matrix.map_apply,Matrix.transpose_apply,
      restore_unchanged _ _ _ _ hi,Matrix.smul_apply,smul_eq_mul,map_mul,Pi.smul_apply] at hh
    simp [Matrix.mulVec,dotProduct,checkRows,hi,sub_mul,Finset.sum_sub_distrib]
    simpa using sub_eq_zero.mpr hh

def lawTable (α : ℝ) (u v : Vec (n+1) ℝ) (D : Mat n ℝ) :=
  α • (1 : Mat (n+1) ℝ) + basisLift u * (D * contrast v)

theorem law_right (α : ℝ) (u v : Vec (n+1) ℝ) (hv : 0 < v 0) (D : Mat n ℝ) :
    lawTable α u v D *ᵥ v = α • v := by
  rw [lawTable,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
    ←Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,contrast_mul hv,Matrix.mulVec_zero,
    Matrix.mulVec_zero,add_zero]

theorem law_expansion (α : ℝ) (u v : Vec (n+1) ℝ) (D : Mat n ℝ) :
    mask (n+1) ℝ * lawTable α u v D =
      α • mask (n+1) ℝ + (contrast u)ᵀ * (D * contrast v) := by
  rw [lawTable,basisLift, Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one,
    ←Matrix.mul_assoc,Matrix.mul_nonsing_inv_cancel_left _ _
      ((Matrix.isUnit_iff_isUnit_det _).mp unit_mask)]

theorem law_left (α : ℝ) (u v : Vec (n+1) ℝ) (hu : 0 < u 0) (D : Mat n ℝ) :
    (u ᵥ* mask (n+1) ℝ) ᵥ* lawTable α u v D = α • (u ᵥ* mask (n+1) ℝ) := by
  rw [Matrix.vecMul_vecMul,law_expansion,Matrix.vecMul_add,Matrix.vecMul_smul,
    ← Matrix.vecMul_vecMul, Matrix.vecMul_transpose,contrast_mul hu,Matrix.zero_vecMul,add_zero]


theorem law_realRoot (α : ℝ) (u v : Vec (n+1) ℝ) (hv : 0 < v 0) (D : Mat n ℝ) :
    ∃ w, cmplx (lawTable α u v D) *ᵥ w = (α:ℂ) • w ∧ w 0 ≠ 0 := by
  refine ⟨Complex.ofRealHom ∘ v,?_,by simp [hv.ne']⟩
  funext i
  rw [cmplx, ← RingHom.map_mulVec,law_right α u v hv]
  simp

theorem law_lifted (α : ℝ) (u v : Vec (n+1) ℝ) (D : Mat n ℝ)
    {x : Vec n ℂ} {s : ℂ} (hx : cmplx (D * reduced u v) *ᵥ x = s • x) :
    let w := (basisLift u).map Complex.ofRealHom *ᵥ x
    cmplx (lawTable α u v D) *ᵥ w = ((α:ℂ) + s) • w := by
  let F := (basisLift u).map Complex.ofRealHom
  let L := (contrast v).map Complex.ofRealHom
  have ht : cmplx (lawTable α u v D) =
      (α:ℂ) • (1 : Mat (n+1) ℂ) + F * (cmplx D * L) := by
    unfold F L cmplx lawTable
    rw [← Matrix.map_mul,← Matrix.map_mul]
    ext i j
    simp only [Matrix.map_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,map_add,map_mul,
      Matrix.one_apply]
    split <;> simp
  dsimp only
  rw [ht, Matrix.add_mulVec,Matrix.smul_mulVec, Matrix.one_mulVec, add_smul,
    ← Matrix.mulVec_mulVec,Matrix.mulVec_mulVec x (cmplx D * L) F,Matrix.mul_assoc]
  have he : cmplx D * (L * F) = cmplx (D * reduced u v) := by
    unfold cmplx L F reduced
    rw [←Matrix.map_mul,←Matrix.map_mul]
  rw [he,hx,Matrix.mulVec_smul]


theorem near_law (α : ℝ) (ha : Irrational α) (hd : (minpoly ℚ α).natDegree = n+1+1)
    {u v : Vec (n+1) ℝ} (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) :
    ∃ (c : Vec n ℝ), ∀ᶠ a in 𝓝[>] (0:ℝ),
      let T := lawTable α u v (defect a (bottom (centered u v)) c)
      (obs T).det ≠ 0 ∧ T * frame T = frame T * cast (companion
        (fun i => -(minpoly ℚ α).coeff i.val)) := by
  have hi : IsIntegral ℚ α := by
    by_contra h
    rw [minpoly.eq_zero h,Polynomial.natDegree_zero] at hd
    omega
  let p := minpoly ℚ α
  obtain ⟨z,σ,hin,ha₀,heval,_,hconj⟩ := root_data α ha p (minpoly.monic hi)
    hd (minpoly.irreducible hi).separable (minpoly.aeval ℚ α)
  let δ := fun i : Fin (n+1) => z i.succ - (α:ℂ)
  let b := fun i : Fin (n+1+1) => -p.coeff i.val
  let c := shiftCoeffs δ
  let L := bottom (centered u v)
  have hh (j : Fin (n+1)) := near_visible hu L (δ j) (sub_ne_zero.mpr
    (show z j.succ ≠ (α:ℂ) by rw [←ha₀]; exact hin.ne j.succ_ne_zero))
  refine ⟨c,?_⟩
  filter_upwards [(Filter.eventually_all.mpr hh).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with a ha₁ ha₂
  let D := defect a L c
  refine real_spectral_model (lawTable α u v D) z b hin
    (fun i => root_recurrence p (minpoly.monic hi) hd (z i) (heval i)) ?_
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [ha₀];exact law_realRoot α u v (hv 0) D
  · let T := restore c (a • rigidShift L)
    have hst := rigid_stair L (show 0 < a from ha₂).ne'
    have hf : (Tᵀ)ᵀ * frame T = frame T * companion c := by
      rw [Matrix.transpose_transpose];exact restore_fixed c hst
    obtain ⟨x,hx₁,hx₂⟩ := dual_eigenvector c hf
      (frame_det (stair_observable (stair_restore c hst))) _ (shift_power δ σ hconj j)
    refine ⟨_,?_,ha₁ j c x hx₁ hx₂⟩
    have he : D * reduced u v = Tᵀ := by
      unfold D defect L
      rw [Matrix.mul_assoc,inverse_reduced hu hv,mul_one]
    rw [←he] at hx₁
    simpa [δ] using law_lifted α u v D hx₁

