module
public import TetraStereo.ConstructionExtra

/-! Graviterra • exact visibility in the reversed staircase model. -/
open Matrix Filter Topology
namespace Graviterra.Construction
@[expose] public noncomputable section
variable {n : ℕ}

theorem stair_relations (a τ : ℝ) (c : Vec (n+1) ℝ)
    {x : Vec (n+1) ℂ} {s : ℂ} (hx : cmplx (restore c (seed n a τ))ᵀ *ᵥ x = s • x) :
    (∀ i : Fin n, (a:ℂ)*x i.castSucc.castSucc = s*x i.succ.castSucc) ∧
    (τ:ℂ)*(x (Fin.last _) - x (penult n)) = s * x (Fin.last _) := by
  constructor
  · intro i
    have hh := congrFun hx i.succ.castSucc
    have hi : i.succ.castSucc ≠ 0 := Fin.ne_of_val_ne (by simp)
    have hj : i.succ.castSucc ≠ Fin.last _ := Fin.castSucc_ne_last _
    have he (k : Fin (n+1+1)) : cmplx (restore c (seed n a τ))ᵀ i.succ.castSucc k =
        if k = i.castSucc.castSucc then (a:ℂ) else 0 := by
      have hk : k.val+1 = i.succ.castSucc.val ↔ k = i.castSucc.castSucc :=
        by simp [Fin.ext_iff]
      simp only [cmplx,Matrix.map_apply,Matrix.transpose_apply,restore_unchanged _ _ _ _ hi,
        seed,Matrix.of_apply,hk,hj]
      split_ifs <;> simp_all
    rw [Matrix.mulVec,dotProduct] at hh
    simp only [he] at hh
    simpa using hh
  · have hh := congrFun hx (Fin.last _)
    have hi : Fin.last (n+1) ≠ 0 := Fin.ne_of_val_ne (by simp)
    have he (k : Fin (n+1+1)) : cmplx (restore c (seed n a τ))ᵀ (Fin.last _) k =
        (if k = penult n then -(τ:ℂ) else 0) + if k = Fin.last _ then (τ:ℂ) else 0 := by
      have hk : k.val+1 = (Fin.last (n+1)).val ↔ k = penult n :=
        by simp [Fin.ext_iff,penult]
      simp only [cmplx,Matrix.map_apply,Matrix.transpose_apply,restore_unchanged _ _ _ _ hi,
        seed,Matrix.of_apply,hk,and_true,ite_true]
      split_ifs <;> simp
    rw [Matrix.mulVec,dotProduct] at hh
    simp only [he] at hh
    simp [add_mul,Finset.sum_add_distrib] at hh
    linear_combination hh

theorem stair_visibility (a τ : ℝ) (c : Vec (n+1) ℝ)
    {x : Vec (n+1) ℂ} {s : ℂ} (hx : cmplx (restore c (seed n a τ))ᵀ *ᵥ x = s • x)
    (hne : x ≠ 0) (ha : ‖s‖ < a) (hs : s ≠ (τ:ℂ)) :
    ((extraLift n 0).map Complex.ofRealHom *ᵥ x) 0 ≠ 0 := by
  obtain ⟨hh,hl⟩ := stair_relations a τ c hx
  have ha' : 0 < a := (norm_nonneg _).trans_lt ha
  have ha₀ : (a:ℂ) ≠ 0 := by exact_mod_cast ha'.ne'
  let t := s/(a:ℂ)
  have ht : ‖t‖ < 1 := by
    rw [show t = _ from rfl, norm_div,Complex.norm_real,Real.norm_of_nonneg ha'.le,
      div_lt_iff₀ ha',one_mul]
    exact ha
  have hp (i : Fin (n+1)) : x i.castSucc = t^i.rev.val * x (penult n) := by
    induction i using Fin.reverseInduction with
    | last => simp [penult]
    | cast i ih =>
      have he : i.castSucc.rev.val = i.succ.rev.val+1 := by simp [Fin.rev];omega
      rw [he,pow_succ',mul_assoc,← ih]
      unfold t
      rw [div_mul_eq_mul_div,eq_div_iff ha₀,mul_comm]
      exact hh i
  have hn : x (penult n) ≠ 0 := by
    intro he
    apply hne
    funext i
    refine Fin.lastCases ?_ (fun k => ?_) i
    · rw [he,sub_zero] at hl
      exact (mul_eq_mul_right_iff.mp hl).resolve_left hs.symm
    · simp [hp k,he]
  have hsum : ∑ i : Fin (n+1), x i.castSucc ≠ 0 := by
    rw [Finset.sum_congr rfl (fun i _ => hp i),← Finset.sum_mul]
    apply mul_ne_zero _ hn
    have h' := Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin (n+1))) (fun i => t ^ i.val)
    rw [show ∑ i : Fin (n+1), t^i.rev.val = ∑ i : Fin (n+1), t^i.val from h']
    exact geo_nonzero t ht
  rw [Matrix.mulVec,dotProduct,Fin.sum_univ_castSucc]
  simpa [extraLift_head] using hsum


theorem dual_eigenvector {T F : Mat n ℝ} (c : Vec n ℝ)
    (h : Tᵀ * F = F * companion c) (hf : F.det ≠ 0)
    (s : ℂ) (hs : s^(n+1) = ∑ i, (c i:ℂ)*s^i.val) :
    ∃ x : Vec n ℂ, cmplx T *ᵥ x = s • x ∧ x ≠ 0 := by
  let y : Vec n ℂ := fun i => s^i.val
  have hy : cmplx (companion c)ᵀ *ᵥ y = s • y := by
    funext i
    refine Fin.lastCases ?_ (fun k => ?_) i
    · simp [Matrix.mulVec,dotProduct,cmplx,companion,Function.swap,y, ← pow_succ',hs]
    · have he (j) : cmplx (companion c)ᵀ k.castSucc j =
          if j = k.succ then (1:ℂ) else 0 := by
        by_cases h' : j=k.succ <;> simp [cmplx,companion,Function.swap,h']
      rw [Matrix.mulVec,dotProduct]
      simp only [he]
      simp [y,pow_succ']
  have he : cmplx Fᵀ * cmplx T = cmplx (companion c)ᵀ * cmplx Fᵀ := by
    unfold cmplx
    rw [← Matrix.map_mul,← Matrix.map_mul,← Matrix.transpose_transpose T,
      ← Matrix.transpose_mul, h,Matrix.transpose_mul]
  have hu : IsUnit (cmplx Fᵀ) := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    change IsUnit (Complex.ofRealHom.mapMatrix Fᵀ).det
    rw [←RingHom.map_det,Matrix.det_transpose]
    exact (isUnit_iff_ne_zero.mpr hf).map _
  obtain ⟨x,hx⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hu y
  change cmplx Fᵀ *ᵥ x = y at hx
  refine ⟨x,?_,?_⟩
  · apply Matrix.mulVec_injective_of_isUnit hu
    rw [Matrix.mulVec_mulVec, he,← Matrix.mulVec_mulVec, Matrix.mulVec_smul,hx,hy]
  · intro hz
    have := congrFun hx 0
    simp [hz,y] at this

theorem visible_of_obs {T : Mat n ℝ} (h : (obs T).det ≠ 0)
    {x : Vec n ℂ} {s : ℂ} (hx : cmplx T *ᵥ x = s • x) (hne : x ≠ 0) : x 0 ≠ 0 := by
  intro h₀
  have hu : IsUnit (obs (cmplx T)) := by
    have he : obs (cmplx T) = Complex.ofRealHom.mapMatrix (obs T) := by
      ext i j
      change ((T.map Complex.ofRealHom)^i.val) 0 j = _
      rw [← Matrix.map_pow];rfl
    rw [he]
    exact ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h)).map _
  apply hne
  apply Matrix.mulVec_injective_of_isUnit hu
  rw [Matrix.mulVec_zero]
  funext i
  change (cmplx T ^ i.val *ᵥ x) 0 = 0
  rw [eigen_power hx,Pi.smul_apply,h₀,smul_zero]


def extraTable (α e : ℝ) (D : Mat (n+1) ℝ) :=
  α • (1 : Mat (n+1+1) ℝ) + extraLift n e * (D * direction n e)

theorem extraTable_cont (α : ℝ) :
    Continuous (fun p : ℝ × Mat (n+1) ℝ => extraTable α p.1 p.2) :=
  continuous_const.add (((continuous_extraLift n).comp continuous_fst).matrix_mul
    (continuous_snd.matrix_mul ((continuous_direction n).comp continuous_fst)))

theorem extra_right (α e : ℝ) (D : Mat (n+1) ℝ) :
    extraTable α e D *ᵥ rightLaw (n+1+1) e = α • rightLaw (n+1+1) e := by
  rw [extraTable,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,direction_zero,Matrix.mulVec_zero,
    Matrix.mulVec_zero,add_zero]

theorem extra_left (α e : ℝ) (D : Mat (n+1) ℝ) :
    (rightLaw (n+1+1) e ᵥ* pattern n ℝ) ᵥ* extraTable α e D =
      α • (rightLaw (n+1+1) e ᵥ* pattern n ℝ) := by
  rw [extraTable,Matrix.vecMul_add, Matrix.vecMul_smul,Matrix.vecMul_one,
    ←Matrix.vecMul_vecMul, Matrix.vecMul_vecMul _ (pattern n ℝ) (extraLift n e),
    pattern_lift,Matrix.vecMul_transpose,direction_zero,Matrix.zero_vecMul,add_zero]

theorem extra_realRoot (α e : ℝ) (D : Mat (n+1) ℝ) :
    ∃ v, cmplx (extraTable α e D) *ᵥ v = (α:ℂ) • v ∧ v 0 ≠ 0 := by
  refine ⟨Complex.ofRealHom ∘ rightLaw (n+1+1) e,?_,by simp [rightLaw]⟩
  funext i
  rw [cmplx, ← RingHom.map_mulVec,extra_right]
  simp

theorem extra_lifted (α e : ℝ) (D : Mat (n+1) ℝ)
    {x : Vec (n+1) ℂ} {s : ℂ} (hx : cmplx (D * extraK n e) *ᵥ x = s • x) :
    let v := (extraLift n e).map Complex.ofRealHom *ᵥ x
    cmplx (extraTable α e D) *ᵥ v = ((α:ℂ) + s) • v := by
  let F := (extraLift n e).map Complex.ofRealHom
  let L := (direction n e).map Complex.ofRealHom
  have ht : cmplx (extraTable α e D) =
      (α:ℂ) • (1 : Mat (n+1+1) ℂ) + F * (cmplx D * L) := by
    unfold F L cmplx extraTable
    rw [← Matrix.map_mul,← Matrix.map_mul]
    ext i j
    simp only [Matrix.map_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,map_add,map_mul,
      Matrix.one_apply]
    split <;> simp
  dsimp only
  rw [ht, Matrix.add_mulVec,Matrix.smul_mulVec, Matrix.one_mulVec, add_smul,
    ← Matrix.mulVec_mulVec,Matrix.mulVec_mulVec x (cmplx D * L) F,Matrix.mul_assoc]
  have he : cmplx D * (L * F) = cmplx (D * extraK n e) := by
    unfold cmplx L F extraK
    rw [←Matrix.map_mul,←Matrix.map_mul]
  rw [he,hx,Matrix.mulVec_smul]

