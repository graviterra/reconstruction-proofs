module
public import TetraStereo.ConstructionOpen
/-! Graviterra • a one-dimensional alternative to implicit spectral perturbation. -/
open Matrix Filter Topology Set
namespace Graviterra.Construction
@[expose] public noncomputable section
variable {n : ℕ}

theorem nearby_zero (f : ℝ × ℝ → ℝ)
    (hc : ∀ᶠ p in 𝓝 ((0,0):ℝ × ℝ), ContinuousAt f p)
    (hz : ∀ᶠ r in 𝓝 (0:ℝ), f (0,r) = r)
    (V : Set (ℝ × ℝ)) (hv : V ∈ 𝓝 (0,0)) :
    ∀ᶠ e in 𝓝 (0:ℝ), ∃ r, (e,r) ∈ V ∧ f (e,r) = 0 := by
  obtain ⟨U,hU,W,hW,h⟩ := mem_nhds_prod_iff.mp (inter_mem hc hv)
  obtain ⟨d,hd,hd'⟩ := Metric.mem_nhds_iff.mp (inter_mem hW hz)
  let a := -d/2
  let b := d/2
  have ha : a < 0 := by unfold a;linarith
  have hb : 0 < b := half_pos hd
  have hw : Icc a b ⊆ W ∩ {r | f (0,r) = r} := by
    refine Set.Subset.trans ?_ hd'
    intro r hr
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt]
    obtain ⟨hl,hu⟩ := hr
    unfold a at hl
    unfold b at hu
    constructor <;> linarith
  have h₁ (e r) (he : e ∈ U) (hr : r ∈ Icc a b) :
      ContinuousAt f (e,r) ∧ (e,r) ∈ V := h ⟨he,(hw hr).1⟩
  have h₂ (r) (hr : r ∈ Icc a b) : ContinuousAt (fun e => f (e,r)) 0 :=
    (h₁ _ _ (mem_of_mem_nhds hU) hr).1.comp (f := fun e => (e,r)) (by fun_prop)
  have hab := ha.le.trans hb.le
  have hlo : ∀ᶠ e in 𝓝 (0:ℝ), f (e,a) < 0 :=
    (h₂ _ (left_mem_Icc.mpr hab)).eventually_lt continuousAt_const
      (by rw [show f (0,a) = a from (hw (left_mem_Icc.mpr hab)).2]; exact ha)
  have hhi : ∀ᶠ e in 𝓝 (0:ℝ), 0 < f (e,b) :=
    continuousAt_const.eventually_lt (h₂ _ (right_mem_Icc.mpr hab))
      (by rw [show f (0,b) = b from (hw (right_mem_Icc.mpr hab)).2];exact hb)
  filter_upwards [hU,hlo,hhi] with e he h₁' h₂'
  have hcont : ContinuousOn (fun r => f (e,r)) (Icc a b) :=
    fun r hr => ((h₁ e r he hr).1.comp (f := fun t => (e,t)) (by fun_prop)).continuousWithinAt
  obtain ⟨r,hr,hz'⟩ := intermediate_value_Icc hab hcont (show 0 ∈ Icc _ _ from ⟨h₁'.le,h₂'.le⟩)
  exact ⟨r,(h₁ e r he hr).2,hz'⟩

def orbit (c : Vec n ℝ) (T : Mat n ℝ) := frame T * companion c * (frame T)⁻¹

theorem orbit_cont (c : Vec n ℝ) {T : Mat n ℝ} (h : (obs T).det ≠ 0) :
    ContinuousAt (orbit c) T := by
  have hi : ContinuousAt Inv.inv (frame T) :=
    continuousAt_matrix_inv _ (by rw [Ring.inverse_eq_inv'];exact continuousAt_inv₀ (frame_det h))
  exact ((frame_cont h).mul continuousAt_const).mul (hi.comp (frame_cont h))

theorem orbit_eq (c : Vec n ℝ) {T : Mat n ℝ} (h : (obs T).det ≠ 0) :
    orbit c T = restore c T := by
  have he := restore_conjugates c T (companion c) (companion_step c)
    (fun i => by simp [companion]) h
  rw [orbit,← he, Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr
    (frame_det h)),mul_one]

theorem orbit_trace (c : Vec n ℝ) {T : Mat n ℝ} (h : (obs T).det ≠ 0) :
    (orbit c T).trace = (companion c).trace := by
  rw [orbit, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _
    (isUnit_iff_ne_zero.mpr (frame_det h)),one_mul]

def corrected (c : Vec n ℝ) (K C : Mat n ℝ) := (orbit c (C*K)ᵀ)ᵀ * K⁻¹

theorem corrected_rows (c : Vec n ℝ) {K C : Mat n ℝ}
    (hk : K.det ≠ 0) (h : (obs (C*K)ᵀ).det ≠ 0) (i j) (hi : i ≠ 0) :
    corrected c K C i j = C i j := by
  rw [corrected,orbit_eq c h, Matrix.mul_apply]
  simp only [Matrix.transpose_apply,restore_unchanged _ _ _ _ hi]
  rw [← Matrix.mul_apply,Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hk),
    mul_one]

theorem corrected_corner (c : Vec n ℝ) {K C : Mat n ℝ}
    (hk : K.det ≠ 0) (h : (obs (C*K)ᵀ).det ≠ 0) (hz : C 0 0 = 0)
    (h₀ : ∀ i, K i 0 = if i = 0 then -1 else 0) :
    corrected c K C 0 0 = (C*K).trace - (companion c).trace := by
  let D := corrected c K C
  have ht : (D*K).trace = (companion c).trace := by
    unfold D corrected
    rw [Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hk),mul_one,Matrix.trace_transpose,
      orbit_trace c h]
  have hev (i : Fin n) : (D*K) i.succ i.succ = (C*K) i.succ i.succ := by
    simp only [Matrix.mul_apply,D,corrected_rows c hk h _ _ i.succ_ne_zero]
  rw [← ht,Matrix.trace,Matrix.trace,Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp only [Matrix.diag_apply,hev]
  simp [Matrix.mul_apply,h₀,mul_ite,hz,D]


theorem feedback_near (c : Vec n ℝ) (K C : ℝ → Mat n ℝ) (hk : Continuous K)
    (hc : Continuous C) (hi : (K 0).det ≠ 0)
    (ho : (obs (C 0*K 0)ᵀ).det ≠ 0)
    (h₀ : ∀ i, K 0 i 0 = if i = 0 then -1 else 0)
    (hc₀ : ∀ r, C r 0 0 = 0)
    (htr : ∀ r, (C r * K 0).trace = (companion c).trace + r)
    (hf : (C 0 * K 0)ᵀ * frame (C 0 * K 0)ᵀ = frame (C 0 * K 0)ᵀ * companion c)
    (V : Set (ℝ × Mat n ℝ)) (hv : V ∈ 𝓝 (0,C 0)) :
    ∀ᶠ e in 𝓝 (0:ℝ), ∃ (r : ℝ) (D F : Mat n ℝ), (e,D) ∈ V ∧ D 0 0 = 0 ∧
      (∀ i j, i ≠ 0 → D i j = C r i j) ∧ F.det ≠ 0 ∧
      (D*K e)ᵀ * F = F * companion c := by
  let T := fun p : ℝ × ℝ => (C p.2 * K p.1)ᵀ
  let D := fun p : ℝ × ℝ => corrected c (K p.1) (C p.2)
  have ht : Continuous T := ((hc.comp continuous_snd).mul (hk.comp continuous_fst)).matrix_transpose
  have hh : ∀ᶠ p in 𝓝 ((0,0) : ℝ × ℝ), (K p.1).det ≠ 0 ∧ (obs (T p)).det ≠ 0 :=
    (((hk.comp continuous_fst).matrix_det.continuousAt (x := ((0,0):ℝ × ℝ))).eventually_ne hi).and
      (((obs_cont.comp ht).matrix_det.continuousAt (x := ((0,0):ℝ × ℝ))).eventually_ne ho)
  have hd (p : ℝ × ℝ) (hp : (K p.1).det ≠ 0 ∧ (obs (T p)).det ≠ 0) :
      ContinuousAt D p := by
    have hinv : ContinuousAt Inv.inv (K p.1) :=
      continuousAt_matrix_inv _ (by rw [Ring.inverse_eq_inv'];exact continuousAt_inv₀ hp.1)
    have hc' : ContinuousAt (fun q => (orbit c (T q))ᵀ) p :=
      (continuous_id.matrix_transpose.continuousAt.comp
        ((orbit_cont c hp.2).comp ht.continuousAt))
    exact hc'.mul (hinv.comp (f := fun q : ℝ × ℝ => K q.1) (hk.comp continuous_fst).continuousAt)
  have hfix : D (0,0) = C 0 := by
    change (frame (C 0*K 0)ᵀ * companion c * (frame (C 0*K 0)ᵀ)⁻¹)ᵀ * (K 0)⁻¹ = C 0
    rw [←hf,Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (frame_det ho)),
      mul_one, Matrix.transpose_transpose, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hi),mul_one]
  have hv' : ∀ᶠ p in 𝓝 ((0,0):ℝ × ℝ), (p.1,D p) ∈ V := by
    have h₁ : ContinuousAt (fun p : ℝ × ℝ => (p.1,D p)) (0,0) :=
      continuousAt_fst.prodMk (hd _ ⟨hi,ho⟩)
    exact h₁.tendsto (by simp only [hfix];exact hv)
  let f := fun p => D p 0 0
  have hfc : ∀ᶠ p in 𝓝 ((0,0):ℝ × ℝ), ContinuousAt f p :=
    hh.mono fun p hp => (continuous_id.matrix_elem 0 0).continuousAt.comp (hd p hp)
  have hfz : ∀ᶠ r in 𝓝 (0:ℝ), f (0,r) = r := by
    have ht' : Tendsto (fun r => ((0:ℝ),r)) (𝓝 (0:ℝ)) (𝓝 (0,0)) :=
      continuousAt_const.prodMk continuousAt_id
    filter_upwards [ht'.eventually hh] with r hr
    change corrected c (K 0) (C r) 0 0 = r
    rw [corrected_corner c hi hr.2 (hc₀ r) h₀,htr]
    ring
  filter_upwards [nearby_zero f hfc hfz _ (hh.and hv')] with e he
  obtain ⟨r,⟨⟨hki,hoi⟩,hvi⟩,hzi⟩ := he
  refine ⟨r,D (e,r),frame (T (e,r)),hvi,hzi,corrected_rows c hki hoi,
    frame_det hoi,?_⟩
  change (((orbit c (T (e,r)))ᵀ * (K e)⁻¹) * K e)ᵀ * _ = _
  rw [Matrix.mul_assoc _ (K e)⁻¹, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hki),
    mul_one,Matrix.transpose_transpose,orbit, Matrix.mul_assoc,Matrix.nonsing_inv_mul _
      (isUnit_iff_ne_zero.mpr (frame_det hoi)),mul_one]

