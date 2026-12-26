module
public import TetraStereo.ConstructionVisibility
public import TetraStereo.ConstructionUpper
/-! Graviterra • bounded reward window with an extra continuing pair. -/
open Matrix Filter Topology
namespace Graviterra.Construction
@[expose] public noncomputable section
variable {n : ℕ}

theorem extra_legal (α e : ℝ) (D : Mat (n+1) ℝ) (h₁ : ∀ i, D i i = 0)
    (h₂ : D (penult n) (Fin.last _) = 0) :
    Legal (pattern n ℝ) (pattern n ℝ * extraTable α e D) := by
  rw [extraTable, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one,← Matrix.mul_assoc, pattern_lift]
  intro i j
  refine Fin.cases (by simp [pattern]) (fun k => ?_) i
  refine Fin.cases (by simp [pattern]) (fun l => ?_) j
  intro hh
  rw [Matrix.add_apply, Matrix.smul_apply,hh,smul_zero,zero_add]
  have hz : D k l = 0 := by
    by_cases hk : k=l
    · exact hk.symm ▸ h₁ l
    by_cases he : k = penult n ∧ l = Fin.last _
    · obtain ⟨rfl,rfl⟩ := he; exact h₂
    simp [pattern,shearMask,hk,he] at hh
  simp [Matrix.mul_apply,direction,Function.swap,hz]

theorem extra_base (α : ℝ) (a : Vec (n+1+1) ℂ) (b : Vec (n+1+1) ℚ)
    (hin : Function.Injective a) (ha : a 0 = (α:ℂ))
    (hp : ∀ j, (a j)^(n+1+1+1) = ∑ k, (b k : ℂ) * (a j)^k.val)
    (c : Vec (n+1) ℝ) (ht : (companion c).trace ≠ 0)
    (hs : ∀ i : Fin (n+1+1), a i.succ - (α:ℂ) ≠ ((companion c).trace : ℂ))
    (hr : ∀ i : Fin (n+1+1), (a i.succ - (α:ℂ))^(n+1+1) =
      ∑ j, (c j:ℂ)*(a i.succ-(α:ℂ))^j.val)
    (d : ℝ) (hd : 0 < d) (hbound : ∀ i : Fin (n+1+1), ‖a i.succ - (α:ℂ)‖ < d) :
    (obs (extraTable α 0 (rowTrial d c 0))).det ≠ 0 := by
  suffices h : ∀ i, ∃ v, cmplx (extraTable α 0 (rowTrial d c 0)) *ᵥ v = a i • v ∧ v 0 ≠ 0 from
    (real_spectral_model _ a b hin hp h).1
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [ha];exact extra_realRoot _ _ _
  · let T := restore c (seed n d (companion c).trace)
    have he : rowTrial d c 0 * extraK n 0 = Tᵀ := by rw [rowTrial_k,trial_zero]
    have hst := seed_stair (n := n) hd.ne' ht
    have hf : (Tᵀ)ᵀ * frame T = frame T * companion c := by
      rw [Matrix.transpose_transpose];exact restore_fixed c hst
    obtain ⟨x,hx₁,hx₂⟩ := dual_eigenvector c hf
      (frame_det (stair_observable (stair_restore c hst))) _ (hr j)
    refine ⟨_,?_,stair_visibility d _ c hx₁ hx₂ (hbound j) (hs j)⟩
    rw [← he] at hx₁
    simpa using extra_lifted α 0 _ hx₁

theorem extra_good (α e : ℝ) (a : Vec (n+1+1) ℂ) (hin : Function.Injective a)
    (ha : a 0 = (α:ℂ)) (c : Vec (n+1) ℝ)
    (hr : ∀ i : Fin (n+1+1), (a i.succ - (α:ℂ))^(n+1+1) =
      ∑ j, (c j:ℂ)*(a i.succ-(α:ℂ))^j.val)
    (D F : Mat (n+1) ℝ) (ho : (obs (extraTable α e D)).det ≠ 0)
    (hf : F.det ≠ 0) (h : (D*extraK n e)ᵀ * F = F * companion c) :
    ∀ i, ∃ v, cmplx (extraTable α e D) *ᵥ v = a i • v ∧ v 0 ≠ 0 := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [ha];exact extra_realRoot _ _ _
  · obtain ⟨x,hx₁,hx₂⟩ := dual_eigenvector c h hf _ (hr j)
    have hne : a j.succ - (α:ℂ) ≠ 0 := sub_ne_zero.mpr (by rw [← ha];exact hin.ne j.succ_ne_zero)
    have h₁ := extra_lifted α e D hx₁
    let F' := (extraLift n e).map Complex.ofRealHom
    let L := (direction n e).map Complex.ofRealHom
    have hz : F' *ᵥ x ≠ 0 := by
      intro he
      have h' : cmplx (D*extraK n e) = cmplx D * (L * F') := by
        unfold cmplx L F' extraK
        rw [← Matrix.map_mul,←Matrix.map_mul]
      apply (smul_ne_zero hne hx₂)
      rw [← hx₁,h',← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,he,
        Matrix.mulVec_zero,Matrix.mulVec_zero]
    exact ⟨_,by simpa using h₁,visible_of_obs ho h₁ hz⟩


theorem extra_bounded (hn : n ≠ 0) (α : ℝ) (a : Vec (n+1+1) ℂ) (b : Vec (n+1+1) ℚ)
    (hin : Function.Injective a) (ha : a 0 = (α:ℂ))
    (hp : ∀ j, (a j)^(n+1+1+1) = ∑ k, (b k : ℂ) * (a j)^k.val)
    (c : Vec (n+1) ℝ) (ht : (companion c).trace ≠ 0)
    (hs : ∀ i : Fin (n+1+1), a i.succ - (α:ℂ) ≠ ((companion c).trace : ℂ))
    (hr : ∀ i : Fin (n+1+1), (a i.succ - (α:ℂ))^(n+1+1) =
      ∑ j, (c j:ℂ)*(a i.succ-(α:ℂ))^j.val) :
    ∃ A : ℝ, 0 < A ∧ ∀ η : ℝ, 0 < η →
      ∃ (B : Mat (n+1+1) ℚ) (x y : Vec (n+1+1) ℝ), Legal (pattern n ℚ) B ∧
      Eligible x (η/2) ∧ Eligible y (η/2) ∧
      cast B *ᵥ y = α • (pattern n ℝ *ᵥ y) ∧
      x ᵥ* cast B = α • (x ᵥ* pattern n ℝ) ∧
      ∀ i j, |cast B i j - α * pattern n ℝ i j| < A := by
  obtain ⟨d',hd'⟩ := (Set.finite_range (fun i : Fin (n+1+1) => ‖a i.succ - (α:ℂ)‖)).bddAbove
  let d := max 0 d' + 1
  have hd : 0 < d := by unfold d; positivity
  have hbound (i : Fin (n+1+1)) : ‖a i.succ - (α:ℂ)‖ < d := by
    have h : ‖a i.succ - (α:ℂ)‖ ≤ d' := hd' ⟨i,rfl⟩
    unfold d;linarith [le_max_right (0:ℝ) d']
  let p₀ : ℝ × Mat (n+1) ℝ := (0,rowTrial d c 0)
  let T := fun p : ℝ × Mat (n+1) ℝ => extraTable α p.1 p.2
  let Q := pattern n ℝ
  let M := Q * T p₀
  obtain ⟨A',hA'⟩ := (Set.finite_range (fun ij : Fin (n+1+1+1) × Fin (n+1+1+1) =>
    |M ij.1 ij.2 - α * Q ij.1 ij.2|)).bddAbove
  let A := max 0 A' + 1
  have hM : M ∈ Window α 1 A Q := by
    intro i j
    rw [one_mul]
    have h : |M i j - α * Q i j| ≤ A' := hA' ⟨(i,j),rfl⟩
    unfold A;linarith [le_max_right (0:ℝ) A']
  have h₁ : ∀ᶠ p in 𝓝 p₀, (obs (T p)).det ≠ 0 :=
    ((obs_cont.comp (extraTable_cont α)).matrix_det.continuousAt (x := p₀)).eventually_ne
      (extra_base α a b hin ha hp c ht hs hr d hd hbound)
  have h₂ : ∀ᶠ p in 𝓝 p₀, Q * T p ∈ Window α 1 A Q :=
    ((continuous_const.mul (extraTable_cont α)).tendsto p₀)
      ((open_window _ _ _ _).mem_nhds hM)
  have hu := extra_near hn hd.ne' c ht _ (h₁.and h₂)
  refine ⟨A,by unfold A;positivity,fun η hη => ?_⟩
  have h₃ : ∀ᶠ e in 𝓝 (0:ℝ), (↑(n+1+1):ℝ)*e < 1 :=
    (continuousAt_const.mul continuousAt_id).eventually_lt continuousAt_const (by simp)
  have h₄ : ∀ᶠ e in 𝓝[>] (0:ℝ), Small (n+1+1) e (η/2) := by
    filter_upwards [self_mem_nhdsWithin,
      (gt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds,
      (gt_mem_nhds (half_pos hη)).filter_mono nhdsWithin_le_nhds,
      h₃.filter_mono nhdsWithin_le_nhds] with e he h₁' h₂' h₃'
    exact ⟨he,h₁',h₃',h₂'⟩
  obtain ⟨e,he,D,F,⟨ho,hW⟩,hd₁,hd₂,hF,hC⟩ := (h₄.and (hu.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨_,hf⟩ := real_spectral_model (extraTable α e D) a b hin hp
    (extra_good α e a hin ha c hr D F ho hF hC)
  obtain ⟨B,x,y,hB,hw,hx,hy,hx₁,hy₁⟩ :=
    approx_any (pattern n ℚ) pattern_unit (by rw [pattern_cast];exact extra_binary)
      (fun i => by refine Fin.cases (by simp [pattern]) (fun j => ?_) i; simp [pattern])
      (by rw [pattern_cast];exact extra_legal α e D hd₁ hd₂) ho
      (companion b) (companion_step b) hf α (η/2) _ _ (right_eligible he) (right_eligible he)
      (extra_right α e D) (by rw [pattern_cast];exact extra_left α e D)
      (Window α 1 A Q) (by rw [pattern_cast];exact (open_window _ _ _ _).mem_nhds hW)
  rw [pattern_cast] at hx₁ hy₁
  exact ⟨B,x,y,hB,hx,hy,hx₁,hy₁,fun i j => by simpa only [one_mul] using hw i j⟩

