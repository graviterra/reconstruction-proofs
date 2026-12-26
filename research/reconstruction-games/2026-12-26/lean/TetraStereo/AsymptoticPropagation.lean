module
public import TetraStereo.AsymptoticSingle
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
@[expose] public noncomputable section
open Module Finset Matrix Filter Topology
open scoped Classical IntermediateField
namespace Graviterra.Cost
open Transfer Absorption
variable {I J : Type} [Fintype I] [Fintype J]
variable {r c μ δ η s : ℝ} {n h d : ℕ}

variable {A L : Matrix I I ℝ} {x y z : I → ℝ} {B ε : ℝ}

variable {F : ℝ → Matrix I I ℝ} {G : ℝ → Matrix J J ℝ} {K κ β a : ℝ}

def LowerSlope (F : ℝ → Matrix I I ℝ) (c K : ℝ) :=
  ∀ δ m : ℝ, 0 < δ → 0 ≤ m → ∀ z, Achieves (F δ) m z →
    (c-K*δ)*m ≤ δ*volume z

theorem Law.slope (H : Law A L x y s) (hs : 0 < s) :
    ∃ K : ℝ, 0 < K ∧ LowerSlope (fun δ => A+δ • L) s⁻¹ K := by
  obtain ⟨D,dp,control⟩ := H.defect hs
  refine ⟨D,dp,fun δ m hd hm z win => ?_⟩
  rcases hm.eq_or_lt with e|mp
  · subst m
    rw [mul_zero]
    exact mul_nonneg hd.le (sum_nonneg fun j _ => win.1 j)
  have ok : Achieves (A+δ • L) 1 (m⁻¹ • z) := by
    refine ⟨fun i => mul_nonneg (inv_pos.mpr mp).le (win.1 i),fun i => ?_⟩
    rw [mulVec_smul,Pi.smul_apply,smul_eq_mul,le_inv_mul_iff₀ mp,mul_one]
    exact win.2 i
  have l : s⁻¹-D*δ ≤ δ*volume (m⁻¹ • z) := by
    rcases le_or_gt (δ*volume (m⁻¹ • z)) (s⁻¹+1) with le|gt
    · exact (control δ _ hd ok le).2
    exact le_trans (by nlinarith) gt.le
  have e : volume (m⁻¹ • z) = m⁻¹*volume z := by simp [volume,mul_sum]
  rwa [e,mul_left_comm,le_inv_mul_iff₀ mp,mul_comm m] at l

theorem cascade (lo : LowerSlope F c K) (kp : 0 < K) (bp : 0 < β)
    (bd : c*β+K*κ ≤ 1) (hd : 0 < δ) (pos : δ*β ≤ κ)
    {z : I ⊕ J → ℝ} (win : Achieves (couple κ β F G δ) 1 z) :
    Achieves (G δ) 1 (z ∘ Sum.inr) ∧
    κ*c * volume (z ∘ Sum.inr) ≤ δ * volume z := by
  let x := z ∘ Sum.inl
  let y := z ∘ Sum.inr
  have nn : 0 ≤ volume y := sum_nonneg fun i _ => win.1 _
  refine ⟨⟨fun i => win.1 _,fun i => ?_⟩,?_⟩
  · have q := win.2 (.inr i)
    rw [couple,fromBlocks_mulVec,Sum.elim_inr,zero_mulVec,zero_add] at q
    exact q
  have top : Achieves (F δ) ((κ-δ*β)*volume y) x := by
    refine ⟨fun i => win.1 _,fun i => ?_⟩
    have q := win.2 (.inl i)
    rw [couple,fromBlocks_mulVec,Sum.elim_inl,Pi.add_apply] at q
    change 1 ≤ (F δ *ᵥ x) i + ∑ j, -(κ-δ*β)*y j at q
    rw [←mul_sum,neg_mul] at q
    unfold volume;linarith
  have l := lo _ _ hd (mul_nonneg (sub_nonneg.mpr pos) nn) _ top
  have e : volume z = volume x + volume y := Fintype.sum_sum_type z
  have h : κ*c ≤ (c-K*δ)*(κ-δ*β)+δ := by
    linarith [mul_le_mul_of_nonneg_left bd hd.le,show 0 ≤ K*δ^2*β by positivity]
  rw [e]
  change κ*c * volume y ≤ _
  linarith [mul_le_mul_of_nonneg_right h nn]

theorem Spike.couple (lo : LowerSlope F c K) (sp : Spike G h a n)
    (cp : 0 < c) (kp : 0 < K) (bp : 0 < β) (hp : 0 < κ)
    (bd : c*β+K*κ ≤ 1) : Spike (Cost.couple κ β F G) (h+1) (κ*c*a) n := by
  obtain ⟨ρ,rp,often⟩ := sp
  refine ⟨κ*c*ρ,by positivity,?_⟩
  refine (often.and_eventually (Ioo_mem_nhdsGT (div_pos hp bp))).mono ?_
  rintro δ ⟨bad,hd⟩ ⟨z,win,cheap⟩
  obtain ⟨child,le⟩ := cascade lo kp bp bd hd.1 ((lt_div_iff₀ bp).mp hd.2).le win
  apply bad
  refine ⟨z ∘ Sum.inr,child,?_⟩
  rw [pow_succ] at cheap
  apply (mul_le_mul_iff_right₀ (mul_pos hp cp)).mp
  have l := mul_le_mul_of_nonneg_left le (pow_nonneg hd.1.le h)
  change κ*c * (δ^h * volume (naturalVec z ∘ Sum.inr)) ≤ _
  linarith


end Graviterra.Cost
