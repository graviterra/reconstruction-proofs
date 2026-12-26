module
public import TetraStereo.AsymptoticTwoPoint
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
@[expose] public noncomputable section
open Module Finset Matrix Filter Topology
open scoped Classical IntermediateField
namespace Graviterra.Cost
open Transfer Absorption
variable {I J : Type} [Fintype I] [Fintype J]
variable {r c μ δ η s : ℝ} {n h d : ℕ}

variable {A L : Matrix I I ℝ} {x y z : I → ℝ} {B ε : ℝ}

def Spike (F : ℝ → Matrix I I ℝ) (h : ℕ) (c : ℝ) (n : ℕ) :=
  ∃ ρ : ℝ, 0 < ρ ∧ ∃ᶠ δ in 𝓝[>] (0:ℝ), ¬ Cheap F h c (ρ * δ^((n:ℝ)⁻¹)) δ

theorem Cheap.mono {F : ℝ → Matrix I I ℝ} {ε ε' : ℝ}
    (h : Cheap F n c ε δ) (le : ε ≤ ε') : Cheap F n c ε' δ := by
  obtain ⟨p,hp,b⟩ := h
  exact ⟨p,hp,b.trans (by linarith)⟩

theorem paired {F : ℝ → Matrix I I ℝ} (hn : 0 < n)
    {ρ q : ℝ} (hp : 0 < ρ) (hq : 0 < q)
    (pair : ∀ᶠ η in 𝓝[>] (0:ℝ),
      ¬ (Cheap F 1 c (ρ*η) (η^n) ∧ Cheap F 1 c (ρ*η) (η^n/(1+q*η)))) :
    Spike F 1 c n := by
  refine ⟨ρ,hp,?_⟩
  intro h
  simp only [not_not] at h
  have t : Tendsto (fun η : ℝ => η^n) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa [zero_pow hn.ne'] using (tendsto_id.mono_left
        (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)) (a:=(0:ℝ)))).pow n
    · filter_upwards [self_mem_nhdsWithin] with η he
      exact pow_pos he _
  have t' : Tendsto (fun η : ℝ => η^n/(1+q*η)) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · have hc : ContinuousAt (fun η : ℝ => η^n/(1+q*η)) 0 := by fun_prop (disch:=simp)
      simpa [zero_pow hn.ne'] using hc.continuousWithinAt (s:=Set.Ioi 0) |>.tendsto
    filter_upwards [self_mem_nhdsWithin] with η he
    have hpos : 0 < η := he
    exact div_pos (pow_pos hpos _) (by positivity)
  obtain ⟨η,he,hs,hm,ht⟩ :=
    ((show ∀ᶠ η in 𝓝[>] (0:ℝ), 0 < η from self_mem_nhdsWithin).and ((pair).and ((t.eventually h).and (t'.eventually h)))).exists
  have hpos : 0 < η := he
  have e : (η^n)^((n:ℝ)⁻¹) = η := Real.pow_rpow_inv_natCast hpos.le hn.ne'
  have e' : (η^n/(1+q*η))^((n:ℝ)⁻¹) ≤ η :=
    (Real.rpow_le_rpow (by positivity)
      (div_le_self (pow_nonneg hpos.le _) (le_add_of_nonneg_right (by positivity)))
      (by positivity)).trans_eq e
  exact hs ⟨hm.mono (by rw [e]),ht.mono (mul_le_mul_of_nonneg_left e' hp.le)⟩

theorem Law.spike_high [Nonempty I] {K : IntermediateField ℚ ℝ} (H : Law A L x y s)
    (hs : 0 < s) (lin : LinearIndependent ℚ y)
    (sp : Submodule.span ℚ (Set.range y) = K.toSubalgebra.toSubmodule)
    (card : Fintype.card I = d+1) (hd : 0 < d) :
    Spike (fun δ => A+δ • L) 1 s⁻¹ (d+1) := by
  obtain ⟨ρ,hp,pair⟩ := H.two_point hs lin sp card hd
  refine paired (Nat.succ_pos d) hp one_pos ?_
  filter_upwards [Ioo_mem_nhdsGT hp] with η hη
  rw [one_mul]
  exact pair _ hη.1 hη.2.le


end Graviterra.Cost
