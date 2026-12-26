module
public import TetraStereo.AsymptoticSpike
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
@[expose] public noncomputable section
open Module Finset Matrix Filter Topology
open scoped Classical IntermediateField
namespace Graviterra.Cost
open Transfer Absorption
variable {I J : Type} [Fintype I] [Fintype J]
variable {r c μ δ η s : ℝ} {n h d : ℕ}

variable {A L : Matrix I I ℝ} {x y z : I → ℝ} {B ε : ℝ}

theorem half_gap {a b : ℕ} {q : ℝ} (hq : 0 < q) (eq : q*c = 1/2)
    (hp : 0 < η) (hu : q*η < 1)
    (l : c ≤ η*a) (u : η*a ≤ c+1/4*η)
    (l' : c ≤ η/(1+q*η)*b) (u' : η/(1+q*η)*b ≤ c+1/4*η) : False := by
  have pos : 0 < 1+q*η := by positivity
  rw [div_mul_eq_mul_div,le_div_iff₀ pos] at l'
  rw [div_mul_eq_mul_div,div_le_iff₀ pos] at u'
  have d := congrArg (fun r : ℝ => r * η) eq
  have ab : (a:ℝ) < b := (mul_lt_mul_iff_right₀ hp).mp (by linarith)
  have ba : (b:ℝ) < a+1 := (mul_lt_mul_iff_right₀ hp).mp
    (by linarith [mul_lt_mul_of_pos_right hu hp])
  have ab' : a < b := by exact_mod_cast ab
  have ba' : b < a+1 := by exact_mod_cast ba
  omega

theorem cheap_integer {F : ℝ → Matrix I I ℝ} (hc : Cheap F 1 c ε δ)
    (lo : ∀ z, Achieves (F δ) 1 z → c ≤ δ*volume z) :
    ∃ k : ℕ, c ≤ δ*k ∧ δ*k ≤ c+ε := by
  obtain ⟨p,win,le⟩ := hc
  have l := lo _ win
  refine ⟨∑ i, p i,?_⟩
  simpa [volume,naturalVec] using And.intro l le

theorem Law.spike_one (H : Law A L x y s) (hs : 0 < s) (card : Fintype.card I = 1) :
    Spike (fun δ => A+δ • L) 1 s⁻¹ 1 := by
  obtain ⟨i,hi⟩ := Fintype.card_eq_one_iff.mp card
  let _ : Unique I := ⟨⟨i⟩,hi⟩
  have di : (default:I) = i := hi _
  have yi : y i = 1 := by simpa [di] using H.sy
  have ly : (L *ᵥ y) i = s := by
    have xi : x i = 1 := by simpa [di] using H.sx
    simpa [dotProduct,xi,di] using H.mean
  have l (δ : ℝ) (z : I → ℝ) (win : Achieves (A+δ • L) 1 z) :
      s⁻¹ ≤ δ*volume z := by
    have e : z = volume z • y := by
      ext j;rw [hi j];simp [volume,di,yi]
    have h := win.2 i
    rw [e,add_mulVec,mulVec_smul,H.right,smul_zero,zero_add,smul_mulVec,
      mulVec_smul,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,ly] at h
    exact (inv_le_iff_one_le_mul₀ hs).mpr (by linarith)
  let q := s/2
  have qp : 0 < q := by unfold q;positivity
  refine paired (n:=1) one_pos (show 0 < (1:ℝ)/4 by norm_num) qp ?_
  filter_upwards [Ioo_mem_nhdsGT (inv_pos.mpr qp)] with η hη
  rw [pow_one]
  rintro ⟨a,b⟩
  obtain ⟨k,hk,uk⟩ := cheap_integer a (l η)
  obtain ⟨m,hm,um⟩ := cheap_integer b (l _)
  exact half_gap qp (by unfold q;field_simp) hη.1
    (by simpa [qp.ne'] using mul_lt_mul_of_pos_left hη.2 qp) hk uk hm um

theorem Law.spike [Nonempty I] {K : IntermediateField ℚ ℝ} (H : Law A L x y s)
    (hs : 0 < s) (lin : LinearIndependent ℚ y)
    (sp : Submodule.span ℚ (Set.range y) = K.toSubalgebra.toSubmodule) :
    Spike (fun δ => A+δ • L) 1 s⁻¹ (Fintype.card I) := by
  have pos := Fintype.card_pos (α:=I)
  by_cases h : Fintype.card I = 1
  · rw [h];exact H.spike_one hs h
  let d := Fintype.card I-1
  have eq : Fintype.card I = d+1 := by unfold d;omega
  rw [eq]
  exact H.spike_high hs lin sp eq (by unfold d;omega)


end Graviterra.Cost
