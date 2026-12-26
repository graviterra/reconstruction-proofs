module
public import TetraStereo.AsymptoticControl
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
@[expose] public noncomputable section
open Module Finset Matrix Filter Topology
open scoped Classical IntermediateField
namespace Graviterra.Cost
open Transfer Absorption
variable {I J : Type} [Fintype I] [Fintype J]
variable {r c μ δ η s : ℝ} {n h d : ℕ}

variable {A L : Matrix I I ℝ} {x y z : I → ℝ} {B ε : ℝ}

def volume (z : I → ℝ) := ∑ j, z j

def Achieves (A : Matrix I I ℝ) (a : ℝ) (z : I → ℝ) :=
  (∀ i, 0 ≤ z i) ∧ ∀ i, a ≤ (A *ᵥ z) i

theorem Law.defect (H : Law A L x y s) (hs : 0 < s) :
    ∃ D : ℝ, 0 < D ∧ ∀ (δ : ℝ) (z : I → ℝ), 0 < δ → Achieves (A+δ • L) 1 z →
      δ*volume z ≤ s⁻¹+1 → (∀ i, |z i-volume z*y i| ≤ D) ∧ s⁻¹-D*δ ≤ δ*volume z := by
  obtain ⟨K,lk,both⟩ := balance H.xp H.sx
  obtain ⟨C,cp,near⟩ := H.transverse
  let B := weight L * (s⁻¹+1)
  have kp := one_pos.trans_le lk
  have lp := weight_pos L
  have bp : 0 < B := by unfold B;positivity
  let U := C*(K*B)
  have up : 0 < U := by unfold U;positivity
  let T := weight L * U
  have tp : 0 < T := mul_pos lp up
  refine ⟨U+T/s,by positivity,fun δ z hd win small => ?_⟩
  have bnd (i) : |(δ • z) i| ≤ s⁻¹+1 := by
    rw [Pi.smul_apply,smul_eq_mul,abs_of_nonneg (mul_nonneg hd.le (win.1 i))]
    exact (mul_le_mul_of_nonneg_left (single_le_sum (fun i _ => win.1 i) (mem_univ i))
      hd.le).trans small
  have low (i) : -B ≤ (A *ᵥ z) i := by
    have g : (L *ᵥ (δ • z)) i ≤ B := (le_abs_self _).trans (mv_bound L (by positivity) bnd i)
    have h := win.2 i
    rw [add_mulVec,smul_mulVec,Pi.add_apply] at h
    rw [mulVec_smul] at g
    linarith
  have bd := both _ B bp.le (by rw [dotProduct_mulVec,H.left,zero_dotProduct]) low
  have clos (i) : |z i - volume z*y i| ≤ U := near z _ (by positivity) bd i
  refine ⟨fun i => (clos i).trans (le_add_of_nonneg_right (div_nonneg tp.le hs.le)),?_⟩
  have h (i) : 1 ≤ (A *ᵥ z) i + δ*(volume z*(L *ᵥ y) i + T) := by
    have p := mv_diff L (u:=z) (v:=volume z • y) up.le clos i
    rw [mulVec_smul,Pi.smul_apply,smul_eq_mul] at p
    have q := win.2 i
    rw [add_mulVec,smul_mulVec,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at q
    exact q.trans (by gcongr;unfold T;linarith [(le_abs_self _).trans p])
  have w := sum_le_sum (s:=univ) fun i _ => mul_le_mul_of_nonneg_left (h i) (H.xp i).le
  simp only [mul_one,H.sx,mul_add,sum_add_distrib,mul_left_comm (x _) δ,
    mul_left_comm (x _) (volume z),←mul_sum,←sum_mul] at w
  have left : ∑ i, x i*(A *ᵥ z) i = 0 := by
    change x ⬝ᵥ (A *ᵥ z) = 0
    rw [dotProduct_mulVec,H.left,zero_dotProduct]
  have mean : ∑ i, x i*(L *ᵥ y) i = s := H.mean
  rw [left,mean] at w
  apply (mul_le_mul_iff_left₀ hs).mp
  rw [sub_mul,inv_mul_cancel₀ hs.ne',add_mul,add_mul,mul_right_comm (T/s),div_mul_cancel₀ _ hs.ne']
  linarith [mul_nonneg up.le (mul_nonneg hd.le hs.le)]


end Graviterra.Cost
