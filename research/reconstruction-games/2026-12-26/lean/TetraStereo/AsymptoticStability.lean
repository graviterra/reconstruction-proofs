module
public import TetraStereo.AsymptoticDefect
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
@[expose] public noncomputable section
open Module Finset Matrix Filter Topology
open scoped Classical IntermediateField
namespace Graviterra.Cost
open Transfer Absorption
variable {I J : Type} [Fintype I] [Fintype J]
variable {r c μ δ η s : ℝ} {n h d : ℕ}

variable {A L : Matrix I I ℝ} {x y z : I → ℝ} {B ε : ℝ}

theorem Law.stable (H : Law A L x y s) (hs : 0 < s) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ (δ ε : ℝ) (z : I → ℝ), 0 < δ → δ ≤ ε → ε ≤ 1 →
      Achieves (A+δ • L) 1 z → δ*volume z ≤ s⁻¹+ε →
      |δ*volume z-s⁻¹| ≤ D*ε ∧ ∀ i, |(A *ᵥ z) i + s⁻¹*(L *ᵥ y) i - 1| ≤ D*ε := by
  obtain ⟨C,cp,defect⟩ := H.defect hs
  obtain ⟨K,hk,both⟩ := balance H.xp H.sx
  let T := weight L * (C+(C+1))
  have tp : 0 < T := mul_pos (weight_pos L) (by positivity)
  let D := C+1+K*T
  have kp : 0 < K := one_pos.trans_le hk
  have kd : K*T ≤ D := le_add_of_nonneg_left (by positivity)
  have cd : C+1 ≤ D := le_add_of_nonneg_right (by positivity)
  refine ⟨D,by linarith,fun δ ε z hd small hu win cost => ?_⟩
  have ep := hd.trans_le small
  obtain ⟨near,low⟩ := defect _ _ hd win (cost.trans (by linarith))
  have e : |δ*volume z-s⁻¹| ≤ (C+1)*ε :=
    abs_le.mpr ⟨by nlinarith,by nlinarith⟩
  refine ⟨e.trans (mul_le_mul_of_nonneg_right cd ep.le),?_⟩
  have b (i) : |(δ • z) i - (s⁻¹ • y) i| ≤ (C+(C+1))*ε := by
    have yl : |y i| ≤ 1 := by
      rw [abs_of_pos (H.yp i),← H.sy]
      exact single_le_sum (fun i _ => (H.yp i).le) (mem_univ _)
    rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
      show δ*z i-s⁻¹*y i = δ*(z i - volume z*y i)+(δ*volume z-s⁻¹)*y i by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_pos hd,add_mul]
    exact add_le_add ((mul_le_mul small (near i) (abs_nonneg _) ep.le).trans_eq (mul_comm _ _))
      ((mul_le_of_le_one_right (abs_nonneg _) yl).trans e)
  let u := (A *ᵥ z) + s⁻¹ • (L *ᵥ y) - fun _ => (1:ℝ)
  have eq : x ⬝ᵥ u = 0 := by
    unfold u
    rw [dotProduct_sub,dotProduct_add,dotProduct_mulVec,H.left,zero_dotProduct,
      dotProduct_smul,smul_eq_mul,H.mean,inv_mul_cancel₀ hs.ne']
    simp [dotProduct,H.sx]
  have lo (i) : -(T*ε) ≤ u i := by
    have e' := mv_diff L (u:=δ • z) (v:=s⁻¹ • y) (by positivity) b i
    rw [mulVec_smul,mulVec_smul] at e'
    have w := win.2 i
    rw [add_mulVec,smul_mulVec,Pi.add_apply] at w
    unfold T u
    simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at e' w ⊢
    linarith [(le_abs_self _).trans e']
  exact fun i => (both u _ (by positivity) eq lo i).trans
    (by rw [←mul_assoc];exact mul_le_mul_of_nonneg_right kd ep.le)


end Graviterra.Cost
