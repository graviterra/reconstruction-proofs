module
public import TetraStereo.AsymptoticSpacing
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
@[expose] public noncomputable section
open Module Finset Matrix Filter Topology
open scoped Classical IntermediateField
namespace Graviterra.Cost
open Transfer Absorption
variable {I J : Type} [Fintype I] [Fintype J]
variable {r c μ δ η s : ℝ} {n h d : ℕ}

variable {A L : Matrix I I ℝ} {x y z : I → ℝ} {B ε : ℝ}

theorem mv_bound (A : Matrix I I ℝ) (hb : 0 ≤ B) (hz : ∀ j, |z j| ≤ B) (i : I) :
    |(A *ᵥ z) i| ≤ weight A * B := by
  have g := growth (fun i j => A i j) z zero_le_one hb (fun i => by rw [mul_one];exact hz i) i
  rw [mul_one] at g
  exact g

theorem mv_diff (A : Matrix I I ℝ) {u v : I → ℝ} (hb : 0 ≤ B) (hz : ∀ j, |u j - v j| ≤ B)
    (i : I) : |(A *ᵥ u) i - (A *ᵥ v) i| ≤ weight A * B := by
  rw [← Pi.sub_apply,← mulVec_sub]
  exact mv_bound _ hb hz i

theorem balance (xp : ∀ i, 0 < x i) (sx : ∑ i, x i = 1) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (z : I → ℝ) (B : ℝ), 0 ≤ B → x ⬝ᵥ z = 0 →
      (∀ i, -B ≤ z i) → ∀ i, |z i| ≤ K*B := by
  let t := ∑ i, (x i)⁻¹
  have tp : 0 ≤ t := sum_nonneg fun i _ => (inv_pos.mpr (xp i)).le
  refine ⟨1+t,by linarith,fun z B hp eq lo i => ?_⟩
  have l := single_le_sum (s:=univ) (f:=fun i => x i * (z i+B))
    (fun i _ => mul_nonneg (xp i).le (by linarith [lo i])) (mem_univ i)
  unfold dotProduct at eq
  simp only [mul_add,sum_add_distrib,←sum_mul,sx,eq] at l
  have h : z i ≤ (x i)⁻¹*B := by
    rw [le_inv_mul_iff₀ (xp i)]
    linarith [mul_nonneg (xp i).le hp]
  have hi : (x i)⁻¹ ≤ t := single_le_sum (fun j _ => (inv_pos.mpr (xp j)).le) (mem_univ i)
  exact abs_le.mpr ⟨by nlinarith [lo i],by nlinarith⟩

theorem Law.transverse (H : Law A L x y s) :
    ∃ K : ℝ, 0 < K ∧ ∀ (z : I → ℝ) (B : ℝ), 0 ≤ B → (∀ i, |(A *ᵥ z) i| ≤ B) →
      ∀ i, |z i - (∑ j, z j)*y i| ≤ K*B := by
  let U := A + Matrix.of (fun (_ _ : I) => (1:ℝ))
  have e (z : I → ℝ) : U *ᵥ z = A *ᵥ z + fun _ => ∑ j, z j := by
    unfold U;rw [add_mulVec];congr 1;ext i;simp [mulVec,dotProduct]
  have zero (z : I → ℝ) (h : U *ᵥ z = 0) : z = 0 := by
    rw [e] at h
    have g := congrArg (fun v => x ⬝ᵥ v) h
    simp only [dotProduct_add,dotProduct_mulVec,H.left,zero_dotProduct,zero_add,dotProduct_zero] at g
    simp only [dotProduct,←sum_mul,H.sx,one_mul] at g
    rw [g,show (fun _ : I => (0:ℝ)) = 0 from rfl,add_zero] at h
    obtain ⟨a,rfl⟩ := H.ru z h
    simp only [Pi.smul_apply,smul_eq_mul,←mul_sum,H.sy,mul_one] at g
    rw [g,zero_smul]
  have unit : IsUnit U := mulVec_injective_iff_isUnit.mp
    fun z w h => sub_eq_zero.mp (zero (z-w) (by rw [mulVec_sub,h,sub_self]))
  refine ⟨weight U⁻¹,weight_pos _,fun z B hp hz i => ?_⟩
  have q : U *ᵥ (z - (∑ j, z j) • y) = A *ᵥ z := by
    rw [e,mulVec_sub,mulVec_smul,H.right]
    simp [sum_sub_distrib,←mul_sum,H.sy];rfl
  have f := mv_bound (z:=A *ᵥ z) U⁻¹ hp hz i
  rw [← q,mulVec_mulVec,Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp unit),
    one_mulVec] at f
  exact f


end Graviterra.Cost
