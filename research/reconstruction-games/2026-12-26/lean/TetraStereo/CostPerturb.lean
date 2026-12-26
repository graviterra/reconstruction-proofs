module
public import TetraStereo.CostLine
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Graviterra · First-order corrections for both stationary laws

Michael J Reale, Ph.D. and ChatGPT Astra (AI).
-/
@[expose] public noncomputable section
open Finset Matrix Filter Topology
open scoped Classical

namespace Graviterra.Cost
variable {I : Type} [Fintype I]

def Dual (G : ℝ → Matrix I I ℝ) (h : ℕ) (c : ℝ) : Prop :=
  ∀ a : ℝ, 0 < a → a < c → ∀ᶠ δ in 𝓝[>] (0:ℝ),
    ∃ x : I → ℝ, (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = a ∧
      ∀ j, (x ᵥ* G δ) j ≤ δ^h

def Primal (G : ℝ → Matrix I I ℝ) (h : ℕ) (c : ℝ) : Prop :=
  ∀ m a : ℝ, 0 < m → m*c < a → ∀ᶠ δ in 𝓝[>] (0:ℝ),
    ∃ z : I → ℕ, (∀ i, m ≤ (G δ *ᵥ (fun j => (z j:ℝ))) i) ∧
      δ^h * (∑ j, (z j:ℝ)) ≤ a

structure Law (A L : Matrix I I ℝ) (x y : I → ℝ) (s : ℝ) : Prop where
  xp : ∀ i, 0 < x i
  yp : ∀ i, 0 < y i
  sx : ∑ i, x i = 1
  sy : ∑ i, y i = 1
  left : x ᵥ* A = 0
  right : A *ᵥ y = 0
  lu : ∀ z, z ᵥ* A = 0 → ∃ c : ℝ, z = c • x
  ru : ∀ z, A *ᵥ z = 0 → ∃ c : ℝ, z = c • y
  mean : x ⬝ᵥ (L *ᵥ y) = s

variable {A L : Matrix I I ℝ} {x y : I → ℝ} {s : ℝ}

theorem Law.flip (H : Law A L x y s) : Law Aᵀ Lᵀ y x s where
  xp := H.yp
  yp := H.xp
  sx := H.sy
  sy := H.sx
  left := by rw [vecMul_transpose,H.right]
  right := by rw [mulVec_transpose,H.left]
  lu := by simpa only [vecMul_transpose] using H.ru
  ru := by simpa only [mulVec_transpose] using H.lu
  mean := by rw [mulVec_transpose,dotProduct_comm,← dotProduct_mulVec,H.mean]

/-- The first-order error of an equalizer can be flattened to its weighted mean. -/
theorem Law.solve (H : Law A L x y s) :
    ∃ w : I → ℝ, (∑ i, w i) = 0 ∧ ∀ i, (A *ᵥ w) i + (L *ᵥ y) i = s := by
  let C := A + Matrix.of (fun (_ _ : I) => (1:ℝ))
  have Cx (z : I → ℝ) : C *ᵥ z = A *ᵥ z + fun _ => ∑ j, z j := by
    rw [show C = _ from rfl,add_mulVec]
    congr 1
    ext i
    simp [mulVec,dotProduct]
  have proj (z : I → ℝ) : x ⬝ᵥ (C *ᵥ z) = ∑ j, z j := by
    rw [Cx,dotProduct_add,dotProduct_mulVec,H.left,zero_dotProduct,zero_add]
    simp [dotProduct,← sum_mul,H.sx]
  have uniq (z : I → ℝ) (h : C *ᵥ z = 0) : z = 0 := by
    have hz : ∑ i, z i = 0 := by rw [←proj,h,dotProduct_zero]
    rw [Cx,hz,show (fun _ : I => (0:ℝ)) = 0 from rfl,add_zero] at h
    obtain ⟨c,rfl⟩ := H.ru z h
    simp only [Pi.smul_apply,smul_eq_mul,← mul_sum,H.sy,mul_one] at hz
    rw [hz,zero_smul]
  have inj : Function.Injective C.mulVecLin := by
    intro z w e
    exact sub_eq_zero.mp (uniq (z-w) (by rw [mulVec_sub];exact sub_eq_zero.mpr e))
  obtain ⟨w,hw⟩ := LinearMap.surjective_of_injective inj ((fun _ => s) - (L *ᵥ y))
  change C *ᵥ w = _ at hw
  have zero : ∑ i, w i = 0 := by
    rw [← proj,hw,dotProduct_sub,H.mean]
    simp [dotProduct,← sum_mul,H.sx]
  rw [Cx,zero,show (fun _ : I => (0:ℝ)) = 0 from rfl,add_zero] at hw
  exact ⟨w,zero,fun i => by rw [hw,Pi.sub_apply,sub_add_cancel]⟩

theorem Law.shift (H : Law A L x y s) :
    ∃ w : I → ℝ, (∑ i, w i) = 0 ∧ ∀ δ : ℝ, ∀ i,
      ((A+δ • L) *ᵥ (y+δ • w)) i = δ * (s+δ*(L *ᵥ w) i) := by
  obtain ⟨w,hw,f⟩ := H.solve
  refine ⟨w,hw,fun δ i => ?_⟩
  simp only [add_mulVec,mulVec_add,mulVec_smul,smul_mulVec,H.right,
    Pi.add_apply, Pi.smul_apply,Pi.zero_apply,smul_eq_mul]
  rw [← f i]
  ring

theorem Law.dual (H : Law A L x y s) (hs : 0 < s) :
    Dual (fun δ => A+δ • L) 1 s⁻¹ := by
  obtain ⟨w,hw,h⟩ := H.flip.shift
  intro a ha ha'
  have tδ : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have bound (i) : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 ≤ x i + δ*w i ∧
      a * (s + δ * (Lᵀ *ᵥ w) i) ≤ 1 := by
    have hx := H.xp i
    have ha₁ : a*s < 1 := (lt_div_iff₀ hs).mp (by rwa [one_div])
    have f : Tendsto (fun δ : ℝ => x i + δ*w i) (𝓝[>] 0) (𝓝 (x i)) := by
      simpa using (tδ.mul_const (w i)).const_add (x i)
    have g : Tendsto (fun δ : ℝ => a * (s + δ*(Lᵀ *ᵥ w) i)) (𝓝[>] 0) (𝓝 (a*s)) := by
      simpa using ((tδ.mul_const ((Lᵀ *ᵥ w) i)).const_add s).const_mul a
    exact ((f.eventually (lt_mem_nhds hx)).and (g.eventually (gt_mem_nhds ha₁))).mono
      fun _ p => ⟨p.1.le,p.2.le⟩
  filter_upwards [eventually_all.mpr bound,self_mem_nhdsWithin] with δ hb hd
  refine ⟨a • (x + δ • w),fun i => mul_nonneg ha.le (hb i).1,?_,fun j => ?_⟩
  · simp [sum_add_distrib,← mul_sum,H.sx,hw]
  · rw [smul_vecMul,← mulVec_transpose,transpose_add,transpose_smul,Pi.smul_apply,smul_eq_mul,h,
      pow_one,mul_left_comm]
    exact mul_le_of_le_one_right (le_of_lt hd) (hb j).2

end Graviterra.Cost
