module
public import TetraStereo.CostPerturb

/-! # Graviterra · Positive integer solutions at the first-order cost

Michael J Reale, Ph.D. and ChatGPT Astra (AI).
-/
@[expose] public noncomputable section
open Finset Matrix Filter Topology
open scoped Classical

namespace Graviterra.Cost
open Transfer
variable {I : Type} [Fintype I]
variable {A L : Matrix I I ℝ} {x y : I → ℝ} {s : ℝ}

def weight (A : Matrix I I ℝ) := size (fun i j => A i j)
theorem weight_pos (A : Matrix I I ℝ) : 0 < weight A := zero_lt_one.trans_le (size_one _)

theorem fit {z v : I → ℝ} {e : ℝ} (he : 0 ≤ e) (h : ∀ i, |v i-z i| ≤ e)
    (i : I) (δ : ℝ) (hd : 0 ≤ δ) (hu : δ ≤ 1) :
    ((A+δ • L) *ᵥ v) i ≤ ((A+δ • L) *ᵥ z) i + (weight A + weight L)*e := by
  have piece (B : Matrix I I ℝ) : (B *ᵥ v) i - (B *ᵥ z) i ≤ weight B * e := by
    rw [← Pi.sub_apply,←mulVec_sub]
    have t := growth (fun i j => B i j) (v-z) zero_le_one he (fun j => by rw [mul_one];exact h j) i
    rw [mul_one] at t
    exact (le_abs_self _).trans t
  have h' := (mul_le_mul_of_nonneg_left (piece L) hd).trans
    (mul_le_of_le_one_left (mul_nonneg (weight_pos L).le he) hu)
  simp only [add_mulVec,smul_mulVec,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  linarith [piece A]

theorem integer_fit {δ a m e : ℝ} (hd : 0 < δ) (hu : δ ≤ 1) (he : 0 < e)
    (v : I → ℝ) (z : I → ℤ) (hz : ∀ i, |v i-z i| ≤ e) (hp : ∀ i, e ≤ v i)
    (hs : δ*((∑ i, v i)+Fintype.card I*e) ≤ a)
    (win : ∀ i, m+(weight A+weight L)*e ≤ ((A+δ • L) *ᵥ v) i) :
    ∃ u : I → ℕ, (∀ i, m ≤ ((A+δ • L) *ᵥ (fun j => (u j:ℝ))) i) ∧
      δ * (∑ j, (u j:ℝ)) ≤ a := by
  have nn (i) : 0 ≤ z i := by
    have : 0 ≤ (z i:ℝ) := by linarith [hp i,(abs_le.mp (hz i)).2]
    exact_mod_cast this
  have eq (i) : ((z i).toNat:ℝ) = z i := by rw [← Int.cast_natCast,Int.toNat_of_nonneg (nn i)]
  refine ⟨fun i => (z i).toNat,?_⟩
  simp only [eq]
  constructor
  · intro i
    exact le_of_add_le_add_right <| (win i).trans (fit he.le hz i δ hd.le hu)
  · apply le_trans _ hs
    refine mul_le_mul_of_nonneg_left ?_ hd.le
    have hsum := sum_le_sum (s := univ) (f := fun i => (z i:ℝ)) (g := fun i => v i + e)
      fun i _ => by linarith [(abs_le.mp (hz i)).1]
    simpa [sum_add_distrib] using hsum

theorem small_scale {b a : ℝ} (h : b < a) (v : ℝ) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), b + δ*v ≤ a := by
  have tδ : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have t : Tendsto (fun δ => b + δ*v) (𝓝[>] (0:ℝ)) (𝓝 b) := by
    simpa using (tδ.mul_const v).const_add b
  exact (t.eventually (gt_mem_nhds h)).mono fun _ g => g.le

theorem Law.primal (H : Law A L x y s) (hs : 0 < s) (hy : Dense y) :
    Primal (fun δ => A+δ • L) 1 s⁻¹ := by
  intro m a hm hm'
  obtain ⟨b,hb,hba⟩ := exists_between hm'
  have hb' : m < b*s := (div_lt_iff₀ hs).mp (by rwa [div_eq_mul_inv])
  have hbp := pos_of_mul_pos_left (hm.trans hb') hs.le
  obtain ⟨w,hw,f⟩ := H.shift
  let E := weight A + weight L
  have hE : 0 < E := add_pos (weight_pos A) (weight_pos L)
  let e := (b*s-m)/2/E
  have he : 0 < e := div_pos (half_pos (sub_pos.mpr hb')) hE
  have he' : m+(weight A+weight L)*e < b*s := by
    change m+E*e < _
    unfold e
    rw [mul_div_cancel₀ _ hE.ne']
    linarith
  obtain ⟨C,hC,dense⟩ := hy e he
  have mass := small_scale hba (C + Fintype.card I * e)
  have pos (i : I) := small_scale (mul_pos hbp (H.yp i)) (e+C*y i-b*w i)
  have ok (i : I) := small_scale he' (C*|(L *ᵥ y) i| - b*(L *ᵥ w) i)
  filter_upwards [mass,eventually_all.mpr pos,eventually_all.mpr ok,self_mem_nhdsWithin,
    Ioo_mem_nhdsGT (show (0:ℝ) < 1 from one_pos)] with δ hmass hpos hok hδ hδ'
  have hd : 0 < δ := hδ
  let v := (b/δ) • (y+δ • w)
  obtain ⟨t,z,ht,hz⟩ := dense v
  rw [pow_one]
  refine integer_fit (A:=A) (L:=L) hd hδ'.2.le he (v+t • y) z hz ?_ ?_ ?_
  · intro i
    simp only [v,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    have hlow := mul_le_mul_of_nonneg_right (abs_le.mp ht).1 (H.yp i).le
    field_simp
    linarith [mul_le_mul_of_nonneg_right hlow hd.le,hpos i]
  · simp only [v,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,← mul_sum,H.sy,hw,
      mul_zero,add_zero,mul_one]
    rw [mul_add,mul_add,mul_div_cancel₀ _ hd.ne']
    linarith [mul_le_mul_of_nonneg_left (abs_le.mp ht).2 hd.le]
  · intro i
    have sub : -(C*|(L *ᵥ y) i|) ≤ t*(L *ᵥ y) i :=
      (abs_le.mp ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_right ht (abs_nonneg _)))).1
    unfold v
    rw [mulVec_add,mulVec_smul,mulVec_smul,show ((A+δ • L) *ᵥ y) = _ from add_mulVec _ _ _,H.right,zero_add,
      smul_mulVec,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,Pi.smul_apply,f]
    simp only [smul_eq_mul]
    rw [← mul_assoc,div_mul_cancel₀ _ hd.ne']
    linarith [mul_le_mul_of_nonneg_left sub hd.le,hok i]

end Graviterra.Cost
