module
public import TetraStereo.ConstructionTrace
public import TetraStereo.ConstructionUpper

/-! Graviterra • near-immediate absorption forces inverse-linear payoffs. -/
open Matrix Polynomial Filter Topology Set
namespace Graviterra.Construction
@[expose] public noncomputable section
variable {n : ℕ}

def Rapid (x : Vec n ℝ) (η : ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ (0 < ∑ i, x i) ∧ ∀ i : Fin n, x i.succ ≤ η * ∑ j, x j

theorem eligible_rapid {x : Vec n ℝ} {η : ℝ} (hx : Eligible x η) : Rapid x η :=
  ⟨fun i => (hx.1 i).le,Finset.sum_pos (fun i _ => hx.1 i) Finset.univ_nonempty,
   fun i => (hx.2 i).le⟩

theorem boundary_bound (v x : Vec n ℝ) {η H : ℝ} (hη : n * η ≤ 1/2)
    (hx : Rapid x η) (hH : 0 ≤ H) (hv : ∀ i, |v i| ≤ H)
    (h : ∑ i, v i*x i = 0) : |v 0| ≤ 2 * n * η * H := by
  let S := ∑ i, x i
  have hs : 0 < S := hx.2.1
  have htail : ∑ i : Fin n, x i.succ ≤ n*η*S := by
    calc
      _ ≤ ∑ _i : Fin n, η*S := Finset.sum_le_sum (fun i _ => hx.2.2 i)
      _ = _ := by simp [mul_assoc]
  have hx₀ : S ≤ 2*x 0 := by
    have ht : n*η*S ≤ (1/2)*S := mul_le_mul_of_nonneg_right hη hs.le
    have he : S = x 0 + ∑ i : Fin n, x i.succ := Fin.sum_univ_succ _
    linarith
  rw [Fin.sum_univ_succ] at h
  have hv₀ : |v 0| *x 0 ≤ H*(n*η*S) := by
    calc
      _ = |v 0*x 0| := by rw [abs_mul,abs_of_nonneg (hx.1 _)]
      _ = |∑ i : Fin n, v i.succ*x i.succ| := by rw [eq_neg_of_add_eq_zero_left h,abs_neg]
      _ ≤ ∑ i : Fin n, |v i.succ*x i.succ| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, H*x i.succ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul,abs_of_nonneg (hx.1 _)]
        exact mul_le_mul_of_nonneg_right (hv _) (hx.1 _)
      _ ≤ _ := by rw [← Finset.mul_sum];exact mul_le_mul_of_nonneg_left htail hH
  apply le_of_mul_le_mul_right _ hs
  linarith [mul_le_mul_of_nonneg_left hx₀ (abs_nonneg (v 0))]

theorem boundary_gap (W : Mat n ℝ) {A : ℝ}
    (hw : Legal (mask n ℝ) W)
    (hl : ∀ i, |W 0 i| ≤ A) (hr : ∀ i, |W i 0| ≤ A) :
    |((mask n ℝ)⁻¹ * W).trace| ≤ (1 + 3*n)*A := by
  rw [mask_trace W hw]
  refine (abs_add_le _ _).trans ?_
  have ht : |∑ i : Fin n, (W i.succ 0 - W 0 0 + W 0 i.succ)| ≤ n*(3*A) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _i : Fin n, 3*A := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact (abs_add_le _ _).trans (by
          linarith [abs_sub (W i.succ 0) (W 0 0),hr i.succ,hl 0,hl i.succ])
      _ = _ := by simp
  linarith [hl 0]

theorem lower (α : ℝ) (hd : (minpoly ℚ α).natDegree = n+1)
    (hn : 1 ≤ n) (η : ℝ) (hp : 0 < η) (hη : n * η ≤ 1/2)
    (B : Mat n ℚ) (x y : Vec n ℝ) (hb : Legal (mask n ℚ) B)
    (hx : Rapid x η) (hy : Rapid y η)
    (hr : cast B *ᵥ y = α • (mask n ℝ *ᵥ y))
    (hl : x ᵥ* cast B = α • (x ᵥ* mask n ℝ))
    (H : ℝ) (hH : ∀ i j, |cast B i j - α * mask n ℝ i j| ≤ H) :
    (|gap n α| / ((1+3*n)*(2*n))) / η ≤ H := by
  let W := cast B - α • mask n ℝ
  have hw : Legal (mask n ℝ) W := by
    intro i j hj
    have hi := hb i j ((mask_zero_iff _ _).mpr ((mask_zero_iff _ _).mp hj))
    simp [W,hj,cast,hi]
  have hv : y ≠ 0 := by
    intro hz
    have hy' := hy.2.1
    simp [hz] at hy'
  have ht : ((mask n ℝ)⁻¹ * W).trace = gap n α := by
    simpa only [inv_cast,cast_mask,W] using gap_eq (mask n ℚ) B unit_mask α hd hv
      (by rw [cast_mask];exact hr)
  have hHY : 0 ≤ H := (abs_nonneg _).trans (hH 0 0)
  have hw₁ : ∀ i, |W 0 i| ≤ 2*n*η*H := by
    intro i
    refine boundary_bound (Wᵀ i) x hη hx hHY (fun k => hH k i) ?_
    have hz : x ᵥ* W = 0 := by rw [show W = _ from rfl,Matrix.vecMul_sub,
      Matrix.vecMul_smul,hl,sub_self]
    simpa only [Matrix.vecMul,dotProduct,Matrix.transpose_apply,Pi.zero_apply,mul_comm]
      using congrFun hz i
  have hw₂ : ∀ i, |W i 0| ≤ 2*n*η*H := by
    intro i
    refine boundary_bound (W i) y hη hy hHY (fun k => hH i k) ?_
    have hz : W *ᵥ y = 0 := by rw [show W = _ from rfl,Matrix.sub_mulVec,
      Matrix.smul_mulVec,hr,sub_self]
    exact congrFun hz i
  have h := boundary_gap W hw hw₁ hw₂
  rw [ht] at h
  rw [div_le_iff₀ hp,div_le_iff₀ (by positivity)]
  linarith


/-- The sharp order for the diagonal-exception mask. Necessity even allows zero
    coordinates. Sufficiency requires strict positivity on every coordinate. -/
theorem fixed_size_rate (α : ℝ) (ha : Irrational α) (hn : 2 ≤ n)
    (hd : (minpoly ℚ α).natDegree = n+1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ η in 𝓝[>] (0:ℝ),
      (∃ (B : Mat n ℚ) (x y : Vec n ℝ),
        Legal (mask n ℚ) B ∧ Eligible x η ∧ Eligible y η ∧
        cast B *ᵥ y = α • (mask n ℝ *ᵥ y) ∧ x ᵥ* cast B = α • (x ᵥ* mask n ℝ) ∧
        ∀ i j, |cast B i j - α * mask n ℝ i j| < C / η) ∧
      (∀ (B : Mat n ℚ) (x y : Vec n ℝ), Legal (mask n ℚ) B → Rapid x η → Rapid y η →
        cast B *ᵥ y = α • (mask n ℝ *ᵥ y) → x ᵥ* cast B = α • (x ᵥ* mask n ℝ) →
        ∀ H : ℝ, (∀ i j, |cast B i j - α * mask n ℝ i j| ≤ H) → c / η ≤ H) := by
  have hi : IsIntegral ℚ α := by
    by_contra h
    rw [minpoly.eq_zero h,natDegree_zero] at hd
    omega
  obtain ⟨C,hC,hA⟩ := upper α hn ha _ (minpoly.monic hi) hd
    (minpoly.irreducible hi).separable (minpoly.aeval ℚ α)
  have hn' : 0 < n := by omega
  have hg : 0 < |gap n α| := abs_pos.mpr (gap_ne α ha)
  refine ⟨|gap n α| / ((1+3*n)*(2*n)),C,by positivity,hC,?_⟩
  have h₁ : ∀ᶠ e in 𝓝 (0:ℝ), (n:ℝ) * e < 1/2 :=
    (continuousAt_const.mul continuousAt_id).eventually_lt continuousAt_const (by norm_num)
  filter_upwards [hA,self_mem_nhdsWithin,h₁.filter_mono nhdsWithin_le_nhds] with η h hp hη
  exact ⟨h,lower α hd hn' η hp hη.le⟩


def maskWeight (Q : Mat n ℚ) : ℝ := ∑ i, ∑ j, |cast Q⁻¹ i j|

theorem all_weights (n : ℕ) : ∃ L : ℝ, 0 < L ∧ ∀ Q : Mat n ℚ,
    (∀ i j, Q i j = 0 ∨ Q i j = 1) → maskWeight Q ≤ L := by
  let f := fun Q : Mat n Bool => maskWeight (Matrix.of fun i j => if Q i j then 1 else 0)
  obtain ⟨L,hL⟩ := (Set.finite_range f).bddAbove
  refine ⟨max 1 L,by positivity,fun Q he => le_trans (hL ?_) (le_max_right _ _)⟩
  refine ⟨Matrix.of fun i j => decide (Q i j = 1),?_⟩
  unfold f
  congr 1
  ext i j
  rcases he i j with h|h <;> simp [h]

theorem arbitrary_mask_lower (α : ℝ) (ha : Irrational α)
    (hd : (minpoly ℚ α).natDegree = n+1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (Q B : Mat n ℚ) (y : Vec n ℝ),
      IsUnit Q → (∀ i j, Q i j = 0 ∨ Q i j = 1) → y ≠ 0 →
      cast B *ᵥ y = α • (cast Q *ᵥ y) →
      ∀ H : ℝ, (∀ i j, |cast B i j - α * cast Q i j| ≤ H) → c ≤ H := by
  have hg : 0 < |gap n α| := abs_pos.mpr (gap_ne α ha)
  obtain ⟨L,hL,hQ⟩ := all_weights n
  refine ⟨|gap n α| / L,by positivity,fun Q B y hq he hy hv H hH => ?_⟩
  have hp : 0 ≤ H := (abs_nonneg _).trans (hH 0 0)
  let W := cast B - α • cast Q
  rw [div_le_iff₀ hL,← gap_eq Q B hq α hd hy hv,mul_comm H L]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hQ Q he) hp)
  simp only [maskWeight,Finset.sum_mul,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hH j i) (abs_nonneg _)

