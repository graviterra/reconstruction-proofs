module
public import TetraStereo.ConstructionMask
/-!
Graviterra • degree three forces inverse-linear rewards for *every* binary mask.
The proof avoids reindexing by recovering individual rows of the inverse.
-/
open Matrix Polynomial
namespace Graviterra.Construction
@[expose] public noncomputable section
variable {n : ℕ}

def Binary (Q : Mat n ℚ) := ∀ i j, Q i j = 0 ∨ Q i j = 1

def Fast (Q : Mat n ℚ) (x : Vec n ℝ) (η : ℝ) : Prop :=
  (∀ i, 0 < x i) ∧ (∑ i, x i) = 1 ∧ (∀ i j, Q i j = 0 → x i ≤ η)

def SingleLoop (Q : Mat n ℚ) := ∀ i j k, Q i j = 0 → Q i k = 0 → j = k

theorem fast_row {Q : Mat n ℚ} (hq : Binary Q) {x : Vec n ℝ} {η : ℝ}
    (hη : (n+1:ℝ)*η < 1) (hx : Fast Q x η) :
    ∃ a, (∀ j, Q a j = 1) ∧ η < x a := by
  have hs : ∃ a, η < x a := by
    by_contra! hh
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hh i)
    simp [hx.2.1,not_le.mpr hη] at h
  obtain ⟨a,ha⟩ := hs
  refine ⟨a,fun j => (hq a j).resolve_left (fun h => ?_),ha⟩
  exact (not_lt.mpr (hx.2.2 a j h)) ha

theorem fast_cross {Q : Mat n ℚ} (hq : Binary Q) {x y : Vec n ℝ} {η : ℝ}
    (hη : (n+1:ℝ)*η < 1) (hx : Fast Q x η) (hy : Fast Qᵀ y η) :
    x ⬝ᵥ (cast Q *ᵥ y) ≠ 0 := by
  obtain ⟨a,ha,_⟩ := fast_row hq hη hx
  have h₁ (i) : 0 ≤ (cast Q *ᵥ y) i := by
    rw [Matrix.mulVec,dotProduct]
    refine Finset.sum_nonneg fun j _ => mul_nonneg ?_ (hy.1 j).le
    rcases hq i j with h | h <;> simp [cast,h]
  have h₂ : (cast Q *ᵥ y) a = 1 := by simp [Matrix.mulVec,dotProduct,cast,ha,hy.2.1]
  exact ne_of_gt (Finset.sum_pos' (fun i _ => mul_nonneg (hx.1 i).le (h₁ i))
    ⟨a,Finset.mem_univ a,mul_pos (hx.1 a) (by rw [h₂];exact zero_lt_one)⟩)

theorem distinct_rows {Q : Mat n ℚ} (hu : IsUnit Q) {i j} (h : ∀ k, Q i k = Q j k) :
    i = j := by
  have hh : Pi.single i (1:ℚ) ᵥ* Q = Pi.single j (1:ℚ) ᵥ* Q := by
    rw [Matrix.single_vecMul,Matrix.single_vecMul,one_smul,one_smul]
    exact funext h
  have he := Matrix.vecMul_injective_iff_isUnit.mpr hu hh
  by_contra hne
  have := congrFun he i
  simp [hne] at this

theorem concentrated {Q : Mat n ℚ} (hq : Binary Q) (hu : IsUnit Q)
    {x : Vec n ℝ} {η : ℝ} (hx : Fast Q x η) {a} (ha : ∀ j, Q a j = 1)
    (ηp : 0 ≤ η) {H : ℝ} (hp : 0 ≤ H) (v : Vec n ℝ)
    (hv : ∀ i, |v i| ≤ H) (hz : ∑ i, x i*v i = 0) :
    |v a| ≤ (n+1:ℝ)*(2*η*H) := by
  have he : ∑ i, x i * (v a - v i) = v a := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,hx.2.1,one_mul,hz,sub_zero]
  calc
    _ = |∑ i, x i * (v a - v i)| := congrArg abs he.symm
    _ ≤ ∑ i, |x i * (v a - v i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin (n+1), 2*η*H := by
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hi : i = a
      · simp [hi]; positivity
      have hu' : x i ≤ η := by
        by_contra! hg
        exact hi (distinct_rows hu (fun j => (ha j).symm ▸
          (hq i j).resolve_left (fun h => (not_lt.mpr (hx.2.2 i j h)) hg)))
      rw [abs_mul,abs_of_pos (hx.1 i)]
      calc
        _ ≤ η * (2*H) := mul_le_mul hu' (by linarith [abs_sub (v a) (v i),hv a,hv i])
          (abs_nonneg _) ηp
        _ = _ := by ring
    _ = _ := by simp


theorem inverse_support {Q : Mat n ℚ} (hu : IsUnit Q) (hq : Binary Q) (hS : SingleLoop Q)
    {a} (ha : ∀ j, Q a j = 1) {k i} (hk : Q k i = 0) (j) (hj : j ≠ a)
    (hr : Q j i ≠ 0) : Q⁻¹ i j = 0 := by
  have he : (Pi.single a (1:ℚ) - Pi.single k (1:ℚ)) ᵥ* Q = Pi.single i 1 := by
    rw [Matrix.sub_vecMul,Matrix.single_vecMul,Matrix.single_vecMul,one_smul,one_smul]
    funext l
    change Q a l - Q k l = _
    by_cases hl : l = i
    · simp [hl,ha,hk]
    · have h := (hq k l).resolve_left (fun h => hl (hS _ _ _ h hk))
      simp [h,ha,hl]
  have he' := congrArg (fun v => v ᵥ* Q⁻¹) he
  rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det Q).mp hu),
    Matrix.vecMul_one, Matrix.single_vecMul, one_smul] at he'
  have hjk : j ≠ k := by rintro rfl;exact hr hk
  change (Q⁻¹).row i j = 0
  rw [← he']
  simp [hj,hjk]

theorem cubic_single {Q B : Mat 2 ℚ} {α : ℝ} (ha : Irrational α)
    (hq : Binary Q) (hb : Legal Q B) (y : Vec 2 ℝ)
    (hr : cast B *ᵥ y = α • (cast Q *ᵥ y))
    (hi : LinearIndependent ℚ (cast Q *ᵥ y)) : SingleLoop Q := by
  intro i j k hj hk
  by_contra hne
  have h : ∃ l, Q i l = 1 := by
    by_contra! h'
    have hzero (l) := (hq i l).resolve_right (h' l)
    exact (hi.ne_zero i) (by simp [Matrix.mulVec,dotProduct,cast,hzero])
  obtain ⟨l,hl⟩ := h
  have hlj : l ≠ j := by rintro rfl; simp [hj] at hl
  have hlk : l ≠ k := by rintro rfl; simp [hk] at hl
  have hz (r) (hr : r ≠ l) : Q i r = 0 := by
    have : r = j ∨ r = k := by omega
    rcases this with rfl|rfl <;> assumption
  have he₁ : (cast Q *ᵥ y) i = y l := by
    rw [Matrix.mulVec,dotProduct,Finset.sum_eq_single l]
    · simp [cast,hl]
    · exact fun r _ hr => by simp [cast,hz r hr]
    · simp
  have he₂ : (cast B *ᵥ y) i = (B i l : ℝ) * y l := by
    rw [Matrix.mulVec,dotProduct,Finset.sum_eq_single l]
    · rfl
    · exact fun r _ hr => by simp [cast,hb _ _ (hz r hr)]
    · simp
  have heq := congrFun hr i
  rw [he₂,Pi.smul_apply,smul_eq_mul,he₁] at heq
  exact ha ⟨B i l,mul_right_cancel₀ (by rw [← he₁];exact hi.ne_zero i) heq⟩


theorem single_bound (α : ℝ) (hd : (minpoly ℚ α).natDegree = n+1)
    (Q B : Mat n ℚ) (x y : Vec n ℝ) (η H : ℝ)
    (hp : 0 < η) (hη : (n+1:ℝ)*η < 1)
    (hq : Binary Q) (hb : Legal Q B) (hS : SingleLoop Q)
    (hx : Fast Q x η) (hy : Fast Qᵀ y η)
    (hr : cast B *ᵥ y = α • (cast Q *ᵥ y))
    (hl : x ᵥ* cast B = α • (x ᵥ* cast Q))
    (hH : ∀ i j, |cast B i j - α * cast Q i j| ≤ H) :
    |gap n α| ≤ maskWeight Q * ((n+1:ℝ)*(2*η*H)) := by
  have hne := fast_cross hq hη hx hy
  have hu := full_degree_unit α hd Q B x y hr hl hne
  have htq : Binary Qᵀ := fun i j => hq j i
  have htu : IsUnit Qᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det,Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det _).mp hu
  have hhy : y ≠ 0 := by rintro rfl; simp at hne
  have hh : 0 ≤ H := (abs_nonneg _).trans (hH 0 0)
  let W := cast B - α • cast Q
  obtain ⟨a,ha,_⟩ := fast_row hq hη hx
  have hw₁ (i) : |W a i| ≤ (n+1:ℝ)*(2*η*H) := by
    refine concentrated hq hu hx ha hp.le hh (Wᵀ i) (fun k => hH k i) ?_
    have hz : x ᵥ* W = 0 := by rw [show W = _ from rfl,Matrix.vecMul_sub,
      Matrix.vecMul_smul,hl,sub_self]
    exact congrFun hz i
  have hw₂ (i) (hi : ∀ k, Q k i = 1) (j) : |W j i| ≤ (n+1:ℝ)*(2*η*H) := by
    refine concentrated htq htu hy (a := i) hi hp.le hh (W j) (fun k => hH j k) ?_
    have hz : W *ᵥ y = 0 := by rw [show W = _ from rfl,Matrix.sub_mulVec,
      Matrix.smul_mulVec,hr,sub_self]
    simpa only [Matrix.mulVec,dotProduct, Pi.zero_apply,mul_comm] using congrFun hz j
  rw [←gap_eq Q B hu α hd hhy hr]
  simp only [maskWeight,Finset.sum_mul,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  change |cast Q⁻¹ i j| * |W j i| ≤ _
  by_cases hj : j = a
  · exact mul_le_mul_of_nonneg_left (hj.symm ▸ hw₁ i) (abs_nonneg _)
  by_cases hi : ∀ k, Q k i = 1
  · exact mul_le_mul_of_nonneg_left (hw₂ i hi j) (abs_nonneg _)
  push Not at hi
  obtain ⟨k,hk⟩ := hi
  by_cases hr' : Q j i = 0
  · have hz : W j i = 0 := by simp [W,hb _ _ hr',hr',cast]
    rw [hz,abs_zero,mul_zero]
    positivity
  have hz := inverse_support hu hq hS ha ((hq k i).resolve_right hk) j hj hr'
  simp [cast,hz]

theorem cubic_lower (α : ℝ) (ha : Irrational α) (hd : (minpoly ℚ α).natDegree = 3) :
    ∃ c : ℝ, 0 < c ∧ ∀ (Q B : Mat 2 ℚ) (x y : Vec 2 ℝ) (η H : ℝ),
      0 < η → 3*η < 1 → Binary Q → Legal Q B → Fast Q x η → Fast Qᵀ y η →
      cast B *ᵥ y = α • (cast Q *ᵥ y) → x ᵥ* cast B = α • (x ᵥ* cast Q) →
      (∀ i j, |cast B i j - α * cast Q i j| ≤ H) → c / η ≤ H := by
  obtain ⟨L,hL,hQ⟩ := all_weights 2
  have hg : 0 < |gap 2 α| := abs_pos.mpr (gap_ne α ha)
  refine ⟨|gap 2 α|/(6*L),by positivity,fun Q B x y η H hp hη hq hb hx hy hr hl hH => ?_⟩
  have he : ((↑(2:ℕ):ℝ)+1)*η < 1 := by norm_num; linarith
  have hne := fast_cross hq he hx hy
  have hS := cubic_single ha hq hb y hr (full_degree_rows α hd Q B x y hr hl hne)
  have hh : 0 ≤ H := (abs_nonneg _).trans (hH 0 0)
  have h := single_bound α hd Q B x y η H hp he hq hb hS hx hy hr hl hH
  have h' := h.trans (mul_le_mul_of_nonneg_right (hQ Q hq) (by positivity))
  rw [div_le_iff₀ hp,div_le_iff₀ (by positivity)]
  norm_num at h'
  linarith

