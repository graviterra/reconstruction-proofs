module
public import TetraStereo.LawUnique
public import TetraStereo.ConstructionLower
/-! Graviterra · Automatic simplicity in a small reward window. -/
open Finset Matrix Graviterra.Laws Graviterra.Absorption
open scoped Classical
@[expose] public noncomputable section
namespace Graviterra.Construction
variable {n : ℕ} {α H : ℝ} {B : Table n}

theorem pair_pos (x y : Index n → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) :
    pair (extQ (coarse 0)) (pack 0 x) (pack 0 y) ≠ 0 := by
  rw [pair_ext]
  apply ne_of_gt
  refine sum_pos (fun i _ => mul_pos (aggregate_pos 0 hx i) ?_) univ_nonempty
  refine sum_pos' (fun j _ => mul_nonneg ?_ (aggregate_pos 0 hy j).le) ⟨0,mem_univ _,?_⟩
  · unfold coarse;split <;> simp
  · simpa [coarse] using aggregate_pos 0 hy 0

theorem duplicate {x y : Index n → ℝ} (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hd : (minpoly ℚ α).natDegree = n+1)
    (hr : whole α B (physical 0) y) (hl : whole α (tr B) (physical 0) x)
    (hz : transform 0 B none none = 0) : ∀ i, B i none = B i (some 0) := by
  let D := transform 0 B
  let Q := coarse (0:Fin (n+1))
  have left := (physical_whole 0 _).mpr hl
  rw [← transform_tr] at left
  have right := (physical_whole 0 _).mpr hr
  have hi := full (Q:=Q) (D:=tr D) (by simpa using hd : (minpoly ℚ α).natDegree = Fintype.card (Fin (n+1)))
    left (by rw [show tr Q = Q from coarse_trans _];exact right) (pair_pos _ _ hy hx)
  have eq := left none
  rw [lin_ext] at eq
  simp [linQ,Fintype.sum_option,tr,hz,augment] at eq
  have e := Fintype.linearIndependent_iff.mp hi (fun i => D (some i) none)
    (by simpa [agg,D,Algebra.smul_def] using eq)
  have t : ∀ i, D i none = 0 := by rintro (_|i); exact hz;exact e i
  have h := t none
  have g := t (some 0)
  simp [D,transform,pull] at h g
  rintro (_|i)
  · linarith
  by_cases he : i = 0
  · rw [he];linarith
  simpa [D,transform,pull,he,sub_eq_zero] using t (some i)

theorem small_gap (hn : 1 ≤ n) (W : Mat n ℝ) (hw : Legal (mask n ℝ) W)
    (h : ∀ i j, |W i j| ≤ H) : |((mask n ℝ)⁻¹ * W).trace| ≤ (3*n-1)*H := by
  rw [mask_trace W hw]
  have e : W 0 0 + ∑ i : Fin n, (W i.succ 0 - W 0 0 + W 0 i.succ) =
      -((n:ℝ)-1)*W 0 0 + ∑ i : Fin n, (W i.succ 0 + W 0 i.succ) := by
    simp [sum_add_distrib,sum_sub_distrib]
    ring
  rw [e]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_neg,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hn : (1:ℝ) ≤ n))]
  have hu : |∑ i : Fin n, (W i.succ 0 + W 0 i.succ)| ≤ n*(H+H) := by
    apply (abs_sum_le_sum_abs _ _).trans
    simpa [mul_add] using sum_le_sum (s:=univ) (fun (i : Fin n) _ =>
      (abs_add_le _ _).trans (add_le_add (h i.succ 0) (h 0 i.succ)))
  linarith [mul_le_mul_of_nonneg_left (h 0 0) (sub_nonneg.mpr (by exact_mod_cast hn : (1:ℝ) ≤ n))]

theorem reduced_block {y : Index n → ℝ} (hr : whole α B (physical 0) y)
    (hdup : ∀ i, B i none = B i (some 0)) :
    cast (Matrix.of fun i j => B (some i) (some j)) *ᵥ agg (pack 0 y) =
      α • (mask n ℝ *ᵥ agg (pack 0 y)) := by
  ext i
  have E := hr (some i)
  simp only [linQ,Fintype.sum_option,hdup,physical,plain,Option.getD] at E
  simp only [mulVec,dotProduct,cast,agg,pack,mul_add,mul_ite,mul_zero,
    sum_add_distrib,sum_ite_eq',mem_univ,↓reduceIte,Pi.smul_apply,smul_eq_mul]
  rw [← cast_mask]
  simpa [cast,mask,coarse,mul_add,add_comm] using E


/-- In degree n+1 the coefficient 3n−1 suffices (the note uses 4n−1). -/
theorem automatic {x y : Index n → ℝ} (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hn : 1 ≤ n) (hd : (minpoly ℚ α).natDegree = n+1)
    (hz : ∀ j, j ≠ 0 → B (some j) (some j) = 0)
    (hr : whole α B (physical 0) y) (hl : whole α (tr B) (physical 0) x)
    (hw : ∀ i j, |(B i j:ℝ) - α * (physical 0 i j:ℝ)| ≤ H)
    (hsmall : (3*n-1)*H < |gap n α|) :
    transform 0 B none none ≠ 0 ∧ Single α B (physical 0) y := by
  suffices hc : transform 0 B none none ≠ 0 by
    refine ⟨hc,(single_pack 0 _).mp (simple (by simpa using hd)
      ((physical_whole 0 _).mpr hr) ?_ (pair_pos _ _ hx hy) hc)⟩
    rw [coarse_trans,transform_tr,physical_whole]
    exact hl
  intro h0
  have hu := reduced_block hr (duplicate hx hy hd hr hl h0)
  let C : Mat n ℚ := Matrix.of fun i j => B (some i) (some j)
  let W := cast C - α • mask n ℝ
  have hW : Legal (mask n ℝ) W := by
    intro i j hj
    obtain ⟨rfl,hi⟩ := (mask_zero_iff _ _).mp hj
    simp [W,C,cast,hj,hz _ hi]
  have hv : agg (pack 0 y) ≠ 0 := by
    intro he
    exact (aggregate_pos 0 hy 0).ne' (congrFun he 0)
  have ht : ((mask n ℝ)⁻¹ * W).trace = gap n α := by
    simpa only [inv_cast,cast_mask,W] using gap_eq (mask n ℚ) C unit_mask α hd hv
      (by rw [cast_mask];exact hu)
  apply hsmall.not_ge
  rw [← ht]
  apply small_gap hn W hW
  intro i j
  dsimp only [W]
  rw [← cast_mask]
  exact hw (some i) (some j)

end Graviterra.Construction

