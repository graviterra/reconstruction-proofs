module
public import TetraStereo.AsymptoticRestrict
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
@[expose] public noncomputable section
open Finset Filter Topology
open scoped Classical IntermediateField
namespace Graviterra.Capped.Peel
variable {I J : Type} [Fintype J] {P N : J → Set I}
variable {S B : Set I} {r t : ℝ} {x : J → ℝ}

open Transfer
variable {y : J → ℝ} {n M : ℕ} {i : I} {τ : ℝ}


variable {η δ C : ℝ} {A : I → J → ℝ} {b : I → ℝ}

omit [Fintype J] in
theorem NaturalPlus (hx : IntegralCounts x) (hy : IntegralCounts y) : IntegralCounts (x+y) := by
  intro j
  obtain ⟨k,ek⟩ := hx j
  obtain ⟨l,el⟩ := hy j
  exact ⟨k+l,by simp [ek,el]⟩

omit [Fintype J] in
theorem positive_of_counts (hx : IntegralCounts x) (j : J) : 0 ≤ x j := by
  obtain ⟨k,e⟩ := hx j
  rw [e];positivity

theorem eval_plus (A : I → J → ℝ) (x y : J → ℝ) (i : I) :
    evalR A (x+y) i = evalR A x i + evalR A y i := by
  simp [evalR,mul_add,sum_add_distrib]

theorem near_sum {a b c d : ℝ} (h : |a-b| ≤ c) (g : |d| ≤ C) :
    |a+d-b| ≤ c + C := by
  rw [add_sub_right_comm];exact (abs_add_le _ _).trans (add_le_add h g)

theorem scale_reverse {a b p : ℝ} (hd : 0 < δ) (h : δ ≤ η*p) (hp : 0 < p)
    (g : |a - δ⁻¹*b| * p ≤ C) :
    |δ*a-b| ≤ C*η := by
  have e : δ*a-b = |δ| *(a - δ⁻¹*b) := by
    rw [abs_of_pos hd,mul_sub,← mul_assoc δ, mul_inv_cancel₀ hd.ne',one_mul]
  rw [e,abs_mul,abs_abs,abs_of_pos hd]
  calc
    _ ≤ (η*p)*|a-δ⁻¹*b| := mul_le_mul_of_nonneg_right h (abs_nonneg _)
    _ = (|a-δ⁻¹*b| *p)*η := by ring
    _ ≤ C*η := mul_le_mul_of_nonneg_right g (le_of_mul_le_mul_right
        ((zero_mul p).le.trans (hd.le.trans h)) hp)

theorem eval_mask_scale (A : I → J → ℝ) (z : J → ℝ) (a : ℝ) (i : I) :
    evalR (core A) (a • z) i = a * evalR A (mask A z) i := by
  rw [eval_scale,mask_eval]

def Lifts (A : I → J → ℝ) (b : I → ℝ) (n k : ℕ) :=
  ∃ C : ℝ, 0 < C ∧ ∀ δ η : ℝ, 0 < δ → δ ≤ η*η^k → 0 < η → η ≤ 1 →
    ∀ u : J → ℝ, (∀ j, 0 ≤ u j) → evalR A u = 0 → (∀ j, used A j → C*η ≤ u j) →
    ∃ x, IntegralCounts x ∧ (∀ j, |δ^(n+1)*x j - u j| ≤ C*η) ∧
      ∀ i, b i ≤ δ^n * evalR A x i + C*η

variable [Fintype I]

theorem lift_last (ha : IsAlgebraic ℚ r) (mem : ∀ i j, A i j ∈ ℚ⟮r⟯) (fit : Fit A M b) :
    Lifts A b 0 ((minpoly ℚ r).natDegree - 1) := by
  obtain ⟨z,hz,a,⟨bound,cl⟩,law⟩ := fit
  let k := (minpoly ℚ r).natDegree - 1
  have mc (i j) : core A i j ∈ ℚ⟮r⟯ := by unfold core;split;exact mem i j;simp
  let U (i j) : ℚ⟮r⟯ := ⟨_,mc i j⟩
  obtain ⟨C,hc,approx⟩ := positive_correction r ha U M (Nat.cast_nonneg _)
  have hd1 : C ≤ C + M + 1 := by linarith [Nat.cast_nonneg (α:=ℝ) M]
  refine ⟨C+M+1,by positivity,fun δ η hd he hp hu u nn ker large => ?_⟩
  have hle := he.trans (mul_le_of_le_one_right hp.le (pow_le_one₀ hp.le hu))
  let v (j : J) := if used A j then u j else C*η
  have ev : mask A v = u := by
    have e : mask A v = mask A u := by ext j;by_cases q : used A j <;> simp [mask,v,q]
    rw [e,mask_fix nn ker]
  have kv : evalR (core A) (δ⁻¹ • v) = 0 := by
    ext i;rw [eval_mask_scale,ev,ker];simp
  have lv (j) : C ≤ (δ⁻¹ • v) j * η^k := by
    have l : C*η ≤ v j := by
      unfold v;split
      next a => exact (mul_le_mul_of_nonneg_right hd1 hp.le).trans (large j a)
      exact le_rfl
    rw [Pi.smul_apply,smul_eq_mul,mul_assoc,le_inv_mul_iff₀ hd]
    calc
      _ ≤ η*η^k*C := mul_le_mul_of_nonneg_right he hc.le
      _ = C*η*η^k := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right l (by positivity)
  obtain ⟨w,near,img⟩ := approx a cl bound η hp hu _ kv lv
  let y : J → ℝ := fun j => w j
  have nw : IntegralCounts (mask A y) := by
    intro j;unfold mask;split;exact ⟨w j,rfl⟩;exact ⟨0,by simp⟩
  have nz : IntegralCounts z := by
    intro j;obtain ⟨l,_,e⟩ := hz j;exact ⟨l,e⟩
  refine ⟨_,NaturalPlus nw nz,fun j => ?_,fun i => ?_⟩
  · have wle := scale_reverse hd he (by positivity) (near j)
    have vle : |δ*mask A y j - u j| ≤ C*η := by
      rw [← ev];unfold mask;split
      next h => exact wle
      simp [mul_nonneg hc.le hp.le]
    have zle : |δ*z j| ≤ (M:ℝ)*η := by
      obtain ⟨l,hl,e⟩ := hz j
      rw [e,abs_of_nonneg (by positivity),mul_comm]
      exact mul_le_mul (Nat.cast_le.mpr hl) hle hd.le (Nat.cast_nonneg _)
    rw [Nat.zero_add,pow_one,Pi.add_apply,mul_add]
    apply (near_sum vle zle).trans; linarith
  simp only [pow_zero,one_mul,eval_plus,mask_eval]
  have e : a i - evalR (core A) y i ≤ η := (le_abs_self _).trans (img i)
  have d : 1 ≤ C+M+1 := by linarith [Nat.cast_nonneg (α:=ℝ) M]
  linarith [law i,mul_le_mul_of_nonneg_right d hp.le]


end Graviterra.Capped.Peel
