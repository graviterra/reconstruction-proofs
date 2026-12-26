module
public import TetraStereo.ContrastBlock
public import TetraStereo.ContrastEstimate
public import TetraStereo.ContrastPoly
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
/-! Graviterra · The cost of splitting a duplicate action. -/
open Finset Matrix Graviterra.Laws Graviterra.Absorption
open scoped Classical
@[expose] public noncomputable section
namespace Graviterra.Construction
variable {n : ℕ} {α H : ℝ} {B : Table n}

def large_output (B : Table n) (H c : ℝ) :=
  ∃ i, c ≤ |(output (transform 0 B) i:ℝ)| * H^n

theorem one_side (hn : 1 ≤ n) (hd : (minpoly ℚ α).natDegree = n+1) :
    ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧
      ∀ (B : Table n) (y : Index n → ℝ), (∀ i, 0 < y i) →
      whole α B (physical 0) y → transform 0 B none none ≠ 0 →
      ∀ H : ℝ, 0 < H → H < ε →
      (∀ i j, |(B i j:ℝ) - α * (physical 0 i j:ℝ)| ≤ H) → large_output B H c := by
  obtain ⟨a,r,ha,hr,h⟩ := contrast_poly α hd
  let K := ((n+2).factorial:ℝ) * (5:ℝ)^(n+1)
  have hK : 0 < K := by unfold K; positivity
  let c := a/(2*K)
  have hc : 0 < c := by unfold c;positivity
  refine ⟨c,min r (min c 1),hc,by positivity,fun M y hy hm h0 H hp hH hw => ?_⟩
  let D := transform 0 M
  have hv : agg (pack 0 y) ≠ 0 := by
    intro he
    exact (aggregate_pos 0 hy 0).ne' (congrFun he 0)
  have he := core_eq ((physical_whole 0 _).mpr hm) h0
  have lb := h (coreTable D) _ hv he H hp (lt_min_iff.mp hH).1
  have hc' := lt_min_iff.mp (lt_min_iff.mp hH).2
  let L := c / H^n
  have hL : 1 ≤ L := by
    apply (one_le_div (by positivity : 0 < H^n)).mpr
    exact (pow_le_of_le_one hp.le hc'.2.le (by omega : n ≠ 0)).trans hc'.1.le
  by_contra hno
  have hm' : ∀ i, |splitMatrix D (α+H) i none| ≤ L := by
    rintro (_|i)
    · simpa [splitMatrix,augment] using hL
    · apply (le_div_iff₀ (by positivity : 0 < H^n)).mpr
      exact le_of_not_ge (fun e => hno ⟨i,e⟩)
  have ub := contrast_estimate _ (5*H) L (by positivity) (zero_le_one.trans hL) (split_small hp hw) hm'
  rw [split_det D _ h0] at ub
  have g : ((n+2).factorial:ℝ)*L*(5*H)^(n+1) = a*H/2 := by
    rw [mul_pow,pow_succ H]
    unfold L c K
    have hfac : (0:ℝ) < (n+2).factorial := by positivity
    field_simp
  linarith [lb.trans (ub.trans g.le),mul_pos ha hp]

/-- Both laws pay the same necessary price, and the mixed difference decays
at least as fast as the degree power of the reward window. -/
theorem contrast_cost (hn : 1 ≤ n) (ha : Irrational α) (hd : (minpoly ℚ α).natDegree = n+1) :
    ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧
      ∀ (B : Table n) (x y : Index n → ℝ), (∀ i, 0 < x i) → (∀ i, 0 < y i) →
      (∀ j, j ≠ 0 → B (some j) (some j) = 0) →
      whole α B (physical 0) y → whole α (tr B) (physical 0) x →
      ∀ H : ℝ, 0 < H → H < ε →
      (∀ i j, |(B i j:ℝ) - α * (physical 0 i j:ℝ)| ≤ H) →
      large_output B H c ∧ large_output (tr B) H c ∧
      0 < |(transform 0 B none none:ℝ)| ∧
      c * |(transform 0 B none none:ℝ)| ≤ 4 * H^(n+1) := by
  obtain ⟨c,r,hc,hr,h⟩ := one_side hn hd
  have hg : 0 < |gap n α| := abs_pos.mpr (gap_ne α ha)
  have hu : 0 < (3*(n:ℝ)-1) := by linarith [show (1:ℝ) ≤ n by exact_mod_cast hn]
  refine ⟨c,min r (|gap n α|/(3*n-1)),hc,by positivity,fun M x y hx hy hz h₁ h₂ H hp hH hw => ?_⟩
  obtain ⟨hr',ht⟩ := lt_min_iff.mp hH
  have h0 := (automatic hx hy hn hd hz h₁ h₂ hw ((lt_div_iff₀' hu).mp ht)).1
  have hF := h M y hy h₁ h0 H hp hr' hw
  have hG := h (tr M) x hx h₂ (by rw [← transform_tr];exact h0) H hp hr' (fun i j => by
    rw [← physical_tr (0:Fin (n+1))]
    exact hw j i)
  refine ⟨hF,hG,abs_pos.mpr (by exact_mod_cast h0),?_⟩
  obtain ⟨i,hi⟩ := hF
  apply (mul_le_mul_of_nonneg_right hi (abs_nonneg _)).trans
  rw [mul_right_comm,pow_succ',← mul_assoc]
  exact mul_le_mul_of_nonneg_right (output_size hw h0 i) (pow_nonneg hp.le _)

theorem denominator (d : ℕ) (hd : 0 < d) (hd' : ∀ i j, ∃ k : ℤ, B i j * d = k)
    (hp : 0 < |(transform 0 B none none:ℝ)|) :
    1 ≤ |(transform 0 B none none:ℝ)| * d := by
  obtain ⟨a,ha⟩ := hd' none none
  obtain ⟨b,hb⟩ := hd' none (some 0)
  obtain ⟨c,hc⟩ := hd' (some 0) none
  obtain ⟨e,he⟩ := hd' (some 0) (some 0)
  have h : transform 0 B none none * d = ((a-b-c+e:ℤ):ℚ) := by
    rw [mixed_difference,add_mul,sub_mul,sub_mul,ha,hb,hc,he]
    push_cast; rfl
  have h' : |(transform 0 B none none:ℝ)| * d = ((|a-b-c+e|:ℤ):ℝ) := by
    have hh := congrArg (fun t : ℚ => (t:ℝ)) h
    push_cast at hh
    rw [Int.cast_abs,Int.cast_add,Int.cast_sub,Int.cast_sub,← hh,abs_mul,abs_of_nonneg (Nat.cast_nonneg d : (0:ℝ) ≤ d)]
  rw [h']
  have hz : 0 < (|a-b-c+e|:ℤ) := by
    have hi := mul_pos hp (show (0:ℝ) < d by positivity)
    rw [h'] at hi
    exact_mod_cast hi
  exact_mod_cast (show 1 ≤ (|a-b-c+e|:ℤ) by omega)

end Graviterra.Construction

