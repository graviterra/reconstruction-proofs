module
public import TetraStereo.FramingRows
/-! # Graviterra · Strict order is stable under parity rounding

Michael J Reale, Ph.D. and ChatGPT Astra (AI).
-/
@[expose] public noncomputable section
open Finset Matrix Filter Topology
open scoped Classical
namespace Graviterra.Isolation.Framing
variable {d k l : ℕ}

variable (x : Word (k+l)) (A : Matrix (Idx k) (Idx (k+l)) ℝ) (u : Idx k → ℝ)

def block : Matrix (Fin (k+l)) (Fin (k+l)) ℝ :=
  of (Fin.append (fun j i => A (some j) (some i)) (fun _ _ => 0))

def weights (t : ℝ) (a : Idx k) : ℤ := ⌊u a*t⌋

theorem row_limit (h : ∀ a, ∑ i, A a i * x i = 0) (j : Fin k) (i : Idx (k+l)) :
    Tendsto (fun t => (row x (approx (block A) t) (Fin.castAdd l j) i:ℝ)/(2*t))
      atTop (𝓝 (A (some j) i * x none)) := by
  have h₁ (r : Fin (k+l)) (z : ℤ) :
      Tendsto (fun t => (approx (block A) t (Fin.castAdd l j) r:ℝ)*z/(2*t))
        atTop (𝓝 (A (some j) (some r)*z)) := by
    have h₂ := (approximate_m (block A) (Fin.castAdd l j) r).mul_const (z:ℝ)
    rw [show block A (Fin.castAdd l j) r = A (some j) (some r) by
      simp only [block,of_apply,Fin.append_left]] at h₂
    exact h₂.congr' (Eventually.of_forall fun t => by simp only [div_mul_eq_mul_div])
  cases i with
  | some r => simpa only [row,Int.cast_mul] using h₁ r (x none)
  | none =>
    have eq := h (some j)
    rw [Fintype.sum_option] at eq
    rw [eq_neg_of_add_eq_zero_left eq]
    simp only [row,Int.cast_neg,Int.cast_sum,Int.cast_mul,neg_div,sum_div]
    exact (tendsto_finsetSum _ fun r _ => h₁ r (x (some r))).neg

theorem gap_limit (h : ∀ a, ∑ i, A a i * x i = 0) (hc : ∀ i, ∑ a, u a * A a i = 0)
    (i : Idx (k+l)) (a : Idx k) :
    Tendsto (fun t => (gap x (approx (block A) t) (weights u t) a i:ℝ)/(t*(2*t)))
      atTop (𝓝 (u none * (A a i * x none))) := by
  have h₁ (j : Fin k) (r : Idx k) :
      Tendsto (fun t => (weights u t r:ℝ) *
        (row x (approx (block A) t) (Fin.castAdd l j) i:ℝ)/(t*(2*t)))
        atTop (𝓝 (u r * (A (some j) i * x none))) := by
    simpa only [weights,div_mul_div_comm] using
      (approximate (u r)).mul (row_limit x A h j i)
  cases a with
  | some j => simpa only [gap,Int.cast_mul] using h₁ j none
  | none =>
    have eq := hc i
    rw [Fintype.sum_option] at eq
    rw [←mul_assoc,eq_neg_of_add_eq_zero_left eq,neg_mul,sum_mul]
    simp only [gap,Int.cast_neg,Int.cast_sum,Int.cast_mul,neg_div,sum_div,mul_assoc]
    exact (tendsto_finsetSum _ fun j _ => h₁ j (some j)).neg

theorem int_exists {g : Gaps (k+l) k} (he : EqTest g x)
    (hx : ∀ i, 0 < x i) (hk : 0 < k) :
    ∃ f, ∃ z : Fin l → Word (k+l), ∃ μ H W, Frame x f z μ H W ∧ respects g f := by
  obtain ⟨A,u,hu,hc,h,hs⟩ := he
  let f := fun t => gap x (approx (block A) t) (weights u t)
  let val := fun i (a : Option (Idx k)) => a.elim 0 (fun j => A j i)
  have hl (i : Idx (k+l)) (a : Option (Idx k)) :
      Tendsto (fun t => (ext (f t) i a : ℝ)/(t*(2*t)))
        atTop (𝓝 (u none * (val i a * x none))) := by
    cases a with
    | none => simp [ext,val]
    | some a => exact gap_limit x A u h hc i a
  have hh : ∀ᶠ t in atTop, respects g (f t) := by
    unfold respects
    refine eventually_all.mpr fun i => eventually_all.mpr fun a => eventually_all.mpr fun b => ?_
    by_cases e : ext g i a < ext g i b
    · have e₁ := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right (hs i a b e)
        (show 0 < (x none:ℝ) by exact_mod_cast hx _)) (hu none)
      filter_upwards [(hl i a).eventually_lt (hl i b) e₁,eventually_gt_atTop (0:ℝ)]
        with t h' ht _
      have e₂ := (div_lt_div_iff_of_pos_right (by positivity : 0 < t*(2*t))).mp h'
      exact_mod_cast e₂
    · exact Eventually.of_forall fun _ e' => False.elim (e e')
  have hp : ∀ᶠ t in atTop, ∀ a, 0 < weights u t a := by
    refine eventually_all.mpr fun a => ?_
    filter_upwards [(approximate (u a)).eventually_const_lt (hu a), eventually_gt_atTop (0:ℝ)]
      with t h' ht
    have e : 0 < (⌊u a*t⌋:ℝ) := (div_pos_iff_of_pos_right ht).mp h'
    exact_mod_cast e
  obtain ⟨t,hf,hm⟩ := (hh.and hp).exists
  obtain ⟨H,W,hT⟩ := int_frame x _ _ hx hk (odd_det (block A) t) hm
  exact ⟨f t,_,_,H,W,hT,hf⟩

end Graviterra.Isolation.Framing
