module
public import TetraStereo.LimitLifting
public import TetraStereo.PencilSpec

/-! # Graviterra · Uniform integer approximation modulo a positive kernel line

Michael J Reale, Ph.D. and ChatGPT Astra (AI).
-/
@[expose] public noncomputable section
open Finset Matrix Module
open scoped IntermediateField Classical
namespace Graviterra.Cost
open Transfer
variable {I : Type} [Fintype I]

theorem resonant_line {y : I → ℝ} (hy : LinearIndependent ℚ y)
    (sy : ∑ i, y i = 1) {b : I → ℝ} {m : ℤ} (hb : ∑ i, b i = m) :
    resonance (fun i (_ : Unit) => y i) b := by
  intro u v hv
  have e : ∑ i, (u i:ℝ) * y i = (v ():ℝ) := sub_eq_zero.mp (hv ())
  have zero : ∑ i, ((u i:ℚ) - (v ():ℚ)) • y i = 0 := by
    simp [Algebra.smul_def,sub_mul,sum_sub_distrib,e,← mul_sum,sy]
  have h (i : I) : (u i:ℝ) = v () := by
    have h' : (u i:ℚ) = (v ():ℚ) := sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hy _ zero i)
    exact_mod_cast h'
  refine ⟨v () * m,?_⟩
  simp only [h,← mul_sum,hb,Int.cast_mul]

def Dense (y : I → ℝ) : Prop :=
  ∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 < C ∧ ∀ a : I → ℝ,
    ∃ (t : ℝ) (z : I → ℤ), |t| ≤ C ∧ ∀ i, |a i + t*y i - z i| ≤ e

theorem dense_line {r : ℝ} (hr : IsAlgebraic ℚ r) {y : I → ℝ}
    (hy : LinearIndependent ℚ y) (sy : ∑ i, y i = 1)
    (mem : ∀ i, y i ∈ ℚ⟮r⟯) : Dense y := by
  intro e he
  let Y (i : I) (_ : Unit) : ℚ⟮r⟯ := ⟨y i,mem i⟩
  obtain ⟨c,hc,ha⟩ := approx r hr Y 1 1 zero_le_one le_rfl
  let d := min e 1
  have hd : 0 < d := lt_min he one_pos
  let k := (minpoly ℚ r).natDegree-1
  refine ⟨1+c/d^k,by positivity,?_⟩
  intro a
  let s := ∑ i, a i
  let t := (⌊s⌋ : ℝ) - s
  let v i := a i + t*y i
  let b i := Int.fract (v i)
  have sum : ∑ i, b i = ((⌊s⌋ - ∑ i, ⌊v i⌋ : ℤ):ℝ) := by
    simp only [b,Int.fract,sum_sub_distrib,v,sum_add_distrib,← mul_sum,sy,mul_one,
      Int.cast_sub,Int.cast_sum,t,s]
    ring
  obtain ⟨w,z,hw,_,hz⟩ := ha b (resonant_line hy sy sum)
    (fun i => by rw [abs_of_nonneg (Int.fract_nonneg _)]; exact (Int.fract_lt_one _).le)
    d hd (min_le_right _ _)
  refine ⟨t-(w ():ℝ),fun i => z i + ⌊v i⌋,?_,fun i => ?_⟩
  · have ht : |t| ≤ 1 := abs_le.mpr <| by
      unfold t
      constructor <;> linarith [Int.floor_le s,Int.lt_floor_add_one s]
    exact (abs_sub _ _).trans (add_le_add ht ((le_div_iff₀ (by positivity)).mpr (hw ())))
  · have h := hz i
    simp only [Y,Fintype.sum_unique,div_one,b,Int.fract] at h
    refine le_trans ?_ (min_le_left e 1)
    convert h using 2
    unfold v
    push_cast
    ring

end Graviterra.Cost
