module
public import TetraStereo.LimitLifting
public import TetraStereo.GameField
public import Mathlib.Algebra.Order.Round
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
/-! Graviterra · A finite-dimensional transference bound by projection. -/
@[expose] public noncomputable section
open Finset Module
open scoped RealInnerProductSpace
namespace Graviterra.Transfer
open Matrix
open Graviterra.Absorption
open scoped Classical IntermediateField
variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]

theorem closure_coordinates (A : I → J → ℝ) (R : I → L → ℝ) (Q : L → J → ℝ) (P : L → I → ℝ)
    (h : ∀ i j, A i j = ∑ k, R i k * Q k j)
    (g : ∀ k j, Q k j = ∑ i, P k i * A i j)
    (b) (hb : b ∈ closure (lattice A)) :
    evalR R (evalR P b) = b ∧ resonance Q (evalR P b) := by
  constructor
  · refine closure_minimal (t := {x | evalR R (evalR P x) = x}) ?_
      (isClosed_eq ((contR R).comp (contR P)) continuous_id) hb
    rintro _ ⟨z,rfl⟩
    simp only [Set.mem_ofPred_eq,compR P A Q g,compR R Q A h]
  · apply resonant
    refine closure_minimal ?_ (isClosed_closure.preimage (contR P)) hb
    rintro _ ⟨z,rfl⟩
    exact subset_closure ⟨z,(compR P A Q g _).symm⟩

/-- Equation (2) of THREE-LIMIT. The integer coefficients may have either sign. -/
theorem uniform (r : ℝ) (h : IsAlgebraic ℚ r) (A : I → J → ℚ⟮r⟯)
    (B : ℝ) (hp : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ b, b ∈ closure (lattice fun i j => (A i j:ℝ)) →
      (∀ i, |b i| ≤ B) → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ z : J → ℤ, (∀ j, |(z j:ℝ)| * ε^((minpoly ℚ r).natDegree-1) ≤ C) ∧
        ∀ i, |b i - ∑ j, (A i j:ℝ)*z j| ≤ ε := by
  obtain ⟨T,inst,R,Q,P₀,f,hf,hA,hP⟩ := coordinates A
  let P k i := (P₀ k i:ℝ)
  let U i j := (A i j:ℝ)
  let V k j := (Q k j:ℝ)
  have hR := zero_lt_one.trans_le (size_one R)
  have hS := zero_lt_one.trans_le (size_one (select f))
  have hB := mul_nonneg (zero_lt_one.trans_le (size_one P)).le hp
  obtain ⟨C,hC,hq⟩ := approx r h Q _ _ hB (size_one R)
  refine ⟨C+size (select f)*C,by positivity,fun b hb hb' ε he he' => ?_⟩
  obtain ⟨hfix,res⟩ := closure_coordinates U R V P hA hP b hb
  have hbP (k) : |evalR P b k| ≤ size P * B := by
    simpa using growth P b zero_le_one hp (fun i => by simpa using hb' i) k
  obtain ⟨z,n,hz,hn,hv⟩ := hq _ res hbP ε he he'
  refine ⟨combine f z n,fun j => ?_,fun i => ?_⟩
  · rw [combine_real]
    exact (mul_le_mul_of_nonneg_right (abs_add_le _ _) (pow_nonneg he.le _)).trans
      (by rw [add_mul];exact add_le_add (hz j) (growth (select f) (fun k => (n k:ℝ)) (pow_nonneg he.le _) hC.le hn j))
  · let a k := (n k:ℝ) + evalR V (fun j => (z j:ℝ)) k
    change |b i - evalR U (fun j => (combine f z n j:ℝ)) i| ≤ ε
    rw [assemble f U R V hf hA]
    have e : b i - evalR R a i = evalR R (fun k => evalR P b k - a k) i := by
      rw [← congrFun hfix i]
      simp only [evalR,mul_sub,sum_sub_distrib]
    change |b i - evalR R a i| ≤ ε
    rw [e]
    have t := growth R (fun k => evalR P b k - a k) zero_le_one
      (div_pos he hR).le (fun k => by rw [mul_one];exact hv k) i
    rwa [mul_one,mul_div_cancel₀ _ hR.ne'] at t
end Graviterra.Transfer
