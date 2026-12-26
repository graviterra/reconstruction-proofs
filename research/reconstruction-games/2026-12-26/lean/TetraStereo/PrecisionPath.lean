module
public import TetraStereo.ScaleRational
public import TetraStereo.SmallQuant
public import Mathlib.Analysis.Meromorphic.Basic
/-! Graviterra · Arithmetic precision for simultaneous law prescription. -/
@[expose] public noncomputable section
open Matrix Finset Filter Topology
open scoped Classical
namespace Graviterra.Construction.Precision
open Graviterra.Absorption.Small
variable {n k m : ℕ} {ε : ℝ}


def reg {I J : Type} (A : ℝ → Matrix I J ℝ) :=
  ∀ i j, MeromorphicAt (fun a => A a i j) 0

namespace reg
variable {I J L : Type} [Fintype J]
theorem mul {A : ℝ → Matrix I J ℝ} {B : ℝ → Matrix J L ℝ}
    (h : reg A) (g : reg B) : reg (fun a => A a * B a) := by
  intro i j
  simp only [Matrix.mul_apply]
  apply MeromorphicAt.fun_sum
  exact fun l _ => (h _ _).mul (g _ _)
theorem fixed (A : Matrix I L ℝ) : reg (fun _ => A) :=
  fun _ _ => by fun_prop
variable [DecidableEq J] {A : ℝ → Matrix J J ℝ}
theorem powers (h : reg A) (p : ℕ) : reg (fun a => A a ^ p) := by
  induction p with
  | zero => simpa using fixed (1 : Matrix J J ℝ)
  | succ p ih => simp only [pow_succ]; exact ih.mul h
theorem determinant (h : reg A) : MeromorphicAt (fun a => (A a).det) 0 := by
  simp only [Matrix.det_apply,Units.smul_def,zsmul_eq_mul]
  apply MeromorphicAt.fun_sum
  intro σ _
  apply MeromorphicAt.fun_mul (by fun_prop)
  apply MeromorphicAt.fun_prod
  exact fun i _ => h _ _
theorem inverse (h : reg A) : reg (fun a => (A a)⁻¹) := by
  intro i j
  simp only [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul,Matrix.adjugate_apply]
  refine h.determinant.inv.mul (reg.determinant ?_)
  intro r s
  by_cases hr : r = j
  · subst r; simp
  simp [hr]
  exact h _ _
theorem observe {T : ℝ → Mat n ℝ} (h : reg T) : reg (fun a => obs (T a)) :=
  fun i j => h.powers i.val 0 j
theorem framed {T : ℝ → Mat n ℝ} (h : reg T) : reg (fun a => frame (T a)) := by
  intro i j
  simp only [frame,Matrix.of_apply,start,Matrix.mulVec,dotProduct]
  apply MeromorphicAt.fun_sum
  intro r _
  apply MeromorphicAt.fun_mul (h.powers j.val i r)
  apply MeromorphicAt.fun_sum
  intro s _
  apply MeromorphicAt.fun_mul (h.observe.inverse r s)
  fun_prop
theorem restored {T : ℝ → Mat n ℝ} (h : reg T) (c : Vec n ℝ) :
    reg (fun a => restore c (T a)) := by
  intro i j
  simp only [restore,Matrix.add_apply,Matrix.of_apply]
  refine (h i j).add ?_
  split
  · simp only [applyError,Pi.sub_apply,Matrix.mulVec,dotProduct]
    exact (MeromorphicAt.fun_sum (fun l _ => (h.framed _ _).mul (by fun_prop))).sub
      (MeromorphicAt.fun_sum fun l _ => (h _ _).mul (h.framed _ _))
  fun_prop
theorem defect_reg (L : Mat n ℝ) (c : Vec n ℝ) : reg (fun a => defect a L c) := by
  have h : reg (fun a : ℝ => a • rigidShift L) := by
    intro i j
    simp only [Matrix.smul_apply,smul_eq_mul]
    fun_prop
  exact mul (fun i j => h.restored c j i) (fixed L)
theorem target (α : ℝ) (x y : Vec (n+1) ℝ) (L : Mat n ℝ) (c : Vec n ℝ) :
    reg (fun a => lawTable α x y (defect a L c)) := by
  intro i j
  simp only [lawTable,Matrix.add_apply]
  exact MeromorphicAt.add (by fun_prop)
    ((fixed (basisLift x)).mul ((defect_reg L c).mul (fixed (contrast y))) i j)
end reg

end Graviterra.Construction.Precision
