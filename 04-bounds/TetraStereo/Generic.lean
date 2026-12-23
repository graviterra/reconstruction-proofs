module
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Order.Filter.Finite
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Tactic.Linarith

/-!
# Graviterra · Separating a finite set by one positive linear form
Michael J Reale, Ph.D. and ChatGPT Astra (AI)

At each new coordinate there are finitely many forbidden coefficients.
A positive integer larger than all of them preserves every distinction
made on the preceding coordinates.
-/
@[expose] public section
noncomputable section
namespace Graviterra.LinearBound
open Finset Filter
variable {D : Type} [Fintype D]

omit [Fintype D] in
theorem distinguish (Q : Finset D) (V : Finset (D → ℝ)) :
    ∃ c : D → ℕ, (∀ j, 0 < c j) ∧
      ∀ x ∈ V, ∀ y ∈ V, (∑ j ∈ Q, (c j : ℝ) * x j) = ∑ j ∈ Q, (c j : ℝ) * y j →
        ∀ j ∈ Q, x j = y j := by
  classical
  induction Q using Finset.induction_on with
  | empty => exact ⟨fun _ => 1,fun _ => Nat.one_pos,by simp⟩
  | @insert i Q hi ih =>
    obtain ⟨p,pos,sep⟩ := ih
    let f (x : D → ℝ) := ∑ j ∈ Q, (p j : ℝ) * x j
    have large : ∀ᶠ n : ℕ in atTop, ∀ x ∈ V, ∀ y ∈ V,
        (f y - f x) / (x i - y i) < (n:ℝ) := by
      apply V.eventually_all.mpr
      intro x _
      apply V.eventually_all.mpr
      intro y _
      obtain ⟨k,h⟩ := exists_nat_gt ((f y - f x) / (x i - y i))
      filter_upwards [eventually_ge_atTop k] with n hn
      exact h.trans_le (Nat.cast_le.mpr hn)
    obtain ⟨n,l,z⟩ := (large.and (eventually_gt_atTop 0)).exists
    let c (j) := if j = i then n else p j
    have eq (x : D → ℝ) : (∑ j ∈ insert i Q, (c j : ℝ) * x j) = (n:ℝ) * x i + f x := by
      rw [sum_insert hi]
      congr 1
      · simp [c]
      exact sum_congr rfl fun j hj => by
        simp [c,show j ≠ i from fun e => hi (e ▸ hj)]
    refine ⟨c,fun j => ?_,?_⟩
    · unfold c
      split
      · exact z
      exact pos _
    intro x hx y hy e j hj
    rw [eq,eq] at e
    have hit : x i = y i := by
      by_contra a
      exact (l x hx y hy).ne ((div_eq_iff (sub_ne_zero.mpr a)).mpr (by linarith only [e]))
    rcases mem_insert.mp hj with rfl|h
    · exact hit
    rw [hit] at e
    exact sep x hx y hy (add_left_cancel e) j h

theorem generic (V : Finset (D → ℝ)) :
    ∃ c : D → ℝ, Function.Injective (fun x : ↥V => ∑ j, c j * x.val j) := by
  obtain ⟨c,_,h⟩ := distinguish univ V
  refine ⟨fun i => c i,?_⟩
  intro x y e
  exact Subtype.ext (funext fun j => h x.val x.property y.val y.property e j (mem_univ j))

#print axioms generic
end Graviterra.LinearBound
end
