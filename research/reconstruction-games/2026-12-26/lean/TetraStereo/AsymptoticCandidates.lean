module
public import TetraStereo.AsymptoticTrial
public import Mathlib.Data.Rat.Encodable
public import Mathlib.Logic.Equiv.List
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Algebra.Polynomial.Roots
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
@[expose] public section
open Finset
namespace Graviterra.Transfer.IntegralKernel
variable {I : Type} [Fintype I]

open Polynomial

/-- Decode a sparse polynomial together with a root index. -/
def packet (n : ℕ) : List (ℕ × ℚ) × ℕ :=
  (Encodable.decode (α := List (ℕ × ℚ) × ℕ) n).getD ([],0)

noncomputable def sparse (l : List (ℕ × ℚ)) : ℚ[X] :=
  ∑ t ∈ l.toFinset, C t.2 * X ^ t.1

theorem sparse_onto (p : ℚ[X]) : ∃ l, sparse l = p := by
  let f := fun i => (i,p.coeff i)
  refine ⟨(p.support.image f).toList,?_⟩
  rw [sparse,Finset.toList_toFinset,Finset.sum_image]
  · exact p.as_sum_support_C_mul_X_pow.symm
  intro i _ j _ e
  exact congrArg Prod.fst e

/-- Real-root enumeration. Out-of-range and invalid indices return zero. -/
noncomputable def orderedRoots (p : ℚ[X]) := (p.aroots ℝ).sort (· ≤ ·)

noncomputable def candidate (n : ℕ) :=
  ((orderedRoots (sparse (packet n).1))[(packet n).2]?).getD 0

theorem candidate_onto (a : ℝ) (h : IsAlgebraic ℚ a) : ∃ n, candidate n = a := by
  obtain ⟨p,hp,ha⟩ := h
  obtain ⟨l,e⟩ := sparse_onto p
  have mem : a ∈ orderedRoots p := by
    rw [orderedRoots,Multiset.mem_sort,mem_aroots];exact ⟨hp,ha⟩
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp mem
  refine ⟨Encodable.encode (l,j),?_⟩
  simp [candidate,packet,e,hj]

theorem candidate_algebraic (n : ℕ) : IsAlgebraic ℚ (candidate n) := by
  let p := sparse (packet n).1
  change IsAlgebraic ℚ (((orderedRoots p)[(packet n).2]?).getD 0)
  cases h : (orderedRoots p)[(packet n).2]? with
  | none => exact isAlgebraic_zero
  | some a =>
    have hm := List.mem_iff_getElem?.mpr ⟨_,h⟩
    rw [orderedRoots,Multiset.mem_sort,mem_aroots] at hm
    exact ⟨p,hm⟩

end Graviterra.Transfer.IntegralKernel
