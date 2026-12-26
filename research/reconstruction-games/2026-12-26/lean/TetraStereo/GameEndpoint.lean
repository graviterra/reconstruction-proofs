module
public import TetraStereo.GameBinaryValues
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Topology.Sequences

@[expose] public section
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
noncomputable section
open Module Matrix Finset Filter Topology

namespace Graviterra.Absorption
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J]

namespace Game
variable {G : Game I J} {α : ℝ}

/-- In a mixed saddle without blanks on its support, the value is rational. -/
theorem rational_saddle (x : Mix I) (y : Mix J)
    (lo : ∀ i, 0 ≤ ∑ j, y.p j * G.gap α i j)
    (hi : ∀ j, (∑ i, x.p i * G.gap α i j) ≤ 0)
    (no : joint x y G.waiting = 0) : ¬ Irrational α := by
  intro ha
  let f (i : Unit) := (1:ℝ)
  let : FiniteDimensional ℚ (Submodule.span ℚ (Set.range f)) :=
    Module.Finite.span_of_finite ℚ (Set.finite_range f)
  obtain ⟨D,hD⟩ := finite_differentiation α (Submodule.span ℚ (Set.range f)) (by
    rintro ⟨h,hd⟩
    have hu := hd.trans (span_count f)
    have hl := (minpoly.two_le_natDegree_iff h.isIntegral).mpr ha
    simp at hu;omega)
  have hv : D α = α * D 1 + 1 := by
    simpa using hD 1 (Submodule.subset_span (Set.mem_range_self (f := f) ()))
  have nn (i) (j) : 0 ≤ x.p i * y.p j * G.waiting i j :=
    mul_nonneg (mul_nonneg (x.nonneg _) (y.nonneg _)) (by unfold waiting;split <;> norm_num)
  have zero (i j) : x.p i * y.p j * G.waiting i j = 0 :=
    (sum_eq_zero_iff_of_nonneg (fun j _ => nn i j)).mp
      ((sum_eq_zero_iff_of_nonneg (s := univ)
        (fun i _ => sum_nonneg (s := univ) (fun j _ => nn i j))).mp no i (mem_univ _)) j (mem_univ _)
  have z1 (i) : 0 ≤ x.p i * ∑ j, y.p j * G.gap α i j := mul_nonneg (x.nonneg _) (lo _)
  have z2 (j) : y.p j * (∑ i, x.p i * G.gap α i j) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (y.nonneg _) (hi _)
  have eq : (∑ i, x.p i * ∑ j, y.p j * G.gap α i j) =
      ∑ j, y.p j * ∑ i, x.p i * G.gap α i j := by
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _
  have hz := (eq.le.trans (sum_nonpos fun j _ => z2 j)).antisymm (sum_nonneg fun i _ => z1 i)
  have e (i j) : x.p i * (y.p j * G.gap α i j) =
      x.p i * ((G.reward i j : ℝ)*y.p j-α*y.p j) := by
    by_cases h : G.loop i j
    · have u := zero i j
      simp [waiting,h] at u
      rcases u with u|u <;> simp [u]
    · simp only [gap,h,↓reduceIte];ring
  have left (i) : x.p i * linQ G.reward (fun j => D (y.p j)) i = x.p i * D α := by
    rcases eq_or_ne (x.p i) 0 with u|u
    · simp [u]
    have h := (sum_eq_zero_iff_of_nonneg (fun i _ => z1 i)).mp hz i (mem_univ _)
    rw [mul_sum] at h
    simp only [e,← mul_sum,sum_sub_distrib,y.prob,mul_one] at h
    have he : linQ G.reward y.p i = α := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left u)
    rw [← map_linQ,he]
  have right (j) : D (y.p j) * linQ (fun j i => G.reward i j) x.p j =
      D (y.p j) * α := by
    rcases eq_or_ne (y.p j) 0 with u|u
    · simp [u]
    have h := (sum_eq_zero_iff_of_nonpos (fun j _ => z2 j)).mp (eq.symm.trans hz) j (mem_univ _)
    have e' (i) : y.p j * (x.p i * G.gap α i j) =
        y.p j * ((G.reward i j : ℝ)*x.p i-α*x.p i) := by
      rw [mul_left_comm,e];ring
    rw [mul_sum] at h
    simp only [e',← mul_sum,sum_sub_distrib,x.prob,mul_one] at h
    have he : linQ (fun j i => G.reward i j) x.p j = α :=
      sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left u)
    rw [he]
  have sum := swap_linQ x.p G.reward (fun j => D (y.p j))
  simp only [left,right,← sum_mul,← map_sum,x.prob,y.prob,one_mul] at sum
  linarith
end Game
end Graviterra.Absorption

