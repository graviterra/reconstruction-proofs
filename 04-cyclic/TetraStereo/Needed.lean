module
public import TetraStereo.Polar

/-!
# Graviterra · Every nonzero polar vertex needs a measured direction
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/
@[expose] public section
noncomputable section
namespace Graviterra.Facets.Polar
open Finset Capacity
open scoped Classical
variable {D : Type} [Fintype D]
variable {A : Finset (D → ℝ)} {E : Finset (D → ℕ)} {H : (D → ℕ) → ℝ}
variable {y z : D → ℝ}

/-- A complete panel generates the polar, after adjoining the origin.
A strict separator from the finite hull supplies a primal point that
would satisfy the panel yet violate one of the polar inequalities. -/
theorem panel_hull (data : covers H Set.univ A) (rep : CompletePanel H E)
    (interior : ∀ p : D → ℕ, p ≠ 0 → eval z p < H p) :
    dual A z = convexHull ℝ (insert 0 (scaled H z '' (E : Set (D → ℕ)))) := by
  let B := insert (0 : D → ℝ) (scaled H z '' (E : Set (D → ℕ)))
  apply Set.Subset.antisymm
  · intro y hy
    by_contra missing
    have fin : B.Finite := ((E.finite_toSet).image (scaled H z)).insert 0
    obtain ⟨f,t,lt,gt⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ B)
      (fin.isCompact_convexHull ℝ).isClosed missing
    have neg : t < 0 := by
      simpa using gt 0 (subset_convexHull ℝ B (Set.mem_insert 0 _))
    let u (j : D) := f (Pi.single j 1) / t
    let x := z + u
    have value (w : D → ℝ) : pair (x-z) w = f w / t := by
      have e : f w = ∑ j, w j * f (Pi.single j 1) := by
        conv => lhs; rw [pi_eq_sum_univ' w]
        simp [map_sum]
      rw [e,div_eq_mul_inv,Finset.sum_mul]
      simp only [x,add_sub_cancel_left,pair,u]
      exact sum_congr rfl fun _ _ => by ring
    have holds : x ∈ P H := by
      apply rep
      intro p hp
      by_cases zero : p = 0
      · obtain ⟨a,ha,_⟩ := data.2 0 trivial
        simpa [zero,eval] using data.1 a ha 0 trivial
      have sp : scaled H z p ∈ B := Set.mem_insert_of_mem _ ⟨p,hp,rfl⟩
      have test : pair (x-z) (scaled H z p) < 1 := by
        rw [value]
        exact (div_lt_one_of_neg neg).mpr (gt _ (subset_convexHull ℝ B sp))
      rw [scaled_pair,div_lt_one (sub_pos.mpr (interior p zero))] at test
      linarith
    apply (valid data hy holds).not_gt
    rw [value]
    exact (one_lt_div_of_neg neg).mpr lt
  refine convexHull_min ?_ ?_
  · rintro _ (rfl|⟨p,_,rfl⟩)
    · exact (origin A z).1
    by_cases zero : p = 0
    · have e : scaled H z p = 0 := by ext; simp [scaled,zero]
      rw [e]
      exact (origin A z).1
    exact in_dual data (interior _ zero)
  intro u hu v hv r s hr hs rs
  refine ⟨fun j => add_nonneg (mul_nonneg hr (hu.1 j)) (mul_nonneg hs (hv.1 j)),?_⟩
  intro a ha
  have mix : pair (a-z) (r • u + s • v) = r * pair (a-z) u + s * pair (a-z) v := by
    simp only [pair,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_sum,←sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [mix]
  exact (add_le_add (mul_le_mul_of_nonneg_left (hu.2 a ha) hr)
    (mul_le_mul_of_nonneg_left (hv.2 a ha) hs)).trans (by simp [rs])

theorem needed (data : covers H Set.univ A) (rep : CompletePanel H E)
    (interior : ∀ p : D → ℕ, p ≠ 0 → eval z p < H p)
    (hy : y ∈ (dual A z).extremePoints ℝ) :
    y = 0 ∨ ∃ p ∈ E, p ≠ 0 ∧ y = scaled H z p := by
  rw [panel_hull data rep interior] at hy
  rcases extremePoints_convexHull_subset hy with hit|⟨p,hp,eq⟩
  · exact Or.inl hit
  by_cases zero : p = 0
  · left
    rw [←eq,zero]
    ext
    simp [scaled]
  exact Or.inr ⟨p,hp,zero,eq.symm⟩

theorem needed_below (data : covers H Set.univ A) (rep : CompletePanel H E)
    (below : ∀ a ∈ A, ∀ j, z j < a j)
    (hy : y ∈ (dual A z).extremePoints ℝ) :
    y = 0 ∨ ∃ p ∈ E, p ≠ 0 ∧ y = scaled H z p := by
  refine needed data rep ?_ hy
  intro p nz
  obtain ⟨a,ha,eq⟩ := data.2 p trivial
  obtain ⟨j,hj⟩ : ∃ j, 0 < p j := by
    by_contra! h
    exact nz (funext fun j => Nat.eq_zero_of_le_zero (h j))
  exact (ev_strict (fun i => (below a ha i).le) (below a ha j) hj).trans_eq eq

#print axioms panel_hull
#print axioms needed
#print axioms needed_below
end Graviterra.Facets.Polar
end
