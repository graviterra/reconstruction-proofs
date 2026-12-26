module
public import TetraStereo.SpectralAttainment

/-! # Graviterra. Uniqueness of security distributions at full degree -/
@[expose] public section
noncomputable section
namespace Graviterra.Spectral
open Finset Absorption Absorption.Game
open scoped Classical

variable {I J : Type} [Fintype I] [Fintype J] {G : Game I J} {a : ℝ}
variable {x : I → ℝ} {y : J → ℝ}

theorem signed_independent (hy : G.colEqual y a) {u : I → ℝ}
    (hu : ∀ j, ∑ i, u i * G.gap a i j = 0)
    (hn : (∑ i, u i * linQ G.Q y i) ≠ 0)
    (hd : (minpoly ℚ a).natDegree = Fintype.card I) : LinearIndependent ℚ u := by
  have hr (i : I) : linQ G.A y i = a * linQ G.Q y i := by
    apply sub_eq_zero.mp
    unfold linQ
    rw [mul_sum,← sum_sub_distrib,← hy.2.2 i]
    exact sum_congr rfl fun j _ => by rw [gap_lin]; ring
  have hl (j : J) : linQ (fun j i => G.A i j) u j = a * linQ (fun j i => G.Q i j) u j := by
    apply sub_eq_zero.mp
    unfold linQ
    rw [mul_sum,← sum_sub_distrib,← hu j]
    exact sum_congr rfl fun i _ => by rw [gap_lin]; ring
  rw [swap_linQ] at hn
  let := Module.Finite.span_of_finite ℚ (Set.finite_range u)
  have he := pencil_degree a (fun j i => G.A i j) (fun j i => G.Q i j) y u hl hr hn
    (Submodule.span ℚ (Set.range u)) (fun j => by
      unfold linQ
      refine Submodule.sum_mem _ fun i _ => ?_
      simpa [Algebra.smul_def] using
        (Submodule.span ℚ (Set.range u)).smul_mem (G.Q i j)
          (Submodule.subset_span (Set.mem_range_self i)))
  exact linearIndependent_iff_card_le_finrank_span.mpr (hd ▸ he.2)

theorem row_unique [Nonempty I] (hx : G.rowEqual x a) (hy : G.colEqual y a)
    (hd : (minpoly ℚ a).natDegree = Fintype.card I) (u : Mix I)
    (hu : ∀ j, ∑ i, u.p i * G.gap a i j = 0) :
    u.p = (Game.normalize x hx.1).p := by
  let mass := fun f : I → ℝ => ∑ i, f i * linQ G.Q y i
  have hpos : 0 < mass x := by
    refine sum_pos (fun i _ => mul_pos (hx.1 i) ?_) univ_nonempty
    obtain ⟨j,hj⟩ := hy.2.1 i
    refine sum_pos' (fun j _ => ?_) ⟨j,mem_univ _,?_⟩
    · simp only [Q]; split <;> simp [(hy.1 _).le]
    · simp [Q,hj,hy.1]
  have hm (i : I) : u.p i * mass x = mass u.p * x i := by
    let v (k : I) := u.p k * x i - u.p i * x k
    have hv (j : J) : ∑ k, v k * G.gap a k j = 0 := by
      calc
        _ = (∑ k, u.p k * G.gap a k j) * x i - u.p i * ∑ k, x k * G.gap a k j := by
          rw [sum_mul,mul_sum,←sum_sub_distrib]
          exact sum_congr rfl fun k _ => by unfold v; ring
        _ = 0 := by rw [hu,hx.2.2];ring
    have he : mass v = 0 := by
      by_contra hne
      exact (signed_independent hy hv hne hd).ne_zero i (by unfold v; ring)
    apply Eq.symm
    apply sub_eq_zero.mp
    rw [←he]
    unfold mass
    rw [sum_mul,mul_sum,←sum_sub_distrib]
    exact sum_congr rfl fun k _ => by unfold v; ring
  have htotal := sum_congr (s₁ := univ) rfl (fun i _ => hm i)
  rw [←sum_mul,←mul_sum,u.prob,one_mul] at htotal
  funext i
  change u.p i = x i / ∑ j, x j
  rw [eq_div_iff (sum_pos (fun j _ => hx.1 j) univ_nonempty).ne']
  have ho : mass u.p ≠ 0 := by
    intro hzero
    rw [htotal,hzero,zero_mul] at hpos
    exact lt_irrefl _ hpos
  apply mul_left_cancel₀ ho
  rw [←hm,mul_left_comm,←htotal]

theorem tight_row (hy : G.colEqual y a) (u : Mix I)
    (hu : ∀ j, 0 ≤ ∑ i, u.p i * G.gap a i j) : ∀ j, ∑ i, u.p i * G.gap a i j = 0 := by
  have he : (∑ j, y j * ∑ i, u.p i * G.gap a i j) = 0 := by
    simp only [mul_sum]
    rw [sum_comm]
    simp only [mul_left_comm (y _) (u.p _),←mul_sum,hy.2.2,mul_zero,sum_const_zero]
  intro j
  have hn := (sum_eq_zero_iff_of_nonneg (fun k _ => mul_nonneg (hy.1 k).le (hu k))).mp he
  exact (mul_eq_zero.mp (hn j (mem_univ _))).resolve_left (hy.1 j).ne'

end Graviterra.Spectral
