module
public import TetraStereo.Exposed

/-! # Graviterra · The orthant characterization is equivalent to exposed edges -/
@[expose] public section
noncomputable section
namespace Graviterra.Normal
open Finset Graviterra.Criterion
open Replication.Fourteen (P axis)
open scoped Classical

variable {N : ℕ} {w : Family} {q : Counts} {E : P ≃+ P}

theorem separated (x q : Counts) (E : P ≃+ P) (ne : x ≠ q) :
    ∃ j, E (embed x) j ≠ E (embed q) j :=
  Function.ne_iff.mp (E.injective.ne (embed_injective.ne ne))

theorem expansion (f : P →+ ℝ) (E : P ≃+ P) (x q : Counts) :
    f (embed x) - f (embed q) =
      ∑ j, ((E (embed q) j - E (embed x) j : ℤ) : ℝ) * (-f (E.symm (axis j))) := by
  let y := E (embed q) - E (embed x)
  have dec : y = ∑ j, y j • axis j := by
    funext i
    rw [Fin.sum_univ_four]
    fin_cases i <;> simp [axis]
  have t := congrArg (fun z => f (E.symm z)) dec
  rw [map_sum,map_sum] at t
  simp only [y,map_sub,E.symm_apply_apply,map_zsmul,Pi.sub_apply] at t
  rw [← neg_sub, t]
  simp only [zsmul_eq_mul,mul_neg,sum_neg_distrib]

theorem edge_axis (h : Geometric N w q) (e : EdgeBasis w q E)
    (p : Counts) (edge : TopEdge w q p) : ∃ i, Direction q p E i := by
  obtain ⟨hp,ne,f,eq,strict⟩ := edge
  by_contra outside
  have sign (j) : 0 < -f (E.symm (axis j)) := by
    obtain ⟨r,hr⟩ := primitive_anchors h e j
    have nr : w r ≠ q := by
      intro bad
      rw [bad] at hr
      have t := congrFun hr j
      simp [axis] at t
      omega
    have np : w r ≠ p := by
      intro bad
      rw [bad] at hr
      apply outside
      refine ⟨j,?_,?_⟩
      · rw [hr]
        simp [axis]
      intro k nk
      rw [hr]
      simp [axis,nk]
    have b := strict _ (mem_contact w q r) np nr
    have a := congrArg E.symm hr
    rw [map_sub,E.symm_apply_apply,E.symm_apply_apply] at a
    rw [a,map_sub] at b
    linarith
  obtain ⟨i,drop⟩ := separated _ _ E ne
  have high : 0 < f (embed p) - f (embed q) := by
    rw [expansion f E p q]
    apply sum_pos' (fun j _ => mul_nonneg (by exact_mod_cast sub_nonneg.mpr (e.upper _ hp j)) (sign j).le)
    exact ⟨i,mem_univ _,mul_pos (by exact_mod_cast sub_pos.mpr (lt_of_le_of_ne (e.upper _ hp i) drop)) (sign i)⟩
  rw [eq,sub_self] at high
  exact lt_irrefl _ high

theorem one_on_axis (h : Geometric N w q) (e : EdgeBasis w q E)
    {r : Fin 14} {i : Fin 4} (hr : E (embed (w r)) = E (embed q) - axis i)
    (x : Counts) (hx : x ∈ D w q) (np : x ≠ w r) (nq : x ≠ q) :
    ∃ j, j ≠ i ∧ E (embed x) j < E (embed q) j := by
  by_contra! bad
  have eq (j) (nj : j ≠ i) : E (embed x) j = E (embed q) j :=
    le_antisymm (e.upper _ hx j) (bad j nj)
  have big : E (embed x) i < E (embed q) i - 1 := by
    have a : E (embed x) i ≠ E (embed q) i := by
      intro t
      apply nq
      apply embed_injective
      apply E.injective
      funext j
      by_cases n : j = i
      · subst j; exact t
      exact eq j n
    have b : E (embed x) i ≠ E (embed q) i - 1 := by
      intro t
      apply np
      apply embed_injective
      apply E.injective
      rw [hr]
      funext j
      by_cases n : j = i
      · subst j; simpa [axis] using t
      simpa [axis,n] using eq j n
    have := e.upper _ hx i
    omega
  let k := E (embed q) i - E (embed x) i
  have a : (k-1) • E (embed q) + E (embed x) = k • E (embed (w r)) := by
    rw [hr]
    funext j
    simp only [Pi.add_apply,Pi.smul_apply,Pi.sub_apply]
    simp only [zsmul_eq_mul,Int.cast_id]
    by_cases he : j = i
    · subst j; simp [axis,k]; ring
    simp [axis,he,eq j he]
    ring
  have nr : w r ≠ q := by
    intro t
    have := (h.1 r).2
    rw [t] at this
    exact h.2.1.not_ge this
  obtain ⟨g,z,gq,o⟩ := private_form h _ (mem_contact w q r) nr
  have b := congrArg E.symm a
  simp only [map_add,map_zsmul,E.symm_apply_apply] at b
  have d := congrArg g b
  simp only [map_add,map_zsmul,z] at d
  simp only [zsmul_eq_mul,mul_zero] at d
  have pos : (0:ℝ) < ((k-1 : ℤ) : ℝ) := by exact_mod_cast (show 0 < k-1 by unfold k; omega)
  exact (add_pos_of_pos_of_nonneg (mul_pos pos gq) (o x hx np nq).1).ne' d

theorem smooth_iff (h : Geometric N w q) : SmoothAt w q E ↔ EdgeBasis w q E := by
  refine ⟨support_of_edges h,fun e => ⟨edge_axis h e,?_⟩⟩
  intro i
  obtain ⟨r,hr⟩ := primitive_anchors h e i
  have dir : Direction q (w r) E i := by
    constructor
    · rw [hr]; simp [axis]
    intro j nj
    rw [hr]
    simp [axis,nj]
  let S := univ.erase i
  let f : P →+ ℝ := {
    toFun := fun z => -(∑ j ∈ S, (E z j : ℝ))
    map_zero' := by simp
    map_add' := by intros; simp [sum_add_distrib,add_comm] }
  have ne : w r ≠ q := by
    intro b
    exact dir.1.ne (by rw [b])
  refine ⟨w r,⟨mem_contact w q r,ne,f,?_,?_⟩,dir⟩
  · change -(∑ j ∈ S, (E (embed (w r)) j : ℝ)) = -(∑ j ∈ S, (E (embed q) j : ℝ))
    exact congrArg Neg.neg (sum_congr rfl fun j hj => by rw [dir.2 j (mem_erase.mp hj).1])
  intro x hx np nq
  obtain ⟨j,nj,drop⟩ := one_on_axis h e hr x hx np nq
  apply neg_lt_neg
  exact sum_lt_sum (fun k _ => Int.cast_le.mpr (e.upper _ hx k))
    ⟨j,mem_erase.mpr ⟨nj,mem_univ _⟩,Int.cast_lt.mpr drop⟩

#print axioms smooth_iff

end Graviterra.Normal
end
