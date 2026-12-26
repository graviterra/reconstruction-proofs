module
public import TetraStereo.SynthesisGames

@[expose] public section
/-! Graviterra · The common-coupling product formula for arbitrarily many layers. -/
noncomputable section
namespace Graviterra.Cost
open Finset Filter Topology Graviterra.Capped Graviterra.Capped.Peel Graviterra.Endpoint
open scoped Classical IntermediateField
variable {V : Type} [Fintype V] {C : Set V → Set V} {i : V} {A : Set V}
  {r c t : ℝ} {h : ℕ}


variable {a b : ℚ}

/-- GAMES §6 (3). The list entries are the defect masses s_j.
At every induction step the same pair of rational densities is put in
*all* new strictly upper blocks by Plan.prepend. -/
theorem product_plan (hr : 0 < r) (alg : IsAlgebraic ℚ r)
    (ha : 0 < a) (hb : 0 < b) (hab : a+b < 1) (hk : 0 < r*b-a)
    (s : List ℝ) (ne : s ≠ [])
    (hs : ∀ x ∈ s, 0 < x ∧ (1+r)*x < 1 ∧ x ∈ ℚ⟮r⟯) :
    0 < (r*b-a)^(s.length-1) / s.prod ∧
    Plan r s.length ((r*b-a)^(s.length-1) / s.prod) := by
  induction s with
  | nil => contradiction
  | cons x s ih =>
    obtain ⟨hx,hu,mem⟩ := hs x List.mem_cons_self
    have hp : Plan r 1 (1/x) :=
      simple_plan hr alg ((lt_div_iff₀ hx).mpr hu) (div_mem (one_mem _) mem)
    by_cases e : s = []
    · subst s
      simpa using And.intro (one_div_pos.mpr hx) hp
    obtain ⟨hd,p⟩ := ih e (fun y h => hs y (List.mem_cons_of_mem _ h))
    have hl := List.length_pos_iff.mpr e
    have eq : (r*b-a)^(List.length (x::s)-1) / (x::s).prod =
        (r*b-a) * (1/x) * ((r*b-a)^(s.length-1) / s.prod) := by
      simp only [List.length_cons,Nat.add_sub_cancel,List.prod_cons]
      conv_lhs => rw [show s.length = s.length-1+1 by omega, pow_succ]
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring
    rw [eq]
    exact ⟨mul_pos (mul_pos hk (one_div_pos.mpr hx)) hd,
      hp.prepend p (one_div_pos.mpr hx) hd hl ha hb hab hk⟩

theorem product_realization (hr : 0 < r) (alg : IsAlgebraic ℚ r)
    (ha : 0 < a) (hb : 0 < b) (hab : a+b < 1) (hk : 0 < r*b-a)
    (s : List ℝ) (ne : s ≠ [])
    (hs : ∀ x ∈ s, 0 < x ∧ (1+r)*x < 1 ∧ x ∈ ℚ⟮r⟯) :
    Realized r s.length ((r*b-a)^(s.length-1) / s.prod) := by
  obtain ⟨hp,h⟩ := product_plan hr alg ha hb hab hk s ne hs
  exact h.realized hr hp (List.length_pos_iff.mpr ne)

end Graviterra.Cost
