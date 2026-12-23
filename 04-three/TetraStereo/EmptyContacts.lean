module
public import TetraStereo.Width

@[expose] public section
/-!
# Graviterra · Lattice emptiness on the contact polytope
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/
noncomputable section
namespace Graviterra.Frontier
open Finset Replication.FiniteBudget Graviterra.Criterion
open scoped Classical
variable {I D : Type} [Fintype D]
variable {N : ℕ} {w : I → D → ℕ} {q : D → ℕ}
set_option maxHeartbeats 1600000


theorem contact_empty [Fintype I] (cfg : Config N w q)
    {J : Type} [Fintype J] (z : J → D → ℕ)
    (inj : Function.Injective z) (inc : ∀ i, z i = 0 ∨ ∃ t, z i = w t)
    (u : J → ℝ) (nn : ∀ i, 0 ≤ u i) (lt : ∀ i, u i < 1)
    (one : ∑ i, u i = 1) (lat : ∀ j, ∃ n : ℤ, ∑ i, u i * (z i j : ℝ) = (n:ℝ)) :
    False := by
  choose a ha using lat
  let x := fun j => (a j).toNat
  have eq (j) : (x j : ℝ) = ∑ i, u i * (z i j : ℝ) := by
    have h : 0 ≤ (a j : ℝ) := by
      rw [← ha];exact sum_nonneg (fun i _ => mul_nonneg (nn i) (Nat.cast_nonneg _))
    rw [ha]
    exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ a j by exact_mod_cast h)
  have test (f : D → ℝ) : total f x = ∑ i, u i * total f (z i) := by
    simp only [total,eq,sum_mul,mul_sum,mul_assoc]
    rw [sum_comm]
  have mem (i) : z i ∈ Graviterra.Criterion.D w q :=
    (inc i).imp_right Or.inr
  have h : x ∈ Graviterra.Criterion.D w q := by
    apply cfg.2.2.2.1
    intro f b low
    rw [test]
    exact (show b = ∑ i, u i * b by rw [←sum_mul,one,one_mul]).trans_le
      (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (low _ (mem i)) (nn _))
  obtain ⟨f,strict⟩ := vertices cfg x h
  have pos : ∃ i, 0 < u i ∧ z i ≠ x := by
    by_contra! all
    obtain ⟨k,hk⟩ : ∃ k, 0 < u k := by
      by_contra! none
      linarith [show ∑ i, u i ≤ 0 from sum_nonpos (fun i _ => none i)]
    have e : ∑ i, u i = u k := by
      apply sum_eq_single k
      · intro i _ ne
        by_contra nz
        exact ne (inj ((all i (lt_of_le_of_ne (nn i) (Ne.symm nz))).trans (all k hk).symm))
      simp
    linarith [lt k]
  obtain ⟨k,hk,ne⟩ := pos
  have bad : (∑ i, u i * total f x) < ∑ i, u i * total f (z i) := by
    refine sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left ?_ (nn i))
      ⟨k,mem_univ _,mul_lt_mul_of_pos_left (strict _ (mem k) ne) hk⟩
    by_cases e : z i = x
    · rw [e]
    exact (strict _ (mem i) e).le
  rw [←sum_mul,one,one_mul,← test] at bad
  exact bad.false

#print axioms contact_empty

end Graviterra.Frontier
end
