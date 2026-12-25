module
public import TetraStereo.Incidence

@[expose] public section
/-!
# Graviterra · Certificates for delayed and permanent hiding

We work with natural score tables. The cost is the sum of letter multiplicities.
-/
noncomputable section
namespace Graviterra.DelaySpectrum
open Finset Replication.FiniteBudget Graviterra.Scores
open scoped Classical

variable {V D : Type} [Fintype D] {s : V → D → ℕ} {A : Set V} {i x : V}

theorem large_column (d : D) (w : D → ℕ) (hw : w d ≠ 0) (v : D → ℕ) :
    v d ≤ score v w := by
  apply le_trans _ (single_le_sum (f := fun j => w j * v j)
    (fun _ _ => Nat.zero_le _) (mem_univ d))
  exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hw)

/-- If every useful column but one incurs a penalty at least k, a winner
must have cost greater than k. Repeating the exceptional column cannot help. -/
theorem delay_lower {k : ℕ} (u : D) (small : ∀ d, s i d ≤ 1)
    (alone : ∃ a ∈ A, s i u ≤ s a u)
    (large : ∀ d, d ≠ u → s i d ≠ 0 → ∃ a ∈ A, k ≤ s a d) :
    i ∈ closedBy s k A := by
  intro w
  by_cases h : ∃ d, d ≠ u ∧ s i d ≠ 0 ∧ w.val d ≠ 0
  · obtain ⟨d,ne,hn,hw⟩ := h
    obtain ⟨a,ha,heavy⟩ := large d ne hn
    refine ⟨a,ha,le_trans ?_ (heavy.trans (large_column d w.val hw (s a)))⟩
    refine le_trans ?_ w.property.2
    apply sum_le_sum
    intro j _
    simpa using Nat.mul_le_mul_left (w.val j) (small j)
  · obtain ⟨a,ha,hu⟩ := alone
    refine ⟨a,ha,sum_le_sum ?_⟩
    intro d _
    by_cases he : d = u
    · subst d; exact Nat.mul_le_mul_left _ hu
    by_cases hs : s i d = 0
    · simp [hs]
    have z : w.val d = 0 := Classical.byContradiction fun hw => h ⟨d,he,hs,hw⟩
    simp [z]

/-- Add one copy of the first probe and k copies of the second. -/
theorem delay_upper {k : ℕ} (u v : D) (hu : s i u = 1) (hv : s i v = 1)
    (bounds : ∀ a ∈ A, s a u + k * s a v ≤ k) :
    i ∉ closedBy s (k+1) A := by
  let e (d : D) (j : D) := if j = d then 1 else 0
  let w (j : D) := e u j + k * e v j
  have eq (a : V) : score (s a) w = s a u + k * s a v := by
    simp [score,w,e,add_mul,sum_add_distrib]
  have cw : cost w = k + 1 := by
    simp [cost,w,e,sum_add_distrib,add_comm]
  intro bad
  obtain ⟨a,ha,h⟩ := bad ⟨w,by omega,by omega⟩
  change score (s i) w ≤ score (s a) w at h
  rw [eq,eq,hu,hv,mul_one] at h
  have := bounds a ha
  omega

/-- A different label may block each word. The sum over all rivals is a
certificate even when no individual label dominates the root everywhere. -/
theorem permanent [Fintype V] (hA : A.Nonempty) (small : ∀ d, s i d ≤ 1)
    (large : ∀ d, s i d ≠ 0 → ∃ a ∈ A, Fintype.card V ≤ s a d) (n : ℕ) :
    i ∈ closedBy s n A := by
  intro w
  let B := univ.filter (fun a => a ∈ A)
  have mem (a) : a ∈ B ↔ a ∈ A := by simp [B]
  have more (d : D) : B.card * s i d ≤ ∑ a ∈ B, s a d := by
    by_cases h : s i d = 0
    · simp [h]
    obtain ⟨a,ha,hv⟩ := large d h
    have e : s i d = 1 := by have := small d; omega
    rw [e,mul_one]
    exact (card_le_univ B).trans (hv.trans
      (single_le_sum (f := fun a => s a d) (fun _ _ => Nat.zero_le _) ((mem a).mpr ha)))
  have mass : (∑ _a ∈ B, score (s i) w.val) ≤ ∑ a ∈ B, score (s a) w.val := by
    unfold score
    rw [sum_comm,sum_comm (s := B)]
    apply sum_le_sum
    intro d _
    rw [sum_const,smul_eq_mul,← mul_sum,mul_left_comm]
    exact Nat.mul_le_mul_left _ (more d)
  by_contra! bad
  obtain ⟨a,ha⟩ := hA
  apply not_lt_of_ge mass
  exact sum_lt_sum_of_nonempty ⟨a,(mem a).mpr ha⟩ (fun j hj => bad j ((mem j).mp hj))

end Graviterra.DelaySpectrum
end

