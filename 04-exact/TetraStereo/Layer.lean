module
public import TetraStereo.Orbits

/-!
# Graviterra · An extra layer for each occupied parity
Michael J Reale, Ph.D. and ChatGPT Astra (AI)

At cost N + 1, average the candidate with its matching contact.
The midpoint is integral, costs at most N, and its separator works
at the candidate too. For zero parity, halve the candidate.
-/
@[expose] public section
namespace Graviterra.Four

theorem separate_layer {N a b : ℕ} {U : Finset Q}
    (ok : Clean N U) (cap : ∀ x ∈ U, wt x ≤ N)
    (live : ∀ p : ℕ, 0 < p → p < 16 → p ≠ a → p ≠ b → ∃ x ∈ U, code x = p)
    {t : Q} (ht : 0 < wt t) (ht' : wt t ≤ N ∨ (wt t = N+1 ∧ code t ≠ a ∧ code t ≠ b)) :
    ∃ f : Q → ℝ, f t ≤ 0 ∧
      (∀ a b, f (plus a b) = f a + f b) ∧
      (∀ c a, f (times c a) = (c:ℝ)*f a) ∧
      (∀ p ∈ U, 0 ≤ f p) ∧ ∀ p ∈ U, ∀ q ∈ U, p ≠ q → 0 < f p + f q := by
  rcases ht' with budget|⟨cost,na,nb⟩
  · exact ok t ht budget
  have aux : ∃ p, (p ∈ U ∨ p = Q.mk 0 0 0 0) ∧ wt p ≤ N ∧ code p = code t := by
    by_cases z : code t = 0
    · exact ⟨_, Or.inr rfl, Nat.zero_le _, z.symm⟩
    obtain ⟨p,hp,e⟩ := live _ (Nat.pos_of_ne_zero z) (by unfold code; omega) na nb
    exact ⟨p, Or.inl hp, cap _ hp, e⟩
  obtain ⟨p,hp,small,e⟩ := aux
  let s := plus p t
  let r : Q := ⟨s.a/2,s.b/2,s.c/2,s.d/2⟩
  have twice : times 2 r = plus p t := by
    unfold code at e
    simp only [r,s,times,plus]
    congr 1 <;> omega
  have mass : 2 * wt r = wt p + wt t := by
    have h := congrArg wt twice
    simp only [times,plus,wt] at h
    unfold wt
    omega
  obtain ⟨f,neg,add,mul,nn,strict⟩ := ok r (by omega) (by omega)
  refine ⟨f,?_,add,mul,nn,strict⟩
  have nonneg : 0 ≤ f p := by
    rcases hp with hp|rfl
    · exact nn _ hp
    have h := mul 0 t
    simp [times] at h
    exact h.ge
  have h := congrArg f twice
  rw [mul,add] at h
  norm_num at h
  linarith

theorem no_extra {N a b : ℕ} {U : Finset Q} (ok : Clean N U) (cap : ∀ x ∈ U, wt x ≤ N)
    (live : ∀ p : ℕ, 0 < p → p < 16 → p ≠ a → p ≠ b → ∃ x ∈ U, code x = p)
    {x y z w t : Q} (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U) (hw : w ∈ U) (ne : x ≠ y)
    {u v c d k : ℕ} (hu : 0 < u) (hv : 0 < v) (ht : 0 < wt t)
    (ht' : wt t ≤ N ∨ (wt t = N+1 ∧ code t ≠ a ∧ code t ≠ b))
    (eq : plus (plus (times u x) (times v y)) (plus (times c z) (times d w)) = times k t) :
    False := by
  obtain ⟨f,neg,add,mul,nn,pos⟩ := separate_layer ok cap live ht ht'
  have gain := congrArg f eq
  simp only [add,mul] at gain
  have hu' : (1:ℝ) ≤ u := by exact_mod_cast hu
  have hv' : (1:ℝ) ≤ v := by exact_mod_cast hv
  have e := mul_nonneg (Nat.cast_nonneg (α:=ℝ) c) (nn _ hz)
  have g := mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) (nn _ hw)
  have left : 0 < (u:ℝ)*f x+(v:ℝ)*f y := by
    linarith [mul_le_mul_of_nonneg_right hu' (nn _ hx),
      mul_le_mul_of_nonneg_right hv' (nn _ hy),pos _ hx _ hy ne]
  exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) neg).not_gt
    ((add_pos_of_pos_of_nonneg left (add_nonneg e g)).trans_eq gain)

#print axioms separate_layer
#print axioms no_extra
end Graviterra.Four

