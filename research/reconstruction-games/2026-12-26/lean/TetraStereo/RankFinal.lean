module
public import TetraStereo.RankShift
public import TetraStereo.RankFourier

@[expose] public section
/-!
# Graviterra · Elimination of all nonconstant clone modes

Michael J Reale, Ph.D. and ChatGPT Astra (AI)

Independent translations of the diagonal blocks suffice.
The off-diagonal words need no nonconstancy hypothesis.
-/
namespace Graviterra.Rank

theorem choose {p n : ℕ} [Fact p.Prime] (K : IntermediateField ℚ ℝ)
    (hirr : Irreducible (Polynomial.cyclotomic p K))
    (W : Fin n → Fin n → ZMod p → ℝ)
    (hm : ∀ i j a, W i j a ∈ K) (hne : ∀ i, ∃ a b, W i i a ≠ W i i b) :
    ∃ s : Fin n → Fin n → ZMod p, ∀ v : Fin n × ZMod p → ℝ,
      (∀ i k, ∑ j, ∑ l, W i j (k + l + s i j) * v (j,l) = 0) →
        ∀ j l, v (j,l) = v (j,0) := by
  let A := fun (k : ZMod p) (i j : Fin n) (t : ZMod p) =>
    mode k (W i j) * chi (-(k * (if i = j then t else 0)))
  have hd : ∀ k, k ≠ 0 → ∀ i, Function.Injective (A k i i) := by
    intro k hk i r t h
    have hne' := mode_ne_zero K hirr k hk (W i i) (hm i i) (hne i)
    simp only [A,ite_true] at h
    exact mul_left_cancel₀ hk (neg_inj.mp (chi_inj (mul_left_cancel₀ hne' h)))
  obtain ⟨s,hs⟩ := diagonal A hd (by intro k i j h r t; simp [A,h])
  let t := fun (i j : Fin n) => if i = j then s i else 0
  refine ⟨t, fun v hv j l => constant_of_vanishing (fun a => v (j,a)) ?_ l⟩
  intro k hk
  have hh := hs (-k) (neg_ne_zero.mpr hk)
    (fun i => mode (- -k) (fun a => v (i,a))) (modes W t v hv (-k)) j
  simpa only [neg_neg] using hh

end Graviterra.Rank
