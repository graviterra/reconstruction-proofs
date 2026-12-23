module
public import TetraStereo.Gaussian.AbstractPaths

/-!
# Graviterra · Projected scores and exact onset

Michael J Reale, Ph.D. and ChatGPT Astra (AI)
-/

@[expose] public section
noncomputable section
namespace Graviterra.General.Reach

variable {I : Type*} {W : Type} [Zero W] {X : W → W}

/-- A linear readout L on experiment i, with a second experiment j
recording the restriction of that same test to ker L. -/
structure Readout (F : I → Experiment) (width : I → ℕ) (i j : I) where
  D : Type
  [group : AddCommGroup D]
  O : Rank D
  L : (F i).E →+ D
  linear : Linear (F i).M O L
  size : width j = width i
  restricted : (F j).input = (F i).N.r (((F i).P ⊓ L.ker).map (F i).B)
  mark : (F j).score (F j).T =
    (F i).M.r (success ((F i).P ⊓ L.ker) (F i).B (F i).A (F i).T)
  reference : (F j).score (F j).U =
    (F i).M.r (success ((F i).P ⊓ L.ker) (F i).B (F i).A (F i).U)

attribute [instance] Readout.group

variable {C : Columns W X} {F : I → Experiment} {width : I → ℕ} {i j : I}

def Readout.value (R : Readout F width i j) (f : (F i).V →+ (F i).V) :=
  R.O.r ((success (F i).P (F i).B (F i).A f).map R.L)

theorem cutoff (paths : Paths C F width) (unary : Unary C F) (q : ℝ) :
    optimum C q = 0 ↔ q * rate F ≤ 1 := by
  rcases le_total q 1 with h|h
  · have h₁ := (optimal F).2 (unit_feasible F)
    have h₂ := mul_le_mul_of_nonneg_right h (optimal F).1.1
    rw [one_mul] at h₂
    exact iff_of_true (C.ladder.flat h) (h₂.trans h₁)
  refine ⟨fun e => (dual F q (zero_lt_one.trans_le h)).mpr ?_,unary.reverse h⟩
  intro k
  have a := paths.forward k h
  rw [e,mul_zero] at a
  exact sub_nonpos.mp a

lemma Readout.scores (R : Readout F width i j) :
    R.value (F i).T - R.value (F i).U = (F i).wins - (F j).wins := by
  have split (f : (F i).V →+ (F i).V) (h : f = (F i).T ∨ f = (F i).U) :
      (F i).score f = R.value f +
        (F i).M.r (success ((F i).P ⊓ R.L.ker) (F i).B (F i).A f) := by
    have k : (F i).M.good (success (F i).P (F i).B (F i).A f) :=
      (F i).M.meet (F i).p ((F i).linear f h).kernel
    have eq := R.linear.nullity k
    unfold success at eq
    rw [inf_right_comm] at eq
    exact eq
  linarith only [split (F i).T (.inl rfl),split (F i).U (.inr rfl),
    (F i).increment,(F j).increment,R.mark,R.reference]

theorem estimate (h : Paths C F width) (R : Readout F width i j) {q : ℝ} (hq : 1 ≤ q) :
    q * |R.value (F i).T - R.value (F i).U| ≤ (F i).input + width i * optimum C q := by
  have m : (F j).input ≤ (F i).input := by
    rw [R.restricted]
    exact (F i).N.mono
      ((F i).b.image ((F i).M.meet (F i).p R.linear.kernel))
      ((F i).b.image (F i).p) (AddSubgroup.map_mono inf_le_left)
  have a := h.forward i hq
  have b := h.forward j hq
  rw [R.size] at b
  have q₀ := zero_le_one.trans hq
  rw [R.scores,show q * |(F i).wins - (F j).wins| = |q * ((F i).wins - (F j).wins)| by
    rw [abs_mul,abs_of_nonneg q₀]]
  refine abs_le.mpr ⟨?_,?_⟩
  · linarith only [b,m,(F j).bounded.2.2,mul_nonneg q₀ (F i).bounded.1]
  linarith only [a,(F i).bounded.2.2,mul_nonneg q₀ (F j).bounded.1]

#print axioms cutoff
#print axioms estimate
end Graviterra.General.Reach
end
