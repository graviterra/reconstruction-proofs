module
public import TetraStereo.Minimum
public import TetraStereo.TransformDefs

@[expose] public section
/-!
# Graviterra · Projective coordinates for removing a prescribed set of rays
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/
noncomputable section
namespace Graviterra.Sweep
open Finset Filter Module Graviterra.Capacity Graviterra.Facets
open scoped Classical
variable {D : Finset ℕ} {n d : ℕ} {b : ℕ → ↥D → ℤ} {j : ↥D}
set_option maxHeartbeats 1400000


abbrev Rest {D : Finset ℕ} (j : ↥D) := {t : ↥D // t ≠ j}

def elev (j : ↥D) (w : Rest j → ℕ) (s : ↥D → ℝ) : ℝ :=
  (∑ t : Rest j, (w t : ℝ) * s t.val) - s j

def liftAt (j : ↥D) (w : Rest j → ℕ) (x : Rest j → ℝ) (i : ↥D) : ℝ :=
  if h : i = j then -1 - eval x w else -x ⟨i,h⟩

def chartRow (b : ℕ → ↥D → ℤ) (j : ↥D) (w : Rest j → ℕ) (i : ℕ) (t : Rest j) : ℕ :=
  (b i t.val + (w t : ℤ) * b i j).toNat

def rhs (b : ℕ → ↥D → ℤ) (j : ↥D) (i : ℕ) : ℝ := -(b i j : ℝ)

variable {w : Rest j → ℕ} {x : Rest j → ℝ} {s : ↥D → ℝ}

lemma lift_rest (w : Rest j → ℕ) (x : Rest j → ℝ) (t : Rest j) :
    liftAt j w x t.val = -x t := dite_eq_right t.property

lemma elev_lift (w : Rest j → ℕ) (x : Rest j → ℝ) :
    elev j w (liftAt j w x) = 1 := by
  unfold elev
  simp_rw [lift_rest]
  simp [liftAt,eval,sum_neg_distrib]
  ring

lemma elev_scale (w : Rest j → ℕ) (s : ↥D → ℝ) (c : ℝ) :
    elev j w (c • s) = c * elev j w s := by
  simp only [elev,Pi.smul_apply,smul_eq_mul,mul_sub,mul_sum]
  congr 1
  exact sum_congr rfl fun t _ => mul_left_comm _ _ _

lemma lift_back (h : elev j w s = 1) :
    liftAt j w (fun t => -s t.val) = s := by
  ext i
  by_cases e : i = j
  · subst i
    unfold elev at h
    simp [liftAt,eval,sum_neg_distrib]
    linarith
  exact (lift_rest w _ ⟨i,e⟩).trans (neg_neg _)

lemma val_lift (i : ℕ) (ok : ∀ t : Rest j, 0 ≤ b i t.val + (w t : ℤ)*b i j) :
    valD b (liftAt j w x) i = rhs b j i - eval x (chartRow b j w i) := by
  unfold valD
  rw [Fintype.sum_eq_add_sum_subtype_ne _ j]
  simp_rw [lift_rest]
  rw [show liftAt j w x j = -1 - eval x w from dite_eq_left rfl]
  have h (t : Rest j) : (chartRow b j w i t : ℝ) = (b i t.val:ℝ) + w t * (b i j : ℝ) := by
    unfold chartRow
    exact_mod_cast Int.toNat_of_nonneg (ok t)
  simp only [rhs,eval,h,add_mul,sum_add_distrib,mul_sub,mul_sum,mul_neg,sum_neg_distrib]
  simp_rw [show ∀ t : Rest j, (w t:ℝ) * b i j * x t = b i j * (w t * x t) by intro t;ring]
  ring

lemma at_diag (diag : ∀ i : ↥D, b i i = 1)
    (off : ∀ i t : ↥D, i ≠ t → b i t = 0)
    (i : ↥D) (s : ↥D → ℝ) : valD b s i = s i := by
  unfold valD
  rw [sum_eq_single i]
  · simp [diag]
  · intro t _ h
    simp [off _ _ h.symm]
  · simp

lemma rest_row (diag : ∀ i : ↥D, b i i = 1)
    (off : ∀ i t : ↥D, i ≠ t → b i t = 0)
    (w : Rest j → ℕ) (t : Rest j) :
    chartRow b j w t.val = coord t := by
  ext u
  by_cases e : u = t
  · subst u
    simp [coord,chartRow,diag,off _ _ t.property]
  have ne : t.val ≠ u.val := fun h => e (Subtype.ext h.symm)
  simp [coord,chartRow,e,off _ _ ne,off _ _ t.property]

end Graviterra.Sweep
end
