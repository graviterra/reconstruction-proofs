module
public import TetraStereo.Partition
public import TetraStereo.RealRows
public import TetraStereo.Generic

@[expose] public section
/-!
# Graviterra · The vertex upper bound for arbitrary real halfspaces
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/
noncomputable section
namespace Graviterra.LinearBound
open Finset Graviterra.Cyclic
open scoped Classical
variable {D : Type} [Fintype D] [Nontrivial D]
set_option maxHeartbeats 1200000

theorem real_bound (K : Type) [Fintype K] (a : K → D → ℝ) (G : K → ℝ)
    (V : Finset (D → ℝ)) (vertices : (V : Set (D → ℝ)) ⊆
      ({x : D → ℝ | ∀ w, (∑ j, a w j * x j) ≤ G w} : Set _).extremePoints ℝ) :
    V.card ≤ F (Fintype.card D) (Fintype.card K) := by
  rcases V.eq_empty_or_nonempty with e|⟨x,hx⟩
  · simp [e]
  obtain ⟨c,inj⟩ := generic V
  let q := fun i : V => ∑ j, c j * i.val j
  let A := fun (i : V) (k : K) => dot (a k) i.val
  have onto : Function.Surjective (U a) := by
    intro r
    obtain ⟨z,h,_,_⟩ := sparse a G x r (vertices hx)
    exact ⟨z,h⟩
  choose v eq cost hits using fun i : V => sparse a G i.val c (vertices i.property)
  have below (i k) : A i k ≤ G k := (vertices i.property).1 k
  have formula (i : V) (x : D → ℝ) :
      (∑ j, c j * x j) = ∑ w, v i w * dot (a w) x := by
    rw [←eval_U,eq]
  obtain ⟨pos,neg,extra⟩ := Graviterra.Ties.triangular false A G v q (A ⟨x,hx⟩)
    (v ⟨x,hx⟩) (q ⟨x,hx⟩) below (by simp) hits (by simp)
    (fun i j => formula i j.val) (fun i => formula i x) (by simp)
  have h := Graviterra.Ties.fiber_count false
    (Fintype.one_lt_card_iff_nontrivial.mpr ‹Nontrivial D›)
    _ onto c q inj v eq cost (v ⟨x,hx⟩) (by simp) pos neg extra
  simpa only [Fintype.card_coe,show false.toNat = 0 by decide,add_zero] using h

#print axioms real_bound
end Graviterra.LinearBound
end

