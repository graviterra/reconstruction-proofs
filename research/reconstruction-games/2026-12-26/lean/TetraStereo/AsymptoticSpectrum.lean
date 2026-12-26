module
public import TetraStereo.AsymptoticRobust
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
@[expose] public noncomputable section
open Module Finset Matrix Filter Topology
open scoped Classical IntermediateField
namespace Graviterra.Cost
open Transfer Absorption
variable {I J : Type} [Fintype I] [Fintype J]
variable {r c μ δ η s : ℝ} {n h d : ℕ}

open Capped Capped.Peel Endpoint
variable {V : Type} [Fintype V] {C : Set V → Set V} {i : V} {A : Set V}
variable {W : ℝ → ℕ}

/-- Equation (8) together with actual closure, threshold, exact least
budget, charged layers, limiting program and both one-sided error rates. -/
def SharpSpectrum (r : ℝ) (h : ℕ) (c : ℝ) :=
  ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (C : Set (Option I) → Set (Option I)) (W : ℝ → ℕ),
    Closed C ∧
    (∀ t : ℝ, 0 ≤ t → ((∃ k, Double.Guarantee C t k) ↔ t < r)) ∧
    (∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ k, Double.Guarantee C (r-δ) k ↔ W δ ≤ k) ∧
    Tendsto (fun δ => δ^h*(W δ:ℝ)) (𝓝[>] (0:ℝ)) (𝓝 c) ∧
    (let A : Set (Option I) := Set.range some
     let P := plus A (C:=C) (i:=none)
     let N := minus A (C:=C) (i:=none)
     Run P N r Set.univ h ∧ Leading P N r h c) ∧
    (∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ δ in 𝓝[>] (0:ℝ),
      c-B*δ ≤ δ^h*(W δ:ℝ) ∧ normalizedError r c h W δ ≤ B) ∧
    0 < limsup (normalizedError r c h W) (𝓝[>] (0:ℝ))

theorem SharpRealized.full (H : SharpRealized r h c) (hr : 0 < r) (hc : c ≠ 0) :
    SharpSpectrum r h c := by
  obtain ⟨I,_,_,C,W,cl,cut,least,lim,ρ,hρ,sp⟩ := H
  obtain ⟨run,lead,rate⟩ := closure_rates (A:=Set.range some) (i:=none)
    cl hr hc cut least lim
  refine ⟨I,inferInstance,inferInstance,C,W,cl,cut,least,lim,⟨run,lead⟩,rate,?_⟩
  obtain ⟨B,_,bd⟩ := rate
  have bdd : IsBoundedUnder (· ≤ ·) (𝓝[>] (0:ℝ)) (normalizedError r c h W) :=
    ⟨B,bd.mono fun _ z => z.2⟩
  refine hρ.trans_le (le_limsup_of_frequently_le ?_ bdd)
  refine (sp.and_eventually (small_delta hr)).mono ?_
  rintro δ ⟨large,hd⟩
  rw [normalized_eq hd.1,le_div_iff₀ (Real.rpow_pos_of_pos hd.1 _)]
  exact le_trans (by linarith) (le_abs_self _)

/-- The upper error exponent cannot be improved at **any** admissible
triple, even if all other labels have to be rivals. -/
theorem sharp_spectrum (hr : 0 < r) (hc : c ≠ 0) :
    SharpSpectrum r h c ↔ IsAlgebraic ℚ r ∧ 0 < h ∧ 0 < c ∧ c ∈ ℚ⟮r⟯ ∧
      (h = 1 → 1+r < c ∨ (c = 1+r ∧ ∃ q : ℚ, (q:ℝ) = r)) := by
  constructor
  · rintro ⟨I,_,_,C,W,cl,cut,least,lim,_⟩
    exact necessary (A:=Set.range some) (i:=none) cl hr hc cut W least lim
  rintro ⟨alg,hh,hpos,mem,bound⟩
  exact (sharp_prescription hr alg hh hpos mem bound).full hr hc


end Graviterra.Cost
