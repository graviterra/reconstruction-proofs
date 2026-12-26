module
public import TetraStereo.ConstructionDegree
/-!
Graviterra • the exceptional shifted trace cannot be a conjugate difference.
The proof maximizes displacement on the finite root set.
-/
open Polynomial
namespace Graviterra.Construction
@[expose] public noncomputable section

theorem affine_displacement (n : ℕ) (hn : 2 ≤ n) (q : ℚ) (S : Finset ℂ)
    (hS : ∀ x ∈ S, (q:ℂ)-n*x ∈ S) (z : ℂ) (hz : z ∈ S) :
    (q:ℂ) - n*z = z := by
  let f : ℂ → ℂ := fun x => (q:ℂ) - n*x
  obtain ⟨x,hx,hm⟩ := S.exists_max_image (fun y => ‖f y - y‖) ⟨z,hz⟩
  have h := hm (f x) (hS x hx)
  have he : f (f x) - f x = (n:ℂ)*(x - f x) := by unfold f; ring
  rw [he,norm_mul, Complex.norm_natCast,norm_sub_rev] at h
  have hn' : (1:ℝ) < n := by exact_mod_cast hn
  have ht := hm z hz
  change f z = z
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (f z - z)]))

theorem affine_exclusion (n : ℕ) (hn : 2 ≤ n) (q : ℚ) (α : ℝ) (ha : Irrational α)
    (halg : IsAlgebraic ℚ α) :
    (overC (minpoly ℚ α)).eval ((q:ℂ) - n*(α:ℂ)) ≠ 0 := by
  intro h
  let p := minpoly ℚ α
  let L : ℚ[X] := C q - C (n:ℚ)*X
  have hp : Polynomial.aeval α (p.comp L) = 0 := by
    rw [aeval_comp]
    apply Complex.ofReal_injective
    rw [←eval_real,Complex.ofReal_zero]
    simpa [L,p] using h
  have hd : p ∣ p.comp L := minpoly.dvd ℚ α hp
  let S := (overC p).roots.toFinset
  have hm (z : ℂ) : z ∈ S ↔ Polynomial.aeval z p = 0 := by
    have hne : overC p ≠ 0 := ((minpoly.monic halg.isIntegral).map _).ne_zero
    rw [show S = _ from rfl,Multiset.mem_toFinset,mem_roots hne,IsRoot.def,overC_aeval]
  have hs (z : ℂ) (hz : z ∈ S) : (q:ℂ) - n*z ∈ S := by
    have hh := aeval_eq_zero_of_dvd_aeval_eq_zero hd ((hm z).mp hz)
    rw [aeval_comp] at hh
    apply (hm _).mpr
    simpa [L] using hh
  have hα : (α:ℂ) ∈ S := by
    rw [hm,← overC_aeval, eval_real,show p = _ from rfl,minpoly.aeval,Complex.ofReal_zero]
  have he := congrArg Complex.re (affine_displacement n hn q S hs α hα)
  simp at he
  apply ha
  refine ⟨q/((n:ℚ)+1),?_⟩
  push_cast
  rw [div_eq_iff (by positivity)]
  linarith

