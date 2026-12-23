module
public import TetraStereo.Contacts
public import Mathlib.MeasureTheory.Group.GeometryOfNumbers
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
@[expose] public section
/-!
# Graviterra · Quotient geometry of a first win
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/
noncomputable section
open Set Metric
namespace Graviterra.FirstWin
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {L : AddSubgroup E} [DiscreteTopology L]
  {V : Set E} {q : E} {c : E →ₗ[ℝ] ℝ} {h : E → E →ₗ[ℝ] ℝ}

open MeasureTheory Module Filter Topology

abbrev grid (n : ℕ) := (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin n)))).toAddSubgroup
variable {n : ℕ} {π : E →ₗ[ℝ] (Fin n → ℝ)}


private theorem unit_measure (n : ℕ) :
    volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin n))) = 1 := by
  rw [ZSpan.fundamentalDomain_pi_basisFun,volume_pi,Measure.pi_pi]
  simp

/-- A lattice point on a nonzero ray cannot be extended radially while
remaining in the projected slab. -/
theorem boundary (a : Configuration L V q c h) (p : Projection q π)
    {x : E} (hx : x ∈ slab V h) (ix : π x ∈ π '' (L : Set E)) (nx : π x ≠ 0) :
    π x ∉ interior (π '' slab V h) := by
  obtain ⟨v,w,_⟩ := lift_contacts a p hx ix nx
  intro inside
  have ev : ∀ᶠ (r : ℝ) in 𝓝 1, r • π x ∈ interior (π '' slab V h) :=
    ((continuous_id.smul continuous_const : Continuous (fun r : ℝ => r • π x)).tendsto 1).eventually
      (isOpen_interior.eventually_mem (by simpa using inside))
  obtain ⟨r,gt,mem⟩ := ev.exists_gt
  obtain ⟨z,hz,ez⟩ := interior_subset mem
  obtain ⟨s,es⟩ := p.fiber (r • x) z (by rw [map_smul,ez])
  have hw := (a.support _ w).1
  rw [map_sub,(a.support _ w).2.1] at hw
  have low := (hz x v).1
  have high := (hz (q-x) w).2
  rw [es,map_add,map_smul,map_smul,(a.support _ v).1,(a.support _ v).2.1] at low
  rw [es,map_add,map_smul,map_smul,(a.support _ w).2.1] at high
  simp only [smul_eq_mul] at low high
  nlinarith

/-- Volume is normalized so the projected lattice has covolume one.
The estimate holds for the larger body cut out by the exposing strips. -/
theorem volume_slab (a : Configuration L V q c h) (p : Projection q π)
    (lattice : π '' (L : Set E) = (grid n : Set (Fin n → ℝ))) :
    volume (π '' slab V h) ≤ 2 ^ n := by
  let B := π '' slab V h
  have conv : Convex ℝ B := by
    apply Convex.linear_image
    intro x hx y hy u v hu hv e w hw
    simp only [map_add,map_smul,smul_eq_mul]
    exact ⟨add_nonneg (mul_nonneg hu (hx w hw).1) (mul_nonneg hv (hy w hw).1),
      by nlinarith [(hx w hw).2,(hy w hw).2]⟩
  have sym : ∀ y ∈ B, -y ∈ B := by
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨q-x,?_,by rw [map_sub,p.axis,zero_sub]⟩
    intro v hv
    rw [map_sub,(a.support _ hv).2.1]
    constructor <;> linarith [hx v hv]
  have sy : ∀ y ∈ interior B, -y ∈ interior B := by
    intro y hy
    apply mem_interior_iff_mem_nhds.mpr
    have neg : Tendsto (fun z => -z) (𝓝 (-y)) (𝓝 y) := by
      simpa using (continuous_neg.tendsto (-y))
    exact (neg.eventually (isOpen_interior.eventually_mem hy)).mono
      (fun z hz => by change z ∈ B; simpa only [neg_neg] using sym _ (interior_subset hz))
  by_contra! le
  have vol : volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin n))) *
      2 ^ finrank ℝ (Fin n → ℝ) < volume (interior B) := by
    rw [unit_measure,one_mul,finrank_pi,Fintype.card_fin,
      measure_interior_of_null_frontier (conv.addHaar_frontier volume)]
    exact le
  let : Countable (grid n) := inferInstanceAs (Countable (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin n)))))
  obtain ⟨z,ne,hz⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
    (ZSpan.isAddFundamentalDomain' (Pi.basisFun ℝ (Fin n)) volume) sy conv.interior vol
  have iz : z.val ∈ π '' (L : Set E) := lattice.symm ▸ z.property
  obtain ⟨x,hx,ex⟩ := interior_subset hz
  exact boundary a p hx (by rw [ex];exact iz) (by rw [ex];exact fun e => ne (Subtype.ext e))
    (by rw [ex];exact hz)

theorem volume_body (a : Configuration L V q c h) (p : Projection q π)
    (lattice : π '' (L : Set E) = (grid n : Set (Fin n → ℝ))) (K : Set E)
    (weak : ∀ v ∈ V, ∀ x ∈ K, 0 ≤ h v x) :
    volume (body q K π) ≤ 2 ^ n := by
  apply le_trans _ (volume_slab a p lattice)
  apply measure_mono
  apply image_mono
  rintro x ⟨hx,hy⟩ v hv
  have t := weak v hv _ hy
  rw [map_sub,(a.support v hv).2.1] at t
  exact ⟨weak v hv x hx,by linarith⟩

/-- Strict packing estimate in quotient coordinates. -/
theorem compact_packing [NeZero n] (Z : Set (Fin n → ℝ))
    (conv : Convex ℝ Z) (comp : IsCompact Z) (sym : ∀ x ∈ Z, -x ∈ Z)
    (avoid : ∀ x ∈ Z, x ∈ grid n → x = 0) : volume Z < 2 ^ n := by
  by_contra! le
  have vol : volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin n))) *
      2 ^ finrank ℝ (Fin n → ℝ) ≤ volume Z := by
    rw [unit_measure,one_mul,finrank_pi,Fintype.card_fin]
    exact le
  let : Countable (grid n) := inferInstanceAs (Countable (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin n)))))
  obtain ⟨z,ne,hz⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_le_measure
    (ZSpan.isAddFundamentalDomain' (Pi.basisFun ℝ (Fin n)) volume) sym conv comp vol
  exact ne (Subtype.ext (avoid _ hz z.property))

end Graviterra.FirstWin
