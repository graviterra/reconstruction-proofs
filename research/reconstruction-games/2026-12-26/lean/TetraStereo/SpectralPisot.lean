module
public import TetraStereo.SpectralPath

/-! # Graviterra. Other algebraic conjugates lie strictly inside the disk -/
@[expose] public section
noncomputable section
namespace Graviterra.Spectral
open Polynomial IntermediateField

variable {n l : ℕ} {t : ℝ}

def equation {K : Type*} [Field K] (n l : ℕ) (x : K) :=
  1 - n*x - x*(x*geom (-x) l)

theorem equation_map {K L : Type*} [Field K] [Field L] (f : K →+* L) (n l : ℕ) (x : K) :
    f (equation n l x) = equation n l (f x) := by
  simp only [equation,map_sub,map_mul,map_one,map_natCast,geom_map,map_neg]

theorem Endpoint.integral (g : Endpoint n l t) : IsIntegral ℚ t⁻¹ := by
  apply minpoly.ne_zero_iff.mp
  intro he
  have hd := (endpoint_degree g.size g.pos g.eq).2
  simp [he] at hd

theorem Endpoint.other (g : Endpoint n l t) (z : ℂ)
    (hz : aeval z (minpoly ℚ t⁻¹) = 0) (hlarge : 1 ≤ ‖z‖) : z = (t⁻¹:ℝ) := by
  let u := AdjoinSimple.gen ℚ t⁻¹
  let f := (algHomAdjoinIntegralEquiv ℚ g.integral (K:=ℂ)).symm
    ⟨z,mem_aroots.mpr ⟨minpoly.ne_zero g.integral,hz⟩⟩
  have hf : f u = z := algHomAdjoinIntegralEquiv_symm_apply_gen _ _ _
  let φ := (ℚ⟮t⁻¹⟯).val.toRingHom
  have hφ : φ u = t⁻¹ := rfl
  have ht : equation n l u⁻¹ = 0 := by
    apply (ℚ⟮t⁻¹⟯).val.injective
    change φ _ = φ _
    rw [equation_map, map_inv₀, hφ, inv_inv, map_zero]
    exact g.eq
  have hne : -u⁻¹ ≠ 1 := by
    intro he
    have hh := congrArg φ he
    rw [map_neg,map_inv₀,hφ,inv_inv,map_one] at hh
    linarith [g.pos]
  have he : equation n l z⁻¹ = 0 := by
    have hh := congrArg f.toRingHom ht
    rw [equation_map,map_inv₀,map_zero] at hh
    change equation n l (f u)⁻¹ = 0 at hh
    rwa [hf] at hh
  have hn : -z⁻¹ ≠ 1 := by
    rw [←hf,←map_inv₀,←map_neg,←f.map_one]
    exact fun h => hne (f.injective h)
  have he' : equation n l (t:ℂ) = 0 := by
    have h := congrArg Complex.ofRealHom (show equation n l t = 0 from g.eq)
    rw [equation_map,map_zero] at h
    exact h
  have hm := endpoint_complex_unique g.size (z := -z⁻¹) (w := -(t:ℂ))
    (by rw [norm_neg,norm_inv]; exact inv_le_one_of_one_le₀ hlarge)
    (by simpa [abs_of_pos g.pos] using g.small.le)
    (by rw [neg_neg]; exact he)
    (by rw [neg_neg]; exact he')
    hn (by intro h; have H := congrArg Complex.re h; simp at H; linarith [g.pos])
  rw [neg_inj] at hm
  rw [Complex.ofReal_inv,←hm,inv_inv]

end Graviterra.Spectral
