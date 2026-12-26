module
public import TetraStereo.ScaleModel
public import TetraStereo.ContrastGrowth
/-! Graviterra · Simultaneous sharp contrast and law prescription. -/
open Matrix Filter Topology Finset Graviterra.Laws Graviterra.Absorption
open scoped Classical
@[expose] public noncomputable section
namespace Graviterra.Construction
variable {n : ℕ}
theorem sharp_prescription (α : ℝ) (ha : Irrational α) (hd : (minpoly ℚ α).natDegree = n+1+1)
    {u v : Index (n+1) → ℝ}
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) (hus : ∑ i, u i = 1) (hvs : ∑ i, v i = 1)
    {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℝ, 0 < N ∧ ∀ᶠ a in 𝓝[>] (0:ℝ),
    ∃ (B : Index (n+1) → Index (n+1) → ℚ) (x y : Index (n+1) → ℝ),
    (∀ j, j ≠ 0 → B (some j) (some j) = 0) ∧
    whole α B (physical 0) y ∧ whole α (tr B) (physical 0) x ∧
    Single α B (physical 0) y ∧ Single α (tr B) (physical 0) x ∧
    (∀ i, 0 < x i ∧ |x i / (∑ j, x j) - u i| < ε) ∧
    (∀ i, 0 < y i ∧ |y i / (∑ j, y j) - v i| < ε) ∧
    (∀ i j, |(B i j : ℝ) - α * (physical 0 i j : ℝ)| < a * N) ∧
    a^(n+2)/2 < (transform 0 B none none:ℝ) := by
  let X := agg (pack 0 u)
  let Y := agg (pack 0 v)
  let χ := pack 0 u none
  let ψ := pack 0 v none
  obtain ⟨N,hN,h⟩ := scaled_law α ha hd (aggregate_pos 0 hu) (aggregate_pos 0 hv) χ ψ
  refine ⟨N,hN,?_⟩
  filter_upwards [h,self_mem_nhdsWithin] with a h ha'
  have ht : 0 < a := ha'
  obtain ⟨T,F,G,ho,hf,hr,hc',hleg,hfx,hgy,hreward⟩ := h
  let l := a^(n+2)
  let s : Point (n+1) := ((mask (n+1) ℝ*T,F,G,l),X,Y)
  let p := exposePoint s
  let row := fun q : Output (n+1) => unlift q.2.1 q.2.2.1
  let col := fun q : Output (n+1) => unlift q.2.2.2.1 q.2.2.2.2
  have hrow := close_law p u hu hus row (by simp only [p,s,exposePoint,row]; rw [show -(F ⬝ᵥ X) = χ from hfx];exact unlift_pack u)
    (row_cont _ _ (by fun_prop) (by fun_prop)) he
  have hcol := close_law p v hv hvs col (by simp only [p,s,exposePoint,col]; rw [show -(G ⬝ᵥ Y) = ψ from hgy];exact unlift_pack v)
    (row_cont _ _ (by fun_prop) (by fun_prop)) he
  have hh : ∀ᶠ q in 𝓝 p, ∀ i j, |reward q.1 i j - α * (physical 0 i j : ℝ)| < a * N := by
    simp only [Filter.eventually_all]
    intro i j
    have hc : Continuous (fun q : Output (n+1) => |reward q.1 i j - α * (physical 0 i j : ℝ)|) := by
      simp only [reward];fun_prop
    apply hc.continuousAt.eventually_lt continuousAt_const
    exact hreward i j
  have hres : ∀ᶠ z in 𝓝 s, l/2 < z.1.2.2.2 :=
    continuousAt_const.eventually_lt (by fun_prop : ContinuousAt (fun z : Point (n+1) => z.1.2.2.2) s)
      (half_lt_self (by unfold l; positivity))
  have hvv := (expose_cont.continuousAt (x := s)).tendsto.eventually
    (hrow.and (hcol.and hh))
  obtain ⟨q,X',Y',⟨hq,hle⟩,hL,hR,hel⟩ := augmented_density _ ho hf α X Y
    hr hc' F G l hleg _ (hvv.and hres)
  change l/2 < (q.2.2.2:ℝ) at hle
  have hl : 0 < q.2.2.2 := by
    have : (0:ℝ) < q.2.2.2 := lt_trans (by unfold l; positivity) hle
    exact_mod_cast this
  let z := exposePoint (liftAux q,X',Y')
  obtain ⟨hx',hy',hw⟩ := hq
  obtain ⟨hz,h₁,h₂,h₃,h₄⟩ := point_support hd q X' Y' hl.ne' hL hR hel (row z) (col z)
    (fun i => (hx' i).1) (fun i => (hy' i).1) rfl rfl
  refine ⟨compiled q,row z,col z,hz,h₁,h₂,h₃,h₄,hx',hy',fun i j => ?_,?_⟩
  · rw [← reward_cast q X' Y'];exact hw i j
  · rw [transform_compiled]
    simpa [assemble,extQ,augment] using hle

end Graviterra.Construction

