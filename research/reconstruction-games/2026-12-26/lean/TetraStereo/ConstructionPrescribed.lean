module
public import TetraStereo.ConstructionPhysical
/-! Graviterra • simultaneous density of uniquely equalizing physical laws. -/
open Matrix Filter Topology
open Graviterra.Laws Graviterra.Absorption
namespace Graviterra.Construction
@[expose] public noncomputable section
variable {n : ℕ}

theorem close_law {Z : Type} [TopologicalSpace Z] (p : Z)
    (u : Index n → ℝ) (hu : ∀ i, 0 < u i) (hs : ∑ i, u i = 1)
    (w : Z → Index n → ℝ) (hw : w p = u) (hc : ∀ i, Continuous (fun z => w z i))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ z in 𝓝 p, ∀ i, 0 < w z i ∧ |w z i / (∑ j, w z j) - u i| < ε := by
  have hsum : Continuous (fun z => ∑ j, w z j) := by fun_prop
  simp only [Filter.eventually_all,Filter.eventually_and]
  intro i
  refine ⟨continuousAt_const.eventually_lt (hc i).continuousAt (by simpa [hw] using hu i),?_⟩
  have hdiv : ContinuousAt (fun z => w z i / (∑ j, w z j)) p :=
    (hc i).continuousAt.div hsum.continuousAt (by simp [hw,hs])
  exact (hdiv.sub continuousAt_const).abs.eventually_lt continuousAt_const (by simpa only [Pi.sub_apply,hw,hs,div_one,sub_self,abs_zero])

theorem row_cont {Z : Type} [TopologicalSpace Z] (X : Z → Vec n ℝ) (χ : Z → ℝ)
    (hx : Continuous X) (hc : Continuous χ) (i : Index n) :
    Continuous (fun z => unlift (X z) (χ z) i) := by
  cases i with
  | none => simp only [unlift];fun_prop
  | some j => by_cases h : j=0 <;> simp only [unlift,h,ite_true,ite_false] <;> fun_prop

theorem prescribed (α : ℝ) (ha : Irrational α) (hd : (minpoly ℚ α).natDegree = n+1+1)
    {u v : Index (n+1) → ℝ}
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) (hus : ∑ i, u i = 1) (hvs : ∑ i, v i = 1)
    {ε ρ : ℝ} (he : 0 < ε) (hp : 0 < ρ) :
    ∃ (B : Index (n+1) → Index (n+1) → ℚ) (x y : Index (n+1) → ℝ),
    (∀ j, j ≠ 0 → B (some j) (some j) = 0) ∧
    whole α B (physical 0) y ∧ whole α (tr B) (physical 0) x ∧
    Single α B (physical 0) y ∧ Single α (tr B) (physical 0) x ∧
    (∀ i, 0 < x i ∧ |x i / (∑ j, x j) - u i| < ε) ∧
    (∀ i, 0 < y i ∧ |y i / (∑ j, y j) - v i| < ε) ∧
    (∀ i j, |(B i j : ℝ) - α * (physical 0 i j : ℝ)| < ρ) ∧
    0 < B none none - B none (some 0) - B (some 0) none + B (some 0) (some 0) := by
  let X := agg (pack 0 u)
  let Y := agg (pack 0 v)
  let χ := pack 0 u none
  let ψ := pack 0 v none
  let p : Output (n+1) := ((α • mask (n+1) ℝ,0,0,0),X,χ,Y,ψ)
  let row := fun q : Output (n+1) => unlift q.2.1 q.2.2.1
  let col := fun q : Output (n+1) => unlift q.2.2.2.1 q.2.2.2.2
  have hrow := close_law p u hu hus row (unlift_pack u)
    (row_cont _ _ (by fun_prop) (by fun_prop)) he
  have hcol := close_law p v hv hvs col (unlift_pack v)
    (row_cont _ _ (by fun_prop) (by fun_prop)) he
  have hh : ∀ᶠ q in 𝓝 p, ∀ i j, |reward q.1 i j - α * (physical 0 i j : ℝ)| < ρ := by
    simp only [Filter.eventually_all]
    intro i j
    have hc : Continuous (fun q : Output (n+1) => |reward q.1 i j - α * (physical 0 i j : ℝ)|) := by
      simp only [reward];fun_prop
    apply hc.continuousAt.eventually_lt continuousAt_const
    simp [reward,p,physical,mask,coarse]
    split <;> simpa
  obtain ⟨V,hV,hop,hmem⟩ := mem_nhds_iff.mp (hrow.and (hcol.and hh))
  obtain ⟨q,X',Y',hq,hl,hL,hr,hel⟩ := dense_law α ha hd (aggregate_pos 0 hu) (aggregate_pos 0 hv)
    χ ψ V hop (hop.mem_nhds hmem)
  let z := exposePoint (liftAux q,X',Y')
  obtain ⟨hx',hy',hw⟩ := hV hq
  obtain ⟨hz,h₁,h₂,h₃,h₄⟩ := point_support hd q X' Y' hl.ne' hL hr hel (row z) (col z)
    (fun i => (hx' i).1) (fun i => (hy' i).1) rfl rfl
  refine ⟨compiled q,row z,col z,hz,h₁,h₂,h₃,h₄,hx',hy',fun i j => ?_,?_⟩
  · rw [← reward_cast q X' Y'];exact hw i j
  · rw [← mixed_difference,transform_compiled];simpa [assemble,extQ,augment] using hl

