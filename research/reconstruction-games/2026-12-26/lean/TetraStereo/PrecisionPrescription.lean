module
public import TetraStereo.PrecisionWindow
/-! Graviterra · Arithmetic precision for simultaneous law prescription. -/
@[expose] public noncomputable section
open Matrix Finset Filter Topology
open scoped Classical
namespace Graviterra.Construction.Precision
open Graviterra.Absorption.Small
variable {n k m : ℕ} {ε : ℝ}

open Graviterra.Absorption Graviterra.Laws

def Window (α : ℝ) (u v : Index n → ℝ) (ρ τ : ℝ) (D : ℕ) :=
  0 < D ∧ ∃ (B : Index n → Index n → ℚ) (x y : Index n → ℝ),
    (∀ j, j ≠ 0 → B (some j) (some j) = 0) ∧
    whole α B (physical 0) y ∧ whole α (tr B) (physical 0) x ∧
    Single α B (physical 0) y ∧ Single α (tr B) (physical 0) x ∧
    (∀ i, 0 < x i ∧ |x i / (∑ j, x j) - u i| < τ) ∧
    (∀ i, 0 < y i ∧ |y i / (∑ j, y j) - v i| < τ) ∧
    (∀ i j, |(B i j : ℝ) - α * (physical 0 i j : ℝ)| < ρ) ∧
    (∀ i j, Den D (B i j))

theorem Window.enlarge {α ρ τ σ : ℝ} {u v : Index n → ℝ} {D : ℕ}
    (h : Window α u v ρ τ D) (ht : τ ≤ σ) : Window α u v ρ σ D := by
  obtain ⟨p,B,x,y,a,b,c,d,e,hx,hy,j,k⟩ := h
  exact ⟨p,B,x,y,a,b,c,d,e,fun i => ⟨(hx i).1,(hx i).2.trans_le ht⟩,
    fun i => ⟨(hy i).1,(hy i).2.trans_le ht⟩,j,k⟩

theorem path_bound (α : ℝ) (ha : Irrational α) (hd : (minpoly ℚ α).natDegree = n+1+1)
    {u v : Index (n+1) → ℝ}
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) (hus : ∑ i, u i = 1) (hvs : ∑ i, v i = 1)
    :
    ∃ (K : ℕ) (N : ℝ), 1 ≤ N ∧ ∀ᶠ a in 𝓝[>] (0:ℝ),
    ∃ D, Window α u v (a * N) a D ∧ (D:ℝ) ≤ (a⁻¹)^K := by
  let X := agg (pack 0 u)
  let Y := agg (pack 0 v)
  let χ := pack 0 u none
  let ψ := pack 0 v none
  obtain ⟨N,T,F,G,hN,ht,hf,hg,h⟩ := curve α ha hd (aggregate_pos 0 hu) (aggregate_pos 0 hv) χ ψ
  let c : Vec (n+1) ℚ := fun i => -(minpoly ℚ α).coeff i.val
  obtain ⟨K,hK⟩ := data_scale ht hf hg c X Y
  refine ⟨K,N+1,by linarith,?_⟩
  filter_upwards [h,hK,normalization hu hus,normalization hv hvs,self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (zero_lt_one' ℝ))]
    with a h hk hx hy ha' hb
  change 0 < a at ha'
  obtain ⟨ho,hf',hr,hc',hleg,hfx,hgy,hreward⟩ := h
  obtain ⟨B,hw,hw',hc,hob,hX,hY,hp,hl⟩ := hk
  obtain ⟨q,L,R,D,pos,small,den,ne,leg,hR,hL,h₁,h₂,h₃⟩ :=
    approximatePoint hc (hob ho) hf' hX hY hr hc' hleg hp hl
  rw [show -(F a ⬝ᵥ X) = χ from hfx,show unlift X χ = u from unlift_pack u] at h₁
  rw [show -(G a ⬝ᵥ Y) = ψ from hgy,show unlift Y ψ = v from unlift_pack v] at h₂
  let u' := unlift L (-(castv q.2.1 ⬝ᵥ L))
  let v' := unlift R (-(castv q.2.2.1 ⬝ᵥ R))
  have hu' := hx u' (fun i => (h₁ i).trans hw')
  have hv' := hy v' (fun i => (h₂ i).trans hw')
  obtain ⟨hz,hp₁,hp₂,hp₃,hp₄⟩ := point_support hd q L R ne leg hR hL u' v'
    (fun i => (hu' i).1) (fun i => (hv' i).1) rfl rfl
  refine ⟨D,⟨pos,compiled q,u',v',hz,hp₁,hp₂,hp₃,hp₄,hu',hv',?_,den⟩,small.trans hw.le⟩
  intro i j
  have H := (h₃ i j).trans hw'
  have E := hreward i j
  rw [abs_sub_comm] at H
  exact (abs_sub_le _ _ _).trans_lt (add_lt_add_of_le_of_lt H E |>.trans_le (by nlinarith))

end Graviterra.Construction.Precision
