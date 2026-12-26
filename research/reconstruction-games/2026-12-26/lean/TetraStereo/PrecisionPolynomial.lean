module
public import TetraStereo.PrecisionPrescription
/-! Graviterra · Arithmetic precision for simultaneous law prescription. -/
@[expose] public noncomputable section
open Matrix Finset Filter Topology
open scoped Classical
namespace Graviterra.Construction.Precision
open Graviterra.Absorption.Small
variable {n k m : ℕ} {ε : ℝ}

open Graviterra.Absorption Graviterra.Laws
variable {α : ℝ} {u v : Index (n+1) → ℝ}

theorem poly_upper (ha : Irrational α) (hd : (minpoly ℚ α).natDegree = n+1+1)
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) (hus : ∑ i, u i = 1) (hvs : ∑ i, v i = 1) :
    ∃ K : ℕ, 0 < K ∧ ∀ᶠ ρ in 𝓝[>] (0:ℝ),
    ∃ D, Window α u v ρ ρ D ∧ (D:ℝ) ≤ (ρ⁻¹)^K := by
  obtain ⟨K,N,hN,h⟩ := path_bound α ha hd hu hv hus hvs
  have hn : 0 < N := by linarith
  have ht : Tendsto (fun ρ => ρ/N) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have h0 : ContinuousAt (fun ρ : ℝ => ρ/N) 0 := by fun_prop
      simpa using h0.continuousWithinAt (s:=Set.Ioi 0) |>.tendsto
    filter_upwards [self_mem_nhdsWithin] with ρ hρ
    exact div_pos hρ hn
  refine ⟨2*K+1,by omega,?_⟩
  filter_upwards [ht.eventually h,self_mem_nhdsWithin,tendsto_inv_nhdsGT_zero.eventually
    (eventually_ge_atTop N)] with ρ hp hρ hs
  change 0 < ρ at hρ
  obtain ⟨D,hw,hb⟩ := hp
  rw [div_mul_cancel₀ _ hn.ne'] at hw
  refine ⟨D,hw.enlarge (div_le_self hρ.le hN),hb.trans ?_⟩
  apply le_trans _ (pow_le_pow_right₀ (hN.trans hs) (Nat.le_succ (2*K)))
  rw [pow_mul,inv_div,div_eq_mul_inv,sq]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right hs (by positivity)) _

theorem poly_lower (ha : Irrational α) (hd : (minpoly ℚ α).natDegree = n+1+1) :
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∀ τ D, Window α u v ρ τ D → ρ⁻¹ ≤ (D:ℝ) := by
  obtain ⟨c,ε,hc,he,h⟩ := contrast_cost (by omega : 1 ≤ n+1) ha hd
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds he), eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (show 0 < c/4 by positivity)),
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (zero_lt_one' ℝ))]
    with ρ hρ h1 h2 h3
  change 0 < ρ at hρ
  rintro τ D ⟨p,B,x,y,leg,r,l,_,_,hx,hy,w,d⟩
  obtain ⟨_,_,hp,hb⟩ := h B x y (fun i => (hx i).1) (fun i => (hy i).1) leg r l
    ρ hρ h1 (fun i j => (w i j).le)
  have ht := denominator D p (fun i j => by rw [mul_comm];exact d i j) hp
  have hi : |(transform 0 B none none:ℝ)| ≤ ρ := by
    have := pow_le_pow_of_le_one hρ.le h3.le (by omega : 2 ≤ n+1+1)
    apply le_of_mul_le_mul_left _ hc
    nlinarith
  rw [← one_div,div_le_iff₀ hρ]
  exact ht.trans (by rw [mul_comm (D:ℝ)]; gcongr)

end Graviterra.Construction.Precision
