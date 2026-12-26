module
public import TetraStereo.SpectralLimit
public import TetraStereo.GameCharacterization
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-! # Graviterra. Uniform optimality and binary endpoint attainment. -/
@[expose] public section
noncomputable section
namespace Graviterra.Spectral
open Finset Absorption Absorption.Game Filter Topology
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J] {G : Game I J} {a t : ℝ} {n : ℕ}

def UniformRow (G : Game I J) (a : ℝ) (r : Row I J) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ c, a - ε ≤ G.average r c n []
def UniformCol (G : Game I J) (a : ℝ) (c : Col I J) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ r, G.average r c n [] ≤ a + ε

theorem stage_average {r : Row I J} {c : Col I J} {z : ℝ}
    (h : Tendsto (fun k => G.stage r c k []) atTop (𝓝 z)) :
    Tendsto (fun k => G.average r c k []) atTop (𝓝 z) := by
  have hs := ((tendsto_add_atTop_iff_nat 1).mpr h).cesaro
  simpa only [average,div_eq_mul_inv,mul_comm] using hs

theorem UniformRow.max {r : Row I J} (h : UniformRow G a r) : MaxSecure G a r := by
  intro c z hz
  by_contra! hneg
  obtain ⟨N,hN⟩ := h ((a-z)/2) (by linarith)
  have he : a-(a-z)/2 ≤ z := ge_of_tendsto (stage_average hz)
    (eventually_atTop.mpr ⟨N,fun n hn => hN n hn c⟩)
  linarith

theorem UniformCol.min {c : Col I J} (h : UniformCol G a c) : MinSecure G a c := by
  intro r z hz
  by_contra! hneg
  obtain ⟨N,hN⟩ := h ((z-a)/2) (by linarith)
  have he : z ≤ a+(z-a)/2 := le_of_tendsto (stage_average hz)
    (eventually_atTop.mpr ⟨N,fun n hn => hN n hn r⟩)
  linarith

theorem uniform_exists (H : G.StrongValue a) :
    (∃ r, UniformRow G a r) ∧ (∃ c, UniformCol G a c) := by
  obtain ⟨⟨x,q,_,_,hq,hx⟩,⟨y,p,_,_,hp,hy⟩⟩ := H
  constructor
  · refine ⟨fun _ => x,fun ε hε => ?_⟩
    obtain ⟨N,hN⟩ := exists_nat_gt (|a| *(1-q)⁻¹ / ε)
    refine ⟨N,fun k hk c => ?_⟩
    have hk' := hN.trans_le (Nat.cast_le.mpr hk)
    have ht : (0:ℝ) < k := lt_of_le_of_lt (by have : 0 < 1-q := by linarith
                                              positivity) hk'
    have h := (hx c).1.uniform (Nat.cast_pos.mp ht) []
    have hu : |a| *(1-q)⁻¹ / k < ε := (div_lt_iff₀ ht).mpr (by
      rw [mul_comm ε]; exact (div_lt_iff₀ hε).mp hk')
    linarith [(abs_le.mp h).1]
  · refine ⟨fun _ => y,fun ε hε => ?_⟩
    obtain ⟨N,hN⟩ := exists_nat_gt (|a| *(1-p)⁻¹ / ε)
    refine ⟨N,fun k hk r => ?_⟩
    have hk' := hN.trans_le (Nat.cast_le.mpr hk)
    have ht : (0:ℝ) < k := lt_of_le_of_lt (by have : 0 < 1-p := by linarith
                                              positivity) hk'
    have h := (hy r).1.uniform (Nat.cast_pos.mp ht) []
    have hu : |a| *(1-p)⁻¹ / k < ε := (div_lt_iff₀ ht).mpr (by
      rw [mul_comm ε]; exact (div_lt_iff₀ hε).mp hk')
    linarith [(abs_le.mp h).2]

theorem uniform_unique (ha : a ≠ 0) (H : G.Limit a)
    (hi : (minpoly ℚ a).natDegree = Fintype.card I)
    (hj : (minpoly ℚ a).natDegree = Fintype.card J) :
    (∃ r, UniformRow G a r) ∧ (∃ c, UniformCol G a c) ∧
    ∃ (x : Mix I) (y : Mix J), (∀ i, 0 < x.p i) ∧ (∀ j, 0 < y.p j) ∧
      (∀ r, UniformRow G a r → ∀ h, Live G h → (r h).p = x.p) ∧
      (∀ c, UniformCol G a c → ∀ h, Live G h → (c h).p = y.p) := by
  obtain ⟨hs,x,y,hx,hy,_,_,hr,hc⟩ := full_play ha H hi hj
  exact ⟨(uniform_exists hs).1,(uniform_exists hs).2,x,y,hx,hy,
    fun r h => hr r h.max, fun c h => hc c h.min⟩

theorem both_endpoints (g : Endpoint n (n+1) t) :
    Binary (pathGame n) ∧ Binary (dual (pathGame n)) ∧
    (minpoly ℚ t).natDegree = n+1 ∧ (minpoly ℚ (1-t)).natDegree = n+1 ∧
    (pathGame n).Limit t ∧ (dual (pathGame n)).Limit (1-t) := by
  obtain ⟨hd,hd',hb,hb',hl,hu⟩ := binary_attainment g
  exact ⟨hb,hb',hd,hd',has_limit hl,has_limit hu⟩

end Graviterra.Spectral
