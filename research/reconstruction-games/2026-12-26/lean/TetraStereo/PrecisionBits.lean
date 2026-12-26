module
public import TetraStereo.PrecisionPolynomial
public import Mathlib.Data.Nat.Log
/-! Graviterra · Arithmetic precision for simultaneous law prescription. -/
@[expose] public noncomputable section
open Matrix Finset Filter Topology
open scoped Classical
namespace Graviterra.Construction.Precision
open Graviterra.Absorption.Small
variable {n k m : ℕ} {ε : ℝ}


def bits (d : ℕ) := Nat.log 2 d + 1

theorem encode {r : ℝ} {d K : ℕ} (hr : 0 ≤ r) (hd : 0 < d)
    (hp : 0 < K) (hl : r ≤ (d:ℝ)) (hu : (d:ℝ) ≤ r^K) :
    bits ⌊r⌋₊ ≤ bits d ∧ bits d ≤ bits ⌊r⌋₊ * K := by
  have h₁ : ⌊r⌋₊ ≤ d := by exact_mod_cast (Nat.floor_le hr).trans hl
  refine ⟨Nat.succ_le_succ (Nat.log_mono_right h₁),?_⟩
  have h₂ : ⌊r⌋₊+1 ≤ 2^bits ⌊r⌋₊ :=
    Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
  have h₃ : r < (2:ℝ)^bits ⌊r⌋₊ := (Nat.lt_floor_add_one r).trans_le (by exact_mod_cast h₂)
  have h₄ := hu.trans_lt (pow_lt_pow_left₀ h₃ hr hp.ne')
  rw [← pow_mul] at h₄
  exact Nat.log_lt_of_lt_pow hd.ne' (by exact_mod_cast h₄ : d < 2^(bits ⌊r⌋₊ * K))

/-- LAWS Theorem 4. Includes varying tolerances, in particular the diagonal
and each fixed positive tolerance. Minimization is over the common denominator. -/
theorem bit_price {α : ℝ} {u v : Index (n+1) → ℝ}
    (ha : Irrational α) (hd : (minpoly ℚ α).natDegree = n+1+1)
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) (hus : ∑ i, u i = 1) (hvs : ∑ i, v i = 1) :
    ∃ K : ℕ, ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∀ τ, ρ ≤ τ →
      ∃ D, Window α u v ρ τ D ∧ (∀ d, Window α u v ρ τ d → D ≤ d ∧ bits D ≤ bits d) ∧
        bits ⌊ρ⁻¹⌋₊ ≤ bits D ∧ bits D ≤ bits ⌊ρ⁻¹⌋₊ * K := by
  obtain ⟨K,hk,h⟩ := poly_upper ha hd hu hv hus hvs
  refine ⟨K,?_⟩
  filter_upwards [h,poly_lower (u:=u) (v:=v) ha hd,self_mem_nhdsWithin] with ρ hp hl hρ
  change 0 < ρ at hρ
  intro τ ht
  obtain ⟨d,hw,hb⟩ := hp
  have ex : ∃ D, Window α u v ρ τ D := ⟨d,hw.enlarge ht⟩
  have hD := Nat.find_spec ex
  refine ⟨Nat.find ex,hD,fun e he => ⟨Nat.find_min' ex he,
    Nat.succ_le_succ (Nat.log_mono_right (Nat.find_min' ex he))⟩,
    encode (by positivity) hD.1 hk (hl _ _ hD) (le_trans ?_ hb)⟩
  exact_mod_cast Nat.find_min' ex (hw.enlarge ht)

end Graviterra.Construction.Precision
