module
public import TetraStereo.SmallObserve

@[expose] public section
/-! Graviterra · Polynomial height for the sharp continuation mask. -/
noncomputable section
namespace Graviterra.Absorption.Small
open Finset Matrix Graviterra.Construction
variable {n k : ℕ} {B : Scale (n+1)} {α : ℝ}


open scoped ComplexConjugate

namespace Spectrum
variable {c : Vec n ℚ} {a : Vec n ℂ} (H : Spectrum B k c a)
include H

theorem realize (hn : 2 ≤ n) (hα : a 0 = (α:ℂ)) (hs : ∀ j, a j ≠ ((trace (companion c):ℚ):ℂ) / ((n+1:ℕ):ℂ))
    (σ : Equiv.Perm (Fin n))
    (hconj : ∀ i, conj (a i.succ - (α:ℂ)) = a (σ i).succ - (α:ℂ)) :
    ∃ D : Mat n ℚ, Grid B (k+54) D ∧ Rapid B D α := by
  let δ := fun i : Fin n => a i.succ - (α:ℂ)
  have ha : |α| ≤ B.w (k+1) := by
    simpa [hα] using H.bound 0
  have hd (i) : ‖δ i‖ ≤ B.w (k+5) := by
    apply le_trans (norm_sub_le _ _)
    rw [← hα]
    exact (B.add (H.bound _) (H.bound _)).trans (B.mono (by omega))
  obtain ⟨e,r,z,t,he,hee,hr,hz,hcon,ht,hδ,heq,hbal⟩ :=
    parameters δ hn hd (H.tau hα hs) σ hconj
  have hfast : 16*B.w 0^2*e ≤ 1 := by
    rw [hee,← div_eq_mul_inv,div_le_iff₀ (B.pos _),one_mul]
    have hp := B.pos 0
    have h16 : (16:ℝ) ≤ B.w 0 ^ 4 :=
      (by norm_num : (16:ℝ) ≤ 2^4).trans (pow_le_pow_left₀ (by norm_num) (B.lo _) _)
    apply le_trans (mul_le_mul_of_nonneg_right h16 (by positivity))
    rw [←pow_add]
    exact (B.power _ (by omega)).trans (B.mono (by omega))
  have hfx : Focus B (leftLaw n e) :=
    ⟨by simp only [leftLaw, Fin.cases_zero];linarith [he.halfn],
      fun i => by simpa [leftLaw] using hfast⟩
  have hfy : Focus B (rightLaw n e) :=
    ⟨by norm_num [rightLaw],fun i => by simpa [rightLaw] using hfast⟩
  cases n with
  | zero => omega
  | succ n =>
    let Z := assigned r z t
    let T := realTable α e Z
    have hZ : ∀ i j, |Z i j| ≤ B.w (k+13) := assign_bound hr hz ht
    have hreg : Regular B (k+13) e := he.mono (by omega)
    have hT : ∀ i j, |T i j| ≤ B.w (k+17) := hreg.table hn (ha.trans (B.mono (by omega))) hZ
    have hseen (j) : Seen B (k+14) T (a j) := by
      refine Fin.cases ?_ (fun i => ?_) j
      · rw [hα];exact hreg.seen_alpha α Z
      · have hev : Z.map Complex.ofRealHom *ᵥ (fun u => t i ^ u.val) =
            δ i • (fun u => t i ^ u.val) := by
          rw [hδ i]
          exact assigned_spectrum r z t σ hcon i
        have hu (u : Fin (n+1)) : ‖t i ^ u.val‖ ≤ 1 := by
          rw [norm_pow]
          exact pow_le_one₀ (norm_nonneg _) ((ht i).trans (by norm_num))
        have hv := hreg.seen_other α hev (geo_visible (ht i)) hu
        simpa only [δ,add_sub_cancel,T] using hv
    have hall (j) : ∃ x : Vec (n+1) ℂ, cmplx T *ᵥ x = a j • x ∧ x 0 ≠ 0 := by
      obtain ⟨v,hv,hv0,_⟩ := hseen j
      exact ⟨v,hv,fun e => by norm_num [e] at hv0⟩
    have hf := (real_spectral_model T a c H.inj H.recur hall).2
    have ho := observe hseen H.vandermonde_lower (by omega)
    have hm : Masked T := lifted_mask he.small α Z (assigned_balanced r z _ t heq hbal)
    obtain ⟨hx,hy⟩ := he.laws
    exact quant (H.grid.bump (by omega)) hm hT ho hf (hx.mono (by omega)) (hy.mono (by omega)) hfx hfy
      (lifted_right α e Z) (lifted_left he.small α Z)
end Spectrum

end Graviterra.Absorption.Small
