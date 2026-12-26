module
public import TetraStereo.PrecisionRound
/-! Graviterra · Arithmetic precision for simultaneous law prescription. -/
@[expose] public noncomputable section
open Matrix Finset Filter Topology
open scoped Classical
namespace Graviterra.Construction.Precision
open Graviterra.Absorption.Small
variable {n k m : ℕ} {ε : ℝ}

variable {B : Scale (n+1)} {d : ℕ}

def raw {K : Type} [Field K] (p : Aux n K) :=
  project (mask n K) p.1 - adjust p.2.1 p.2.2.1 p.2.2.2

theorem maskInv (B : Scale (n+1)) : Grid B 2 (mask n ℚ)⁻¹ :=
  (Grid.masked B 0).inv (isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp unit_mask))

theorem decode_bound {p : Aux n ℝ} {r : Aux n ℚ}
    (he : 0 ≤ ε) (hr : AuxClose ε B 1 p r)
    (hd : 0 < d) (hd' : (d:ℝ) ≤ B.w 61) (h : AuxDen d r) :
    Close ε B 6 (decode p) (cast (decode r)) ∧ Grid B 64 (decode r) := by
  have hx : Close ε B 4 (raw p) (cast (raw r)) := by
    intro i j
    have hn := (Close.mask_fixed B 1 he i j).times (hr.mat i j) he
    have ha := (hr.last.times (hr.fst i) he).times
      ((hr.snd j).bump he (show 1 ≤ 2 by decide)) he
    have hmask : ((mask n ℚ i j):ℝ) = mask n ℝ i j := congrArg (fun A => A i j) cast_mask
    simpa [raw,project,adjust,cast,castv,hmask] using
      (hn.bump he (show 2 ≤ 3 by decide)).diff ha he
  have g : Grid B 62 (raw r) := by
    refine ⟨fun i j => (hx i j).b.trans (B.mono (by decide)),d*d*d,by positivity,
      ?_,fun i j => ?_⟩
    · rw [Nat.cast_mul,Nat.cast_mul,←sq,←pow_succ]
      exact (pow_le_pow_left₀ (by positivity) hd' 3).trans (B.power 61 (by omega))
    · apply Den.sub
      · rcases mask_entries (K := ℚ) i j with e|e
        · simp only [project,Matrix.of_apply,e,zero_mul]; exact Den.zero _
        · simp only [project,Matrix.of_apply,e,one_mul]
          exact (h.1 i j).lift (by exact dvd_mul_left _ _)
      exact (h.2.2.2.mul (h.2.1 i)).mul (h.2.2.1 j)
  refine ⟨?_,((maskInv B).bump (show 2 ≤ 62 by decide)).mul g⟩
  change Close ε B 6 ((mask n ℝ)⁻¹ * raw p) (cast ((mask n ℚ)⁻¹ * raw r))
  rw [mul_cast,inv_cast,cast_mask]
  refine product (Close.fixed he ?_) hx he
  intro i j
  rw [←cast_mask,←inv_cast]
  exact ((maskInv B).1 i j).trans (B.mono (by decide))

theorem restore_grid {c : Vec n ℚ} (hc : Grid B 0 (companion c))
    {A : Mat n ℚ} (hA : Grid B 64 A) (hAo : (obs A).det ≠ 0) :
    Grid B 75 (mask n ℚ * restore c A) := by
  have hS := restore_conjugates c A (companion c) (companion_step c)
    (fun _ => by simp [companion]) hAo
  have ht := hA.orbit hAo
  have hS' := congrArg (· * (frame A)⁻¹) hS
  rw [Matrix.mul_nonsing_inv_cancel_right _ _ (isUnit_iff_ne_zero.mpr (frame_det hAo))] at hS'
  rw [hS']
  exact (Grid.masked _ _).mul ((ht.mul (hc.bump (by decide))).mul (ht.inv (frame_det hAo)))

end Graviterra.Construction.Precision
