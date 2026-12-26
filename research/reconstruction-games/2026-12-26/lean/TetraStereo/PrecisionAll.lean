module
public import TetraStereo.PrecisionExpose
/-! Graviterra · Arithmetic precision for simultaneous law prescription. -/
@[expose] public noncomputable section
open Matrix Finset Filter Topology
open scoped Classical
namespace Graviterra.Construction.Precision
open Graviterra.Absorption.Small
variable {n k m : ℕ} {ε : ℝ}

open Graviterra.Laws Graviterra.Absorption
variable {B : Scale (n+1)} {α : ℝ}

theorem tiny (he : 0 ≤ ε) (hs : ε * B.w 60 ≤ 1) (hk : k ≤ 32)
    {x y : ℝ} (h : Track ε (B.w k) x y) : |x-y| ≤ (B.w 0)⁻¹ ^ 2 := by
  rw [inv_pow,←one_div,le_div_iff₀ (pow_pos (B.pos _) _)]
  calc
    _ ≤ ε * B.w k * B.w k ^ 2 :=
      mul_le_mul h.d (pow_le_pow_left₀ (B.pos _).le (B.mono (by omega)) _)
        (sq_nonneg _) (mul_nonneg he (B.pos _).le)
    _ = ε * B.w k ^ 3 := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (B.power k (by omega)) he).trans
      (Scale.small hs he (by omega))

theorem approximatePoint {T : Mat n ℝ} {c : Vec n ℚ} {f g x y : Vec n ℝ} {l : ℝ}
    (hc : Grid B 0 (companion c))
    (hd : 1 ≤ B.w 0*|(obs T).det|)
    (hf : T*frame T = frame T*cast (companion c))
    (hx : ∀ i, |x i| ≤ B.w 0) (hy : ∀ i, |y i| ≤ B.w 0)
    (hr : T *ᵥ y = α • y) (hl : (x ᵥ* mask n ℝ) ᵥ* T = α • (x ᵥ* mask n ℝ))
    (hL : Legal (mask n ℝ) (mask n ℝ * T + adjust f g l))
    (hp : AuxSize (B.w 0) (mask n ℝ * T + adjust f g l,f,g,l))
    (hl' : 1 ≤ B.w 0 * |l|) :
    ∃ (q : Aux n ℚ) (X Y : Vec n ℝ) (D : ℕ), 0 < D ∧ (D:ℝ) ≤ B.w 76 ∧
      (∀ i j, Den D (compiled q i j)) ∧ q.2.2.2 ≠ 0 ∧
      Legal (mask n ℚ) (q.1 + adjust q.2.1 q.2.2.1 q.2.2.2) ∧
      cast q.1 *ᵥ Y = α • (mask n ℝ *ᵥ Y) ∧ X ᵥ* cast q.1 = α • (X ᵥ* mask n ℝ) ∧
      (∀ i, |unlift x (-(f ⬝ᵥ x)) i-unlift X (-(castv q.2.1 ⬝ᵥ X)) i| ≤ (B.w 0)⁻¹^2) ∧
      (∀ i, |unlift y (-(g ⬝ᵥ y)) i-unlift Y (-(castv q.2.2.1 ⬝ᵥ Y)) i| ≤ (B.w 0)⁻¹^2) ∧
      (∀ i j, |reward (exposePoint ((mask n ℝ*T,f,g,l),x,y)).1 i j -
        (compiled q i j:ℝ)| ≤ (B.w 0)⁻¹^2) := by
  let p : Aux n ℝ := (mask n ℝ * T + adjust f g l,f,g,l)
  have hid : decode p = T := by
    simp only [p,decode,project_fixed mask_entries hL,add_sub_cancel_right]
    rw [Matrix.nonsing_inv_mul_cancel_left _ _ ((Matrix.isUnit_iff_isUnit_det _).mp unit_mask)]
  obtain ⟨ε,d,r,he,hs,hdp,hd',hden,hclose⟩ := quantize hp
  obtain ⟨hcl,ha⟩ := decode_bound he hclose hdp hd' hden
  rw [hid] at hcl
  let q : Aux n ℚ := (mask n ℚ * restore c (decode r),r.2)
  obtain ⟨gr,hm,X,Y,hx',hy',hu,hv⟩ := transport hc ha he hs hcl hd hf hx hy hr hl
  obtain ⟨t,ht,ht',hm'⟩ := gr.2
  have hc' : AuxClose ε B 26 (mask n ℝ*T,f,g,l) q :=
    ⟨hm,hclose.fst.bump he (by decide),hclose.snd.bump he (by decide),hclose.last.bump he (by decide)⟩
  refine ⟨q,X,Y,t*(2*2)*(d*d*d),by positivity,?_,
    price_den (r:=q) hm' hden.2.1 hden.2.2.1 hden.2.2.2,?_,restore_legal r c,hu,hv,
    fun i => tiny he hs (by decide : 26+3 ≤ 32) (lifted he hx' hc'.fst i),
    fun i => tiny he hs (by decide : 26+3 ≤ 32) (lifted he hy' hc'.snd i),
    fun i j => tiny he hs (by decide : 26+6 ≤ 32) (prices he hc' x y i j)⟩
  · have h₂ := B.lo 75
    have h₃ := hd'.trans (B.mono (show 61 ≤ 75 by decide))
    push_cast
    apply le_trans _ (B.power (k:=6) 75 (by omega))
    have h₄ := B.pos 75
    calc
      _ ≤ B.w 75 * (B.w 75 * B.w 75) * (B.w 75 * B.w 75 * B.w 75) := by gcongr; nlinarith
      _ = _ := by ring
  · have hb := hl'.trans (mul_le_mul_of_nonneg_right (B.mono (show 0 ≤ 26 by decide)) (abs_nonneg _))
    have hh := (hc'.last.robust (B.lo 26) hb
      ((mul_le_mul_of_nonneg_left (B.power 26 (by omega)) he).trans
        (Scale.small hs he (by decide)))).1
    exact fun e => hh (by rw [e,Rat.cast_zero])

end Graviterra.Construction.Precision
