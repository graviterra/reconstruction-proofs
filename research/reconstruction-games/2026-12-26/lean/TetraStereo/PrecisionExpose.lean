module
public import TetraStereo.PrecisionTransfer
/-! Graviterra · Arithmetic precision for simultaneous law prescription. -/
@[expose] public noncomputable section
open Matrix Finset Filter Topology
open scoped Classical
namespace Graviterra.Construction.Precision
open Graviterra.Absorption.Small
variable {n k m : ℕ} {ε : ℝ}

open Graviterra.Laws Graviterra.Absorption
variable {B : Scale (n+1)}

theorem lifted {x y f g : Vec n ℝ} (he : 0 ≤ ε)
    (h : Close.Law ε B k x y) (j : Close.Law ε B k f g) (i : Index n) :
    Track ε (B.w (k+3)) (unlift x (-(f ⬝ᵥ x)) i) (unlift y (-(g ⬝ᵥ y)) i) := by
  have ht := (Track.aggregate (fun r => (j r).times (h r) he) he).neg
  have hw := ((h 0).times
    (Track.fixed he (show |(2:ℝ)⁻¹| ≤ B.w k by norm_num;linarith [B.lo k]))
    he).bump he (show k+1 ≤ k+2 by omega)
  cases i with
  | none => simpa only [unlift,div_eq_mul_inv,dotProduct] using hw.join ht he
  | some i =>
    by_cases hg : i = 0
    · simpa [unlift,hg,div_eq_mul_inv,dotProduct] using hw.diff ht he
    simpa [unlift,hg] using (h i).bump he (show k ≤ k+3 by omega)

theorem prices {p : Aux n ℝ} {r : Aux n ℚ} (he : 0 ≤ ε)
    (h : AuxClose ε B k p r) (x y : Vec n ℝ) (i j : Index n) :
    Track ε (B.w (k+6)) (reward (exposePoint (p,x,y)).1 i j) (compiled r i j:ℝ) := by
  have ht (t : Index n) : Track ε (B.w k) (bonus t:ℝ) (bonus t:ℝ) := by
    apply Track.fixed he
    have hr := B.one k
    cases t with
    | none => norm_num [bonus]; linarith
    | some j =>
      by_cases e : j = 0
      · norm_num [bonus,e];linarith
      simp [bonus,e,(B.pos k).le]
  let a := plain 0 i
  let b := plain 0 j
  have ad := (h.last.times (h.fst a) he).times ((h.snd b).bump he (by omega)) he
  have t := ((h.mat a b).bump he (by omega)).join ad he
  have h₁ := ((ht j).bump he (show k ≤ k+1 by omega)).times (h.last.times (h.fst a) he) he
  have h₂ := ((ht i).bump he (show k ≤ k+1 by omega)).times (h.last.times (h.snd b) he) he
  have h₃ := ((ht i).times (ht j) he).times (h.last.bump he (by omega)) he
  rw [←reward_cast r x y]
  exact ((t.join (h₁.bump he (by omega)) he).join (h₂.bump he (by omega)) he).join
    (h₃.bump he (by omega)) he

theorem bonus_den (t : Index n) : Den 2 (bonus t) := by
  cases t with
  | none => exact ⟨1,by norm_num [bonus]⟩
  | some j =>
    by_cases e : j = 0
    · exact ⟨-1,by norm_num [bonus,e]⟩
    exact ⟨0,by simp [bonus,e]⟩

theorem price_den {r : Aux n ℚ} {d t : ℕ} (hg : ∀ i j, Den t (r.1 i j))
    (hf : ∀ i, Den d (r.2.1 i)) (hs : ∀ i, Den d (r.2.2.1 i)) (hl : Den d r.2.2.2)
    (i j : Index n) : Den (t*(2*2)*(d*d*d)) (compiled r i j) := by
  let a := plain 0 i
  let b := plain 0 j
  have h0 := (hl.mul (hf a)).mul (hs b)
  have h1 := (bonus_den j).mul (hl.mul (hf a))
  have h2 := (bonus_den i).mul (hl.mul (hs b))
  have h3 := ((bonus_den i).mul (bonus_den j)).mul hl
  exact ((((hg a b).lift ⟨2*2*(d*d*d),by ring⟩).add
    (h0.lift (dvd_mul_left _ _))).add (h1.lift ⟨t*2*d,by ring⟩) |>.add
      (h2.lift ⟨t*2*d,by ring⟩)).add (h3.lift ⟨t*d*d,by ring⟩)

end Graviterra.Construction.Precision
