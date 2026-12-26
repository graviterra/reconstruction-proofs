module
public import TetraStereo.SmallFocus

@[expose] public section
/-! Graviterra · Quantitative transfer of positivity for both laws. -/
noncomputable section
namespace Graviterra.Absorption.Small
open Finset Matrix Graviterra.Construction
variable {n m k l : ℕ} {ε : ℝ}

namespace Close
variable {B : Scale m} {v w : Fin m → ℝ}

theorem Law.bump (h : Law ε B k v w) (he : 0 ≤ ε) (hkl : k ≤ l) : Law ε B l v w :=
  fun i => (h i).bump he hkl

theorem fixed (he : 0 ≤ ε) {X : Sq m ℝ} (hs : ∀ i j, |X i j| ≤ B.w k) :
    Close ε B k X X := fun i j => Track.fixed he (hs i j)

theorem Law.right (h : Law ε B k v w) (he : 0 ≤ ε) : Law ε B k w w :=
  fun i => Track.fixed he (h i).b

theorem Law.left (h : Law ε B k v w) (he : 0 ≤ ε) : Law ε B k v v :=
  fun i => Track.fixed he (h i).a

theorem Law.positive (h : Law ε B k v w) (he : 0 ≤ ε)
    (hb : ∀ i, 1 ≤ B.w k * v i) (hs : ε*B.w (k+1) ≤ 1) :
    ∀ i, 0 < w i := by
  intro i
  have hp := B.pos k
  have h1 := B.lo k
  have ht := ((le_abs_self _).trans (h i).d)
  have ht' := (mul_le_mul_of_nonneg_left (B.power (k := 3) k (by omega)) he).trans hs
  have hq : ε*B.w k^2 < 1 := by
    apply lt_of_mul_lt_mul_right _ hp.le
    rw [one_mul,mul_assoc,← pow_succ]
    exact ht'.trans_lt (by linarith)
  apply pos_of_mul_pos_left _ hp.le
  nlinarith [hb i,mul_le_mul_of_nonneg_left ht hp.le]

variable {S : Scale (n+1)} {x y : Vec n ℝ}

theorem Law.reduce (h : Law ε S k x y) (he : 0 ≤ ε) :
    Law ε S (k+3) (unrow x) (unrow y) := by
  have d (j) := (h 0).diff (h j) he
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · have hn : (n:ℝ) ≤ (n+1:ℕ) := by simp
    have hs := (mul_le_mul_of_nonneg_right hn (S.pos (k+1)).le).trans (S.summation (k+1))
    have ht := (Track.sum (fun j : Fin n => d j.succ)).mono
      (S := S.w (k+2)) he (by simpa using hs)
    simpa only [unrow,ite_true] using ((h 0).bump he (show k ≤ k+2 by omega)).diff ht he
  · simpa only [unrow,Fin.succ_ne_zero,ite_false] using
      (d j.succ).bump he (show k+1 ≤ k+3 by omega)

theorem mask_fixed (S : Scale (n+1)) (k : ℕ) (he : 0 ≤ ε) :
    Close ε S k (mask n ℝ) (mask n ℝ) := by
  refine fixed he (fun i j => ?_)
  rcases mask_entries (K := ℝ) i j with h|h <;> simp [h,S.one _,(S.pos _).le]

def Large (S : Scale (n+1)) (k : ℕ) (x : Vec n ℝ) : Prop :=
  (∀ i, |x i| ≤ S.w k) ∧ ∀ i, 1 ≤ S.w k*x i

theorem Large.mono (h : Large S k x) (hl : k ≤ l) : Large S l x :=
  ⟨fun i => (h.1 i).trans (S.mono hl),fun i => (h.2 i).trans
    (mul_le_mul_of_nonneg_right (S.mono hl)
      (nonneg_of_mul_nonneg_right (zero_le_one.trans (h.2 i)) (S.pos _)))⟩

theorem Large.track (h : Large S k x) (he : 0 ≤ ε) : Law ε S k x x :=
  fun i => Track.fixed he (h.1 i)

theorem transfer {F G : Mat n ℝ} (hf : Close ε S k F G) (hi : Close ε S k F⁻¹ G⁻¹)
    (hu : F.det ≠ 0) (he : 0 ≤ ε) (hs : ε*S.w (k+10) ≤ 1)
    (hx : Large S k x) (hy : Large S k y) (ux : Focus S x) (uy : Focus S y) :
    (∀ j, 0 < (G *ᵥ (F⁻¹ *ᵥ y)) j) ∧
      (∀ i, 0 < unrow (((x ᵥ* mask n ℝ) ᵥ* F) ᵥ* G⁻¹) i) ∧
      Favored S (G *ᵥ (F⁻¹ *ᵥ y)) ∧ Favored S (unrow (((x ᵥ* mask n ℝ) ᵥ* F) ᵥ* G⁻¹)) := by
  have hF := isUnit_iff_ne_zero.mpr hu
  have vf : Law ε S (k+2) (F⁻¹ *ᵥ y) (F⁻¹ *ᵥ y) := (hi.mv (hy.track he) he).left he
  have y' := (hf.bump he (show k ≤ k+2 by omega)).mv vf he
  rw [mulVec_mulVec,mul_nonsing_inv _ hF,one_mulVec] at y'
  have xd := (mask_fixed S k he).vm (hx.track he) he
  have xf := ((hf.bump he (show k ≤ k+2 by omega)).vm xd he).left he
  have x' := (((hi.bump he (show k ≤ k+4 by omega)).vm xf he).reduce he)
  rw [vecMul_vecMul _ F, mul_nonsing_inv _ hF,vecMul_one,unrow_mask] at x'
  exact ⟨y'.positive he (hy.mono (by omega)).2 (Scale.small hs he (by omega)),
    x'.positive he (hx.mono (by omega)).2 hs,
    uy.step y' he (Scale.small hs he (by omega)),ux.step x' he hs⟩

end Close
end Graviterra.Absorption.Small
