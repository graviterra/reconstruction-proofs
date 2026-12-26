module
public import TetraStereo.SmallInverse

@[expose] public section
/-! Graviterra · Rounding on the constraint subspace. -/
noncomputable section
namespace Graviterra.Absorption.Small
open Finset Matrix Graviterra.Construction
variable {n k : ℕ} {ε : ℝ} {B : Scale (n+1)} {X Y : Mat n ℝ}

theorem Close.masked (h : Close ε B k X Y) (he : 0 ≤ ε) :
    Close ε B (k+3) (impose X) (impose Y) := by
  intro i j
  have hsub := (Track.aggregate (fun a => h a j) he).diff
    ((h j j).bump he (show k ≤ k+1 by omega)) he
  have heq := (h i j).bump he (show k ≤ k+2 by omega)
  by_cases c : i = 0 ∧ j ≠ 0
  · simpa only [impose,Matrix.of_apply,ite_eq_left c] using heq.diff hsub he
  · simpa only [impose,Matrix.of_apply,ite_eq_right c,sub_zero] using
      heq.bump he (show k+2 ≤ k+3 by omega)

theorem approximate (B : Scale (n+1)) (k : ℕ) (X : Mat n ℝ)
    (hm : Masked X) (hx : ∀ i j, |X i j| ≤ B.w k) :
    ∃ (ε : ℝ) (A : Mat n ℚ), 0 ≤ ε ∧ ε*B.w (k+25) ≤ 1 ∧
      Masked A ∧ Grid B (k+26) A ∧ Close ε B (k+4) X (cast A) := by
  let d := ⌈B.w (k+25)⌉₊
  have hd : B.w (k+25) ≤ (d:ℝ) := Nat.le_ceil _
  have h1 : (1:ℝ) ≤ d := (B.one _).trans hd
  have hp : (0:ℝ) < d := zero_lt_one.trans_le h1
  have hn : 0 < d := by exact_mod_cast hp
  let A : Mat n ℚ := Matrix.of fun i j => (⌊(d:ℝ) * X i j⌋:ℚ) / d
  have hden (i j) : Den d (A i j) :=
    ⟨⌊(d:ℝ) * X i j⌋,mul_div_cancel₀ _ (by positivity)⟩
  let ε := (d:ℝ)⁻¹
  have he : 0 ≤ ε := inv_nonneg.mpr hp.le
  have bound : Close ε B (k+1) X (cast A) := by
    intro i j
    have ent : cast A i j = (⌊(d:ℝ) * X i j⌋ : ℝ) / d := by simp [Construction.cast,A]
    have hc : |X i j - cast A i j| ≤ ε := by
      unfold ε
      rw [ent,abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hp).mpr
        (by rw [mul_comm];exact Int.floor_le _))), ← one_div,sub_le_iff_le_add,
        ← add_div, le_div_iff₀ hp,mul_comm,add_comm]
      exact (Int.lt_floor_add_one _).le
    have ha : |cast A i j| ≤ B.w (k+1) := by
      apply le_trans _ (B.twice k)
      have hb := abs_sub_abs_le_abs_sub (cast A i j) (X i j)
      rw [abs_sub_comm] at hb
      have hh := (inv_le_one_of_one_le₀ h1).trans (B.one k)
      change ε ≤ _ at hh
      linarith [hx i j]
    exact ⟨(hx i j).trans (B.mono (by omega)),ha,
      hc.trans (le_mul_of_one_le_right he (B.one _))⟩
  have hd' : (d:ℝ) ≤ B.w (k+26) := by
    apply le_trans _ (B.twice (k+25))
    have hh := Nat.ceil_lt_add_one (B.pos (k+25)).le
    change (d:ℝ) < _ at hh
    linarith [B.one (k+25)]
  have ha : Close ε B (k+4) X (cast (impose A)) := by
    rw [impose_cast]
    simpa only [impose_fixed hm] using bound.masked he
  refine ⟨ε,impose A,he,(inv_mul_le_iff₀ hp).mpr (by rwa [mul_one]),
    impose_mask _,⟨fun i j => (ha i j).b.trans (B.mono (by omega)),d,hn,hd',?_⟩,ha⟩
  intro i j
  unfold impose
  rw [Matrix.of_apply]
  apply (hden i j).sub
  split
  · exact (Den.sum (fun a => hden a j)).sub (hden j j)
  · exact Den.zero _

end Graviterra.Absorption.Small
