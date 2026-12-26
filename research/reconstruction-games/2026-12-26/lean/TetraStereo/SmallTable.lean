module
public import TetraStereo.SmallQuadratic

@[expose] public section
/-! Graviterra · Bit costs of splitting the absorbing diagonal position. -/
noncomputable section
namespace Graviterra.Absorption.Small
open Finset Matrix Graviterra.Construction
variable {n k : ℕ} {B : Scale (n+1)} {α : ℝ}


namespace Grid
variable {D : Mat n ℚ}

theorem mix_bits (h : Grid B k D) (j) :
    Bits B (k+3) (mixHead D j) := by
  obtain ⟨d,hp,hd,hq⟩ := h.2
  apply Bits.of_den _ hp (hd.trans (B.mono (by omega)))
  · unfold mixHead
    rw [Rat.cast_sub,Rat.cast_mul,Rat.cast_sum]
    apply le_trans (abs_sub _ _)
    apply B.add
    · rw [abs_mul]
      have hn : |((↑n+1:ℚ):ℝ)| = (↑(n+1:ℕ):ℝ) := by
        push_cast
        rw [abs_of_nonneg (by positivity)]
      rw [hn]
      exact (mul_le_mul_of_nonneg_left (h.1 _ _) (Nat.cast_nonneg _)).trans (B.summation k)
    · apply le_trans (abs_sum_le_sum_abs _ _)
      apply B.subsum
      intro i
      split
      · simp [(B.pos _).le]
      · exact h.1 _ _
  · unfold mixHead
    apply Den.sub
    · have h1 : Den 1 (↑n+1) := ⟨n+1,by simp⟩
      simpa using h1.mul (hq 0 j)
    · apply Den.sum
      intro i
      split
      · exact Den.zero _
      · exact hq _ _

theorem split_bits (h : Grid B k D) (i j) :
    Bits B (k+4) ((splitTable D).reward i j) := by
  have ht : Bits B (k+4) (splitHead D j) := by
    refine Fin.cases ?_ (fun u => ?_) j
    · simpa only [splitHead,Fin.cases_zero] using (h.mix_bits 0).bump (show k+3 ≤ k+4 by omega)
    · simp only [splitHead,Fin.cases_succ]
      split
      · exact (h.mix_bits 0).bump (by omega)
      · exact (h.mix_bits u).div (Bits.two _ _)
  refine Fin.cases ?_ (fun u => ?_) i
  · simpa only [splitTable,Fin.cases_zero] using ht
  · simp only [splitTable,Fin.cases_succ]
    split
    · exact ht
    · refine Fin.cases ?_ (fun v => ?_) j
      · rw [Fin.cases_zero];exact (h.bits _ _).bump (by omega)
      · rw [Fin.cases_succ];exact (h.bits _ _).bump (by omega)
end Grid

/-- A signed rational encoding with a positive denominator. -/
def Encoded (L : ℕ) (q : ℚ) : Prop :=
  ∃ a : ℤ, ∃ d : ℕ, 0 < d ∧ a.natAbs ≤ 2^L ∧ d ≤ 2^L ∧ q = (a:ℚ)/d

def budget (m h : ℕ) := (8*(m+h+1))^60

theorem Bits.encode {m h : ℕ} {q : ℚ} (H : Bits (Scale.model m h) k q)
    (hk : k ≤ 59) : Encoded (budget m h) q := by
  obtain ⟨a,b,hb,ha,hb',rfl⟩ := H.bump hk
  change |(a:ℝ)| ≤ (2:ℝ)^budget m h at ha
  change |(b:ℝ)| ≤ (2:ℝ)^budget m h at hb'
  have hh (z : ℤ) (hz : |(z:ℝ)| ≤ (2:ℝ)^budget m h) : z.natAbs ≤ 2^budget m h := by
    rw [← Int.cast_abs,←Int.natCast_natAbs,Int.cast_natCast] at hz
    exact_mod_cast hz
  by_cases hp : 0 ≤ b
  · exact ⟨a,b.natAbs,Int.natAbs_pos.mpr hb,hh a ha,hh b hb',
      by rw [←Int.cast_natCast,Int.natCast_natAbs,abs_of_nonneg hp]⟩
  · exact ⟨-a,b.natAbs,Int.natAbs_pos.mpr hb,by simpa using hh a ha,hh b hb',
      by rw [←Int.cast_natCast,Int.natCast_natAbs,abs_of_neg (lt_of_not_ge hp),
        Int.cast_neg,Int.cast_neg,neg_div_neg_eq]⟩

end Graviterra.Absorption.Small
