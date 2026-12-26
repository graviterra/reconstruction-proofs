module
public import TetraStereo.SmallHeight

@[expose] public section
/-! Graviterra · Bit-height hypotheses and companion matrices. -/
noncomputable section
namespace Graviterra.Absorption.Small
open Finset Matrix Graviterra.Construction
variable {n k : ℕ} {B : Scale (n+1)} {α : ℝ}


open Polynomial
/-- A height parameter for a monic polynomial. The leading positive coefficient
of any integral representative can serve as d. No primitivity is required. -/
def Source (p : ℚ[X]) (h : ℕ) : Prop :=
  ∃ d : ℕ, 0 < d ∧ d ≤ 2^h ∧ ∀ i, ∃ z : ℤ, (d:ℚ)*p.coeff i = z ∧ z.natAbs ≤ 2^h

def coeffs (n : ℕ) (p : ℚ[X]) : Vec n ℚ := fun i => -p.coeff i.val

theorem grid_from_coeffs {c : Vec n ℚ} {d : ℕ}
    (hp : 0 < d) (hb : (d:ℝ) ≤ B.w k)
    (h : ∀ i, Den d (c i) ∧ |(c i:ℝ)| ≤ B.w k) :
    Grid B k (companion c) := by
  have hr (i j) : Den d (companion c i j) ∧ |((companion c i j:ℚ):ℝ)| ≤ B.w k := by
    refine Fin.lastCases ?_ (fun u => ?_) j
    · simpa [companion] using h i
    · rw [companion_step]
      split
      · exact ⟨Den.one _,by simp [B.one _]⟩
      · exact ⟨Den.zero _,by simp [(B.pos _).le]⟩
  exact ⟨fun i j => (hr _ _).2,d,hp,hb,fun i j => (hr _ _).1⟩

theorem Scale.raw_lower {m h l : ℕ} (hl : l ≤ h) : (2:ℝ)^l ≤ (Scale.model m h).w 0 := by
  simp only [Scale.model,Scale.raw,zero_add,pow_one]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

variable {p : ℚ[X]} {h l : ℕ}

theorem Source.basic (H : Source p h) (hl : (2:ℝ)^h ≤ B.w k) :
    ∃ d : ℕ, 0 < d ∧ (d:ℝ) ≤ B.w k ∧
      ∀ i, Den d (p.coeff i) ∧ |(p.coeff i:ℝ)| ≤ B.w k := by
  obtain ⟨d,hp,hb,hq⟩ := H
  refine ⟨d,hp,le_trans (by exact_mod_cast hb : (d:ℝ) ≤ 2^h) hl,fun i => ?_⟩
  obtain ⟨z,hz,hn⟩ := hq i
  refine ⟨⟨z,hz⟩,?_⟩
  apply le_trans (le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast hp : (1:ℝ) ≤ d))
  rw [Den.clear hz]
  exact (by exact_mod_cast hn : (z.natAbs:ℝ) ≤ 2^h).trans hl

theorem Source.grid (H : Source p h) (hl : (2:ℝ)^h ≤ B.w k) :
    Grid B k (companion (coeffs n p)) := by
  obtain ⟨d,hp,hb,hq⟩ := H.basic hl
  exact grid_from_coeffs hp hb fun i =>
    ⟨(hq _).1.neg,by simpa [coeffs] using (hq i.val).2⟩

theorem Source.pad {S : Scale (2+1)} (H : Source p h) (hl : (2:ℝ)^h ≤ S.w k)
    (q : ℚ) (hq : q = 0 ∨ q = 1) :
    Grid S (k+1) (companion (coeffs 2 (p*(X-C q)))) := by
  obtain ⟨d,hp,hb,ha⟩ := H.basic hl
  apply grid_from_coeffs hp (hb.trans (S.mono (by omega)))
  intro i
  have hx : Den d ((p*X).coeff i.val) ∧ |((p*X).coeff i.val:ℝ)| ≤ S.w k := by
    cases i.val with
    | zero => exact ⟨by simp [Den.zero],by simp [(S.pos _).le]⟩
    | succ t => rw [coeff_mul_X];exact ha t
  have hc : Den d (p.coeff i.val*q) ∧ |(↑(p.coeff i.val*q):ℝ)| ≤ S.w k := by
    rcases hq with rfl|rfl
    · simp [Den.zero,(S.pos _).le]
    · simpa using ha i.val
  unfold coeffs
  rw [mul_sub,coeff_sub,coeff_mul_C]
  refine ⟨(hx.1.sub hc.1).neg,?_⟩
  rw [Rat.cast_neg,abs_neg,Rat.cast_sub]
  exact (abs_sub _ _).trans (S.add hx.2 hc.2)

end Graviterra.Absorption.Small
