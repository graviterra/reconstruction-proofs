module
public import TetraStereo.LinearSimplex
public import Mathlib.Analysis.Matrix.Spectrum
/-! Graviterra · Spectral packing for the price of isolation. -/
@[expose] public noncomputable section
open Matrix Finset
open scoped Classical
namespace Graviterra.Isolation.Axis
variable {d k R H : ℕ} {B : ℤ} {x : Word d} {g : Gaps d k}
abbrev Mat (k d : ℕ) := Matrix (Fin k) (Fin d) ℝ


def entry (A : Mat k d) (u : Cube d R) (i : Fin k) := ∑ j, A i j * (digit u j:ℝ)

def Spaced (A : Mat k d) (R : ℕ) :=
  ∀ u v : Cube d R, u ≠ v → ∃ i, (R:ℝ) ≤ |entry A u i - entry A v i|

def width (A : Mat k d) (i : Fin k) := ∑ j, |A i j|

theorem estimate (A : Mat k d) (u : Cube d R) (i : Fin k) :
    |entry A u i| ≤ width A i * R := by
  apply (abs_sum_le_sum_abs _ _).trans
  rw [width,sum_mul]
  refine sum_le_sum fun j _ => ?_
  obtain ⟨h1,h2⟩ := digit_bound u j
  rw [abs_mul,abs_of_nonneg (by exact_mod_cast h1 : 0 ≤ (digit u j:ℝ))]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast h2) (abs_nonneg _)

theorem boxes {L : Fin k → ℝ} {X : Cube d R → Fin k → ℝ}
    (hl : ∀ i, 0 ≤ L i)
    (h : ∀ z i, |X z i| ≤ L i)
    (sep : ∀ u v, u ≠ v → ∃ i, 1 ≤ |X u i-X v i|) :
    ((R:ℝ)+1)^d ≤ ∏ i, (2*L i+1) := by
  let n i := ⌊2*L i⌋₊+1
  let y z i := X z i + L i
  have hn (z i) : 0 ≤ y z i := by unfold y;linarith [(abs_le.mp (h z i)).1]
  have hu (z i) : ⌊y z i⌋₊ < n i :=
    Nat.lt_succ_of_le (Nat.floor_mono (by unfold y;linarith [(abs_le.mp (h z i)).2]))
  let f : Cube d R → (i : Fin k) → Fin (n i) := fun z i => ⟨_,hu z i⟩
  have inj : Function.Injective f := by
    intro u v he
    by_contra ne
    obtain ⟨i,h₁⟩ := sep _ _ ne
    have e : ⌊y u i⌋₊ = ⌊y v i⌋₊ := congrArg Fin.val (congrFun he i)
    have a := Nat.floor_le (hn u i)
    have b := Nat.lt_floor_add_one (y u i)
    rw [e] at a b
    have c := Nat.floor_le (hn v i)
    have d := Nat.lt_floor_add_one (y v i)
    apply h₁.not_gt
    unfold y at *
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  have ht := Fintype.card_le_of_injective f inj
  simp only [Cube,Fintype.card_fun,Fintype.card_fin,Fintype.card_pi] at ht
  refine le_trans (b:=∏ i, (n i:ℝ)) (by exact_mod_cast ht) ?_
  refine prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => ?_)
  simp only [n,Nat.cast_add,Nat.cast_one]
  exact add_le_add (Nat.floor_le (by have := hl i;positivity)) le_rfl

end Graviterra.Isolation.Axis
