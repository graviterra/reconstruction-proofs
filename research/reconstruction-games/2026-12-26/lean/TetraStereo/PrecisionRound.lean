module
public import TetraStereo.PrecisionBound
/-! Graviterra · Arithmetic precision for simultaneous law prescription. -/
@[expose] public noncomputable section
open Matrix Finset Filter Topology
open scoped Classical
namespace Graviterra.Construction.Precision
open Graviterra.Absorption.Small
variable {n k m : ℕ} {ε : ℝ}

variable {B : Scale (n+1)} {d : ℕ}

def round (d : ℕ) (x : ℝ) : ℚ := (⌊(d:ℝ) * x⌋:ℚ) / d
theorem round_den (h : 0 < d) (x : ℝ) : Den d (round d x) :=
  ⟨⌊(d:ℝ) * x⌋,mul_div_cancel₀ _ (by positivity)⟩

theorem round_track (h : 0 < d) {x : ℝ} (hx : |x| ≤ B.w 0) :
    Track (d:ℝ)⁻¹ (B.w 1) x (round d x:ℝ) := by
  have hp : (0:ℝ) < d := by positivity
  have h1 : (1:ℝ) ≤ d := by exact_mod_cast h
  have hc : |x - (round d x:ℝ)| ≤ (d:ℝ)⁻¹ := by
    simp only [round,Rat.cast_div,Rat.cast_natCast,Rat.cast_intCast]
    rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hp).mpr
      (by rw [mul_comm];exact Int.floor_le _))), ← one_div,sub_le_iff_le_add,
      ← add_div, le_div_iff₀ hp,mul_comm,add_comm]
    exact (Int.lt_floor_add_one _).le
  refine ⟨hx.trans (B.mono (by decide)),?_,hc.trans
    (le_mul_of_one_le_right (by positivity) (B.one _))⟩
  apply le_trans _ (B.twice 0)
  have hb := abs_sub_abs_le_abs_sub (round d x:ℝ) x
  rw [abs_sub_comm] at hb
  linarith [(inv_le_one_of_one_le₀ h1).trans (B.one 0)]

theorem product {A A' D D' : Mat n ℝ}
    (h : Close ε B k A A') (g : Close ε B k D D') (he : 0 ≤ ε) :
    Close ε B (k+2) (A*D) (A'*D') := by
  intro i j
  rw [Matrix.mul_apply,Matrix.mul_apply]
  exact Track.aggregate (fun t => (h i t).times (g t j) he) he

def AuxSize (R : ℝ) (p : Aux n ℝ) :=
  (∀ i j, |p.1 i j| ≤ R) ∧ (∀ i, |p.2.1 i| ≤ R) ∧
    (∀ i, |p.2.2.1 i| ≤ R) ∧ |p.2.2.2| ≤ R

def AuxDen (d : ℕ) (p : Aux n ℚ) :=
  (∀ i j, Den d (p.1 i j)) ∧ (∀ i, Den d (p.2.1 i)) ∧
    (∀ i, Den d (p.2.2.1 i)) ∧ Den d p.2.2.2

structure AuxClose (ε : ℝ) (B : Scale (n+1)) (k : ℕ) (p : Aux n ℝ) (r : Aux n ℚ) : Prop where
  mat : Close ε B k p.1 (cast r.1)
  fst : Close.Law ε B k p.2.1 (castv r.2.1)
  snd : Close.Law ε B k p.2.2.1 (castv r.2.2.1)
  last : Track ε (B.w k) p.2.2.2 (r.2.2.2:ℝ)

theorem quantize {p : Aux n ℝ} (h : AuxSize (B.w 0) p) :
    ∃ (ε : ℝ) (d : ℕ) (r : Aux n ℚ), 0 ≤ ε ∧ ε*B.w 60 ≤ 1 ∧ 0 < d ∧
      (d:ℝ) ≤ B.w 61 ∧ AuxDen d r ∧ AuxClose ε B 1 p r := by
  let d := ⌈B.w 60⌉₊
  have hd : B.w 60 ≤ (d:ℝ) := Nat.le_ceil _
  have hp : (0:ℝ) < d := (B.pos _).trans_le hd
  have hn : 0 < d := by exact_mod_cast hp
  let r : Aux n ℚ := (p.1.map (round d),round d ∘ p.2.1,round d ∘ p.2.2.1, round d p.2.2.2)
  refine ⟨(d:ℝ)⁻¹,d,r,by positivity,(inv_mul_le_iff₀ hp).mpr (by rwa [mul_one]),hn,?_,
    ⟨fun i j => round_den hn _,fun i => round_den hn _,fun i => round_den hn _,round_den hn _⟩,
    ⟨fun i j => round_track hn (h.1 i j),fun i => round_track hn (h.2.1 i),
     fun i => round_track hn (h.2.2.1 i),round_track hn h.2.2.2⟩⟩
  apply le_trans _ (B.twice 60)
  have hh : (d:ℝ) < _ := Nat.ceil_lt_add_one (B.pos 60).le
  linarith [B.one 60]

end Graviterra.Construction.Precision
