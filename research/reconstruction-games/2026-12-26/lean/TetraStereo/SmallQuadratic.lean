module
public import TetraStereo.SmallBits

@[expose] public section
/-! Graviterra · Encoding the diagonal quadratic construction. -/
noncomputable section
namespace Graviterra.Absorption.Small
open Finset Matrix Graviterra.Construction
variable {n k : ℕ} {B : Scale (n+1)} {α : ℝ}


variable {m : ℕ} {S : Scale m}

theorem cycle_bits {D : ℚ} (hD : Bits S k D) (i j) :
    Bits S (k+11) ((cycle (hi D) (lo D) (endHi D) (endLo D)).reward i j) := by
  have h4 : Bits S (k+1) 4 := by
    convert (Bits.two S k).add (Bits.two S k) using 1
    norm_num
  have h3 : Bits S (k+1) 3 := by
    convert (Bits.two S k).add (Bits.one S k) using 1
    norm_num
  have hs : Bits S (k+3) (slope D) :=
    (h4.mul (hD.add (Bits.one S k))).div (hD.bump (by omega))
  have hl : Bits S (k+4) (lo D) := (h3.bump (by omega)).div hs
  have hh : Bits S (k+6) (hi D) :=
    ((hs.mul (hD.bump (by omega))).bump (by omega)).sub ((Bits.two S _).mul hl)
  have ho : Bits S (k+6) (offset D) := by
    unfold offset
    rw [sq]
    exact (h4.bump (by omega)).add ((hs.mul hs).mul (hD.bump (by omega)))
  have hu : Bits S (k+4) (4*slope D) := (h4.bump (by omega)).mul hs
  have hz : Bits S (k+8) (endHi D) :=
    (ho.add (Bits.one S _)).div (hu.bump (by omega))
  have hd : Bits S (k+10) (endLo D) := ((hu.mul (hD.bump (by omega))).bump (by omega)).sub
    ((ho.bump (by omega)).mul hz)
  fin_cases i <;> fin_cases j <;> simp [cycle] <;>
    first | exact Bits.zero _ _ | exact hh.bump (by omega) | exact hl.bump (by omega)
          | exact hz.bump (by omega) | exact hd.bump (by omega)

theorem quad_raw (ha : Irrational α) (h : IsAlgebraic ℚ α)
    (hd : (minpoly ℚ α).natDegree = 2) (height : ℕ) (H : Source (minpoly ℚ α) height)
    (ht : (2:ℝ)^height ≤ S.w 0) :
    ∃ s b : ℚ, Bits S 1 s ∧ Bits S 1 b ∧ α^2 + s*α + b = 0 ∧ 2*α+(s:ℝ) ≠ 0 := by
  let p := minpoly ℚ α
  have hh : p.coeff 2 = 1 := hd ▸ (minpoly.monic h.isIntegral).coeff_natDegree
  obtain ⟨d',hp',hb',hq'⟩ := H
  have hs (i : ℕ) : Bits S 0 (p.coeff i) := by
    obtain ⟨z,hz,hn⟩ := hq' i
    have hden : (d':ℝ) ≤ S.w 0 := (by exact_mod_cast hb' : (d':ℝ) ≤ 2^height).trans ht
    refine ⟨z,d',by positivity,?_,by simpa using hden,?_⟩
    · rw [← Int.cast_abs,←Int.natCast_natAbs,Int.cast_natCast]
      exact (by exact_mod_cast hn : (z.natAbs:ℝ) ≤ 2^height).trans ht
    · rw [Int.cast_natCast,←hz,mul_div_cancel_left₀ _ (by positivity)]
  refine ⟨p.coeff 1,p.coeff 0,(hs 1).bump (by decide),(hs 0).bump (by decide),?_,?_⟩
  · have e := minpoly.aeval ℚ α
    change Polynomial.aeval α p = 0 at e
    have e2 : p.natDegree = 2 := hd
    rw [Polynomial.aeval_eq_sum_range,e2] at e
    simp [sum_range_succ,hh,Algebra.smul_def] at e
    linarith
  · intro e
    apply ha
    refine ⟨-p.coeff 1 / 2,?_⟩
    push_cast
    linarith


theorem quad_bits (ha : Irrational α) (h : IsAlgebraic ℚ α)
    (hd : (minpoly ℚ α).natDegree = 2) (height : ℕ) (H : Source (minpoly ℚ α) height)
    (ht : (2:ℝ)^height ≤ S.w 0) :
    ∃ G : Game (Fin 3) (Fin 3), G.loop = Eq ∧
      (∀ i j, Bits S 16 (G.reward i j)) ∧ G.Equalizers α := by
  obtain ⟨s,b,hs,hb,e,hk⟩ := quad_raw ha h hd height H ht
  let D : ℚ := s^2 - 4*b
  have h4 : Bits S 1 4 := by
    convert (Bits.two S 0).add (Bits.two S 0) using 1
    norm_num
  have hD : Bits S 3 D := by
    unfold D
    rw [sq];exact (hs.mul hs).sub (h4.mul hb)

  have he : (2*α+(s:ℝ))^2 = D := by
    dsimp [D];push_cast;linear_combination 4*e
  let G := cycle (hi D) (lo D) (endHi D) (endLo D)
  have hg (q : ℚ) (hq : Bits S 0 q) (i j) :
      Bits S 16 ((affine G (-s/2) (q/2)).reward i j) := by
    exact ((hs.neg.div (Bits.two S _)).bump (by decide)).add
      (((hq.div (Bits.two S _)).bump (by decide)).mul (cycle_bits hD i j))
  rcases hk.lt_or_gt with h1|h1
  · have h2 := radical D (-(2*α+s)) (neg_pos.mpr h1) (by rw [neg_sq,he])
    refine ⟨affine G (-s/2) (-1/2),rfl,hg _ (Bits.one S _).neg,?_⟩
    convert affine_equal G h2 (-s/2) (-1/2) using 1
    push_cast
    ring
  · refine ⟨affine G (-s/2) (1/2),rfl,hg _ (Bits.one S _),?_⟩
    convert affine_equal G (radical D _ h1 he) (-s/2) (1/2) using 1
    push_cast
    ring

end Graviterra.Absorption.Small
