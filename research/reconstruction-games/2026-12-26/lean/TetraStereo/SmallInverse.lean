module
public import TetraStereo.SmallGrid

@[expose] public section
/-! Graviterra · Bit bounds via a single denominator per matrix. -/
noncomputable section
namespace Graviterra.Absorption.Small
open Finset Matrix Graviterra.Construction
variable {n m k : ℕ} {S : Scale m} {A : Sq m ℚ}

theorem rat_det (A : Sq m ℚ) : (A.det : ℝ) = (liftQ A).det :=
  RingHom.map_det (algebraMap ℚ ℝ) A

theorem rat_adjugate (A : Sq m ℚ) : liftQ A.adjugate = (liftQ A).adjugate :=
  RingHom.map_adjugate (algebraMap ℚ ℝ) A

namespace Grid

theorem dpow (S : Scale m) {d : ℕ} (h : (d:ℝ) ≤ S.w k) {r : ℕ} (hr : r ≤ 2*m) :
    ((d^r : ℕ) : ℝ) ≤ S.w (k+1) := by
  rw [Nat.cast_pow]
  exact (pow_le_pow_left₀ (by positivity) h r).trans (S.power k (by omega))

theorem nonzero (h : Grid S k A) (ha : A.det ≠ 0) :
    1 ≤ S.w (k+1) * |(liftQ A).det| := by
  obtain ⟨d,hp,hd,hq⟩ := h.2
  rw [← rat_det]
  exact (Den.lower (by positivity) (Den.determinant hq) ha).trans
    (mul_le_mul_of_nonneg_right (dpow S hd (by omega)) (abs_nonneg _))

theorem inv (h : Grid S k A) (ha : A.det ≠ 0) : Grid S (k+2) A⁻¹ := by
  obtain ⟨d,hp,hd,hq⟩ := h.2
  have hl := dpow S hd (show m ≤ 2*m by omega)
  have hp' := S.pos (k+1)
  obtain ⟨z,hz⟩ := Den.determinant hq
  have hn : z ≠ 0 := by
    intro e
    rw [e,Int.cast_zero] at hz
    exact ha ((mul_eq_zero.mp hz).resolve_left (by positivity))
  have hscale : ∀ x : ℚ, |(x:ℝ)| ≤ S.w (k+1) →
      ((d^m : ℕ) : ℝ)*|(x:ℝ)| ≤ S.w (k+2) := by
    intro x hx
    apply le_trans (mul_le_mul hl hx (abs_nonneg _) hp'.le)
    rw [← sq]
    exact S.power _ (by omega)
  have he (i j : Fin m) : (z : ℚ) * A⁻¹ i j = (d^m : ℕ)*A.adjugate i j := by
    rw [← hz,Matrix.inv_def,Matrix.smul_apply,smul_eq_mul,Ring.inverse_eq_inv]
    field_simp
  refine ⟨fun i j => ?_,z.natAbs,Int.natAbs_pos.mpr hn,?_,fun i j => ?_⟩
  · have eq : (z : ℝ) * (A⁻¹ i j : ℝ) = ((d^m : ℕ) : ℝ) * (A.adjugate i j : ℝ) := by
      exact_mod_cast he i j
    have hz' : (1:ℝ) ≤ |(z:ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hn
    apply le_trans (le_mul_of_one_le_left (abs_nonneg _) hz')
    rw [← abs_mul,eq,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    apply hscale
    rw [← liftQ_apply,rat_adjugate]
    exact ((h.fit.adj le_rfl) i j).a
  · rw [← Den.clear hz]
    apply hscale
    rw [rat_det]
    exact (h.fit.determinant le_rfl).a
  · obtain ⟨u,hu⟩ := Den.adj hq i j
    have e := (he i j).trans hu
    by_cases hpos : 0 ≤ z
    · exact ⟨u,by rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_nonneg hpos,e]⟩
    · exact ⟨-u,by rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_neg (lt_of_not_ge hpos),
        Int.cast_neg,neg_mul,e,Int.cast_neg]⟩

variable {X : Mat n ℚ} {B : Scale (n+1)}

theorem observation (h : Grid B k X) : Grid B (k+1) (obs X) := by
  obtain ⟨d,hp,hd,hq⟩ := h.2
  refine ⟨fun i j => ?_,d^(n+1),by positivity,dpow B hd (by omega),fun i j => ?_⟩
  · change |liftQ (X^i.val) 0 j| ≤ _
    rw [map_pow]
    exact (h.fit.powers le_rfl i.val (by omega) 0 j).a
  · exact (Den.powers hq i.val 0 j).lift (pow_dvd_pow d i.isLt.le)

theorem orbit (h : Grid B k X) (ho : (obs X).det ≠ 0) :
    Grid B (k+5) (frame X) := by
  let Y := (obs X)⁻¹
  have hi : Grid B (k+3) Y := h.observation.inv ho
  obtain ⟨d,hp,hd,hq⟩ := h.2
  obtain ⟨r,hp',hr,hq'⟩ := hi.2
  have eq (i j : Fin (n+1)) :
      frame X i j = (X^j.val * Y) i (Fin.last n) := by
    change (X^j.val *ᵥ Y *ᵥ Pi.single (Fin.last n) 1) i = _
    rw [mulVec_mulVec]
    simp [mulVec,dotProduct,Pi.single_apply]
  refine ⟨fun i j => ?_,d^(n+1)*r,by positivity,?_,fun i j => ?_⟩
  · have hg : Grid B (k+3) (X^j.val) := by
      apply bump (k := k+1) _ (by omega)
      refine ⟨fun a b => ?_,d^(n+1),by positivity,dpow B hd (by omega),
        fun a b => (Den.powers hq j.val a b).lift (pow_dvd_pow d j.isLt.le)⟩
      rw [← liftQ_apply,map_pow]
      exact (h.fit.powers le_rfl j.val (by omega) a b).a
    rw [eq]
    exact (hg.mul hi).1 _ _
  · rw [Nat.cast_mul]
    have hl := (dpow B hd (show n+1 ≤ 2*(n+1) by omega)).trans (B.mono (show k+1 ≤ k+3 by omega))
    apply le_trans (mul_le_mul hl hr (by positivity) (B.pos _).le)
    rw [← sq]
    exact (B.power _ (by omega)).trans (B.mono (by omega))
  · rw [eq,Matrix.mul_apply]
    exact Den.sum (fun a => ((Den.powers hq j.val i a).lift
      (pow_dvd_pow d j.isLt.le)).mul (hq' _ _))

end Grid
end Graviterra.Absorption.Small
