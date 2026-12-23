module
public import TetraStereo.Normalize

@[expose] public section
/-!
# Graviterra · The signs of a maximal volume expansion
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/
noncomputable section
namespace Graviterra.Frontier
open Finset Replication.FiniteBudget Graviterra.Criterion
open scoped Classical
variable {I D : Type} [Fintype D]
variable {N : ℕ} {w : I → D → ℕ} {q : D → ℕ}
set_option maxHeartbeats 1600000


omit [Fintype D] in
lemma signed_sector (law : SectorLaw w) {R X Y Z : I} (dist : [R,X,Y,Z].Nodup)
    {p : ℕ} {a b c : ℤ} (hp : 0 < p)
    (ha : a.natAbs ≤ p) (hb : b.natAbs ≤ p) (hc : c.natAbs ≤ p)
    (rel : (p:ℝ) • counts (w R) = (a:ℝ) • counts (w X) +
      (b:ℝ) • counts (w Y) + (c:ℝ) • counts (w Z)) :
    Placed w R X Y Z := by
  have two (U V W : I) (dis : [R,U,V,W].Nodup)
      (u v t : ℤ) (h : (p:ℝ) • counts (w R) = (u:ℝ) • counts (w U) +
        (v:ℝ) • counts (w V) + (t:ℝ) • counts (w W)) : 0 < v ∨ 0 < t := by
    obtain ⟨f,z,pos⟩ := law.expose U
    have e := congrArg f h
    simp only [map_add,map_smul,z,smul_eq_mul,mul_zero,zero_add] at e
    simp at dis
    have pp := mul_pos (Nat.cast_pos.mpr hp : (0:ℝ) < p) (pos R (by grind))
    by_contra! bad
    linarith only [pp,e,mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr bad.1) (pos V (by grind)).le,
      mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr bad.2) (pos W (by grind)).le]
  have d2 : [R,Y,X,Z].Nodup := by simp at dist ⊢;grind
  have d3 : [R,Z,X,Y].Nodup := by simp at dist ⊢;grind
  have st := two X Y Z dist a b c rel
  have rt := two Y X Z d2 b a c (by rw [rel];abel)
  have rs := two Z X Y d3 c a b (by rw [rel];abel)
  have extract (U V W : I) (dis : [R,U,V,W].Nodup)
      (u v t : ℤ) (un : u < 0) (vp : 0 < v) (tp : 0 < t)
      (lu : u.natAbs ≤ p) (lv : v.natAbs ≤ p) (lt : t.natAbs ≤ p)
      (h : (p:ℝ) • counts (w R) = (u:ℝ) • counts (w U) +
        (v:ℝ) • counts (w V) + (t:ℝ) • counts (w W)) : Nonempty (SectorRow w R U V W) := by
    refine normalize_sector law dis hp (by omega) (by omega) (by omega) lu lv lt ?_
    have eu : (u.natAbs:ℝ) = -(u:ℝ) := by
      rw [← Int.cast_natCast,show (u.natAbs:ℤ) = -u by omega,Int.cast_neg]
    have ev : (v.natAbs:ℝ) = (v:ℝ) := by
      rw [← Int.cast_natCast,show (v.natAbs:ℤ) = v by omega]
    have et : (t.natAbs:ℝ) = (t:ℝ) := by
      rw [← Int.cast_natCast,show (t.natAbs:ℤ) = t by omega]
    rw [eu,ev,et,h,neg_smul];abel
  by_cases ea : a < 0
  · exact Or.inl (extract X Y Z dist a b c ea (by omega) (by omega) ha hb hc rel)
  by_cases eb : b < 0
  · exact Or.inr (Or.inl (extract Y X Z d2 b a c eb (by omega) (by omega) hb ha hc (by rw [rel];abel)))
  by_cases ec : c < 0
  · exact Or.inr (Or.inr (extract Z X Y d3 c a b ec (by omega) (by omega) hc ha hb (by rw [rel];abel)))
  obtain ⟨f,z,pos⟩ := law.expose R
  have e := congrArg f rel
  simp only [map_add,map_smul,z,smul_eq_mul,mul_zero] at e
  simp at dist
  have ax := mul_nonneg (show (0:ℝ) ≤ a by exact_mod_cast (not_lt.mp ea)) (pos X (by grind)).le
  have by' := mul_nonneg (show (0:ℝ) ≤ b by exact_mod_cast (not_lt.mp eb)) (pos Y (by grind)).le
  have cz := mul_nonneg (show (0:ℝ) ≤ c by exact_mod_cast (not_lt.mp ec)) (pos Z (by grind)).le
  rcases st with h|h
  · linarith only [e,ax,cz,mul_pos (Int.cast_pos.mpr h) (pos Y (by grind))]
  linarith only [e,ax,by',mul_pos (Int.cast_pos.mpr h) (pos Z (by grind))]

end Graviterra.Frontier
end
