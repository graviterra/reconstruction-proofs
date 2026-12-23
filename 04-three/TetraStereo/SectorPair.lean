module
public import TetraStereo.SectorDefs
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Data.Nat.GCD.Basic
/-!
# Graviterra · Comparing two contacts in the determinant coordinates
Michael J Reale, Ph.D. and ChatGPT Astra (AI)
-/
@[expose] public section
noncomputable section
namespace Graviterra.Frontier.SectorRow
open Graviterra.Criterion
variable {I D : Type} {w : I → D → ℕ} {X Y Z R S : I}
set_option maxHeartbeats 700000

def swap (r : SectorRow w R X Y Z) : SectorRow w R X Z Y :=
  ⟨r.P, r.c, r.b, r.posP, r.posc, r.posb, r.cle, r.ble, by have := r.sumle; omega,
    by have := r.unit; omega, r.gcdC, r.gcdB, by rw [r.eq, add_comm]⟩

theorem boundary (r : SectorRow w R X Y Z) (h : r.P+1 = r.b+r.c) : r.b = 1 := by
  rcases r.unit with l|l|l
  · exact l
  · have eq : r.b = r.P := by omega
    have cop := r.gcdB
    rw [eq] at cop
    simpa [eq, Nat.Coprime] using cop
  omega

theorem decreasing (law : SectorLaw w) (nd : [X,Y,Z,R,S].Nodup)
    (r : SectorRow w R X Y Z) (s : SectorRow w S X Y Z)
    (hb : r.b ≤ s.b) : s.c < r.c := by
  by_contra! hc
  obtain ⟨f, z, pos⟩ := law.expose S
  simp at nd
  have hr := congrArg f r.eq
  have hs := congrArg f s.eq
  simp only [map_add, map_smul, smul_eq_mul, z, mul_zero, zero_add] at hr hs
  have p := mul_pos (Nat.cast_pos (α := ℝ) |>.mpr r.posP) (pos R (by grind))
  have b := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hb)
    (pos Y (by grind)).le
  have c := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hc)
    (pos Z (by grind)).le
  linarith only [hr, hs, p, b, c]

theorem cross (law : SectorLaw w) (nd : [X,Y,Z,R,S].Nodup)
    (r : SectorRow w R X Y Z) (s : SectorRow w S X Y Z)
    (hb : r.b ≤ s.b) : r.b < s.b ∧ s.c < r.c := by
  have h := decreasing law nd r s hb
  refine ⟨lt_of_not_ge fun he => ?_, h⟩
  exact (decreasing law (by simp at nd ⊢; grind) s r he).asymm h

theorem parallelRelation (r : SectorRow w R X Y Z) (s : SectorRow w S X Y Z)
    (hb : r.b < s.b) (hc : s.c < r.c) :
    (r.P:ℝ) • counts (w R) + ((s.b-r.b:ℕ):ℝ) • counts (w Y) =
    (s.P:ℝ) • counts (w S) + ((r.c-s.c:ℕ):ℝ) • counts (w Z) := by
  funext i
  have u := congrFun r.eq i
  have v := congrFun s.eq i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_sub hb.le,
    Nat.cast_sub hc.le] at u v ⊢
  linear_combination u - v

theorem noEqualOrdered (law : SectorLaw w) (nd : [X,Y,Z,R,S].Nodup)
    (r : SectorRow w R X Y Z) (s : SectorRow w S X Y Z) (h : r.b ≤ s.b) :
    r.P ≠ s.P := by
  intro eq
  obtain ⟨hb,hc⟩ := cross law nd r s h
  have rel := parallelRelation r s hb hc
  have l : s.b-r.b < r.P := by have := r.posb; have := s.ble; omega
  have m : r.c-s.c < s.P := by have := s.posc; have := r.cle; omega
  rcases lt_trichotomy (s.P+(r.c-s.c)) (r.P+(s.b-r.b)) with lt|e|gt
  · have a := law.circuit (show [R,Y,S,Z].Nodup by simp at nd ⊢; grind)
      r.posP (Nat.sub_pos_of_lt hb) s.posP (Nat.sub_pos_of_lt hc) rel
    have := (a.2 lt).2.2.2.2.2.1
    omega
  · have a := law.circuit (show [R,Y,S,Z].Nodup by simp at nd ⊢; grind)
      r.posP (Nat.sub_pos_of_lt hb) s.posP (Nat.sub_pos_of_lt hc) rel
    exact l.ne (a.1 e.symm).1.symm
  · have a := law.circuit (show [S,Z,R,Y].Nodup by simp at nd ⊢; grind)
      s.posP (Nat.sub_pos_of_lt hc) r.posP (Nat.sub_pos_of_lt hb) rel.symm
    have := (a.2 gt).2.2.2.2.2.1
    omega

theorem noEqual (law : SectorLaw w) (nd : [X,Y,Z,R,S].Nodup)
    (r : SectorRow w R X Y Z) (s : SectorRow w S X Y Z) : r.P ≠ s.P := by
  rcases le_total r.b s.b with h|h
  · exact noEqualOrdered law nd r s h
  exact (noEqualOrdered law (by simp at nd ⊢; grind) s r h).symm

theorem eliminate (r : SectorRow w R X Y Z) (s : SectorRow w S Y X Z) :
    (r.P:ℝ) • counts (w R) + ((r.b*s.P:ℕ):ℝ) • counts (w S) + counts (w X) =
    ((r.b*s.b:ℕ):ℝ) • counts (w X) + ((r.b*s.c+r.c:ℕ):ℝ) • counts (w Z) := by
  funext i
  have u := congrFun r.eq i
  have v := congrFun s.eq i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_mul, Nat.cast_add] at u v ⊢
  linear_combination u + (r.b:ℝ) * v

theorem product (law : SectorLaw w) (nd : [X,Y,Z,R,S].Nodup)
    (r : SectorRow w R X Y Z) (s : SectorRow w S Y X Z) : 1 < r.b*s.b := by
  by_contra! h
  have eq : r.b*s.b = 1 := by have := Nat.mul_pos r.posb s.posb; omega
  obtain ⟨f, z, pos⟩ := law.expose Z
  simp at nd
  have e := congrArg f (eliminate r s)
  simp only [map_add, map_smul, smul_eq_mul, eq, Nat.cast_one, one_mul, z, mul_zero,
    add_zero] at e
  have p := mul_pos (Nat.cast_pos (α := ℝ) |>.mpr r.posP) (pos R (by grind))
  have q := mul_pos (Nat.cast_pos (α := ℝ) |>.mpr (Nat.mul_pos r.posb s.posP))
    (pos S (by grind))
  linarith only [p,q,e]

theorem gap (r : SectorRow w R X Y Z) (s : SectorRow w S Y X Z)
    (prod : 1 < r.b*s.b) :
    (r.b*s.b-1)+(r.b*s.c+r.c) < r.P+r.b*s.P := by
  have l := r.sumle
  have m := s.sumle
  by_cases h : r.P+1 = r.b+r.c
  · have hs : s.b+s.c < s.P+1 := by
      by_contra! hx
      have := s.boundary (le_antisymm hx m)
      rw [r.boundary h, this] at prod
      omega
    have E := Nat.mul_lt_mul_of_pos_left hs r.posb
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one] at E
    omega
  · have E := Nat.mul_le_mul_left r.b m
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one] at E
    omega

theorem divides (law : SectorLaw w) (nd : [X,Y,Z,R,S].Nodup)
    (r : SectorRow w R X Y Z) (s : SectorRow w S Y X Z) :
    min r.P (r.b*s.P) ∣ r.P ∧ min r.P (r.b*s.P) ∣ r.b*s.P ∧
    min r.P (r.b*s.P) ∣ r.b*s.b-1 ∧ min r.P (r.b*s.P) ∣ r.b*s.c+r.c := by
  have prod := product law nd r s
  have pos : 0 < r.b*s.c+r.c := by have := r.posc; omega
  have rel :
      (r.P:ℝ) • counts (w R) + ((r.b*s.P:ℕ):ℝ) • counts (w S) =
      ((r.b*s.b-1:ℕ):ℝ) • counts (w X) + ((r.b*s.c+r.c:ℕ):ℝ) • counts (w Z) := by
    have a := eliminate r s
    rw [Nat.cast_sub prod.le, Nat.cast_one, sub_smul, one_smul]
    rw [← add_sub_right_comm, ← a, add_sub_cancel_right]
  have eq := law.circuit (show [R,S,X,Z].Nodup by simp at nd ⊢; grind)
    r.posP (Nat.mul_pos r.posb s.posP) (Nat.sub_pos_of_lt prod) pos rel
  obtain ⟨a,b,c,d,_⟩ := eq.2 (gap r s prod)
  exact ⟨a,b,c,d⟩

theorem noLess (law : SectorLaw w) (nd : [X,Y,Z,R,S].Nodup)
    (r : SectorRow w R X Y Z) (s : SectorRow w S Y X Z) : ¬ r.P < s.P := by
  intro h
  have u := divides law nd r s
  have v := divides law (by simp at nd ⊢; grind) s r
  have ub : r.P ≤ r.b*s.P := h.le.trans (Nat.le_mul_of_pos_left _ r.posb)
  rw [min_eq_left ub] at u
  have d : s.b = 1 := by
    rcases le_total s.P (s.b*r.P) with l|l
    · rw [min_eq_left l] at v
      exact False.elim (h.not_ge (Nat.le_of_dvd r.posP (s.gcdB.dvd_of_dvd_mul_left v.2.1)))
    · rw [min_eq_right l] at v
      have e : s.b ∣ s.P := dvd_trans (dvd_mul_right _ _) v.1
      simpa [Nat.Coprime, Nat.gcd_eq_right e] using s.gcdB
  have g := product law nd r s
  rw [d, mul_one] at u g
  have k := Nat.le_of_dvd (Nat.sub_pos_of_lt g) u.2.2.1
  have := r.ble
  omega

theorem equal (law : SectorLaw w) (nd : [X,Y,Z,R,S].Nodup)
    (r : SectorRow w R X Y Z) (s : SectorRow w S Y X Z) : r.P = s.P :=
  le_antisymm (le_of_not_gt (noLess law (by simp at nd ⊢; grind) s r))
    (le_of_not_gt (noLess law nd r s))

theorem far (law : SectorLaw w) (nd : [X,Y,Z,R,S].Nodup)
    (r : SectorRow w R X Y Z) (s : SectorRow w S Y X Z) : 1 < r.b := by
  have u := divides law nd r s
  have e := equal law nd r s
  have ub : r.P ≤ r.b*s.P := e.le.trans (Nat.le_mul_of_pos_left _ r.posb)
  rw [min_eq_left ub] at u
  have g := product law nd r s
  by_contra! h
  have k : r.b = 1 := by have := r.posb; omega
  rw [k, one_mul, one_mul] at u
  rw [k, one_mul] at g
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt g) u.2.2.1
  have := s.ble
  omega

end Graviterra.Frontier.SectorRow
end
