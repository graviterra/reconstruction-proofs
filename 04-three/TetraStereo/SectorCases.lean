module
public import TetraStereo.SectorPair

/-!
# Graviterra · The possible sectors of three further contacts
Michael J Reale, Ph.D. and ChatGPT Astra (AI)
-/
@[expose] public section
noncomputable section
namespace Graviterra.Frontier.SectorRow
open Graviterra.Criterion
variable {I D : Type} {w : I → D → ℕ} {X Y Z R S T : I}
set_option maxHeartbeats 700000

theorem mixed (law : SectorLaw w) (nd : [X,Y,Z,R,S,T].Nodup)
    (r : SectorRow w R X Y Z) (s : SectorRow w S X Y Z) (t : SectorRow w T Y X Z) : False :=
  noEqual law (by simp at nd ⊢; grind) r s
    ((equal law (by simp at nd ⊢; grind) r t).trans
      (equal law (by simp at nd ⊢; grind) s t).symm)

theorem separate (law : SectorLaw w) (nd : [X,Y,Z,R,S,T].Nodup)
    (r : SectorRow w R X Y Z) (s : SectorRow w S Y X Z) (t : SectorRow w T Z X Y) : False := by
  have rs : [X,Y,Z,R,S].Nodup := by simp at nd ⊢; grind
  have br := far law rs r s
  have cr : 1 < r.c := far law (by simp at nd ⊢; grind) r.swap t
  have bs := far law (by simp at nd ⊢; grind) s r
  have cs : 1 < s.c := far law (by simp at nd ⊢; grind) s.swap t.swap
  have re : r.b+r.c = r.P := by have := r.unit; omega
  have se : s.b+s.c = s.P := by have := s.unit; omega
  have e := equal law rs r s
  have u := divides law rs r s
  have ub : r.P ≤ r.b*s.P := e.le.trans (Nat.le_mul_of_pos_left _ r.posb)
  rw [min_eq_left ub] at u
  have u' := dvd_add u.2.2.1 u.2.2.2
  have eq : (r.b*s.b-1)+(r.b*s.c+r.c)+(r.b+1) = (r.b+1)*r.P := by
    have k := product law rs r s
    have v := congrArg (fun a => r.b * a) (se.trans e.symm)
    rw [Nat.mul_add] at v
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have d : r.P ∣ r.b + 1 := (Nat.dvd_add_iff_right u').mpr
    (eq.symm ▸ dvd_mul_left r.P (r.b+1))
  have := Nat.le_of_dvd (Nat.succ_pos _) d
  omega

theorem monotone (law : SectorLaw w) (nd : [X,Y,Z,R,S,T].Nodup)
    (r : SectorRow w R X Y Z) (s : SectorRow w S X Y Z) (t : SectorRow w T X Y Z)
    (h : r.b ≤ s.b) (k : s.b ≤ t.b) : False := by
  have rs : [X,Y,Z,R,S].Nodup := by simp at nd ⊢; grind
  obtain ⟨hb,hc⟩ := cross law rs r s h
  obtain ⟨_,ht⟩ := cross law (by simp at nd ⊢; grind) s t k
  have bs : 1 < s.b := by have := r.posb; omega
  have cs : 1 < s.c := by have := t.posc; omega
  have se : s.b+s.c = s.P := by have := s.unit; omega
  have re : r.b+r.c < r.P := by
    have l := r.sumle
    have m : r.P+1 ≠ r.b+r.c := by
      intro hm
      have e : r.c = 1 := r.swap.boundary (by simpa [swap,add_comm] using hm)
      omega
    have n := noEqual law rs r s
    by_contra! bad
    have rel := parallelRelation r s hb hc
    have a := law.circuit (show [R,Y,S,Z].Nodup by simp at nd ⊢; grind)
      r.posP (Nat.sub_pos_of_lt hb) s.posP (Nat.sub_pos_of_lt hc) rel
    exact n (a.1 (by omega)).2.1
  have b : r.b = 1 := by have := r.unit; omega
  have lb : s.b-1 < s.b*r.c-s.c := by
    have u := Nat.mul_le_mul_left s.b (show s.c+1 ≤ r.c by omega)
    rw [Nat.mul_add, Nat.mul_one] at u
    have v := Nat.le_mul_of_pos_left s.c s.posb
    omega
  have lg : s.b-1 < s.b*r.P+(s.b-1) - (s.P+(s.b*r.c-s.c)) := by
    have u := Nat.mul_le_mul_left s.b (show r.c+2 ≤ r.P by omega)
    rw [Nat.mul_add, Nat.mul_two] at u
    omega
  have rel :
      ((s.b*r.P:ℕ):ℝ) • counts (w R) + ((s.b-1:ℕ):ℝ) • counts (w X) =
      (s.P:ℝ) • counts (w S) + ((s.b*r.c-s.c:ℕ):ℝ) • counts (w Z) := by
    have le : s.c ≤ s.b*r.c := by omega
    funext i
    have u := congrFun r.eq i
    have v := congrFun s.eq i
    rw [b] at u
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_sub bs.le,
      Nat.cast_sub le, Nat.cast_mul, Nat.cast_one] at u v ⊢
    linear_combination (s.b:ℝ) * u - v
  have a := law.circuit (show [R,X,S,Z].Nodup by simp at nd ⊢; grind)
    (Nat.mul_pos s.posb r.posP) (Nat.sub_pos_of_lt bs) s.posP
      (lt_trans (Nat.sub_pos_of_lt bs) lb) rel
  have := (a.2 (by omega)).2.2.2.2.1
  omega

theorem together (law : SectorLaw w) (nd : [X,Y,Z,R,S,T].Nodup)
    (r : SectorRow w R X Y Z) (s : SectorRow w S X Y Z) (t : SectorRow w T X Y Z) : False := by
  rcases le_total r.b s.b with h|h
  · rcases le_total s.b t.b with k|k
    · exact monotone law nd r s t h k
    rcases le_total r.b t.b with l|l
    · exact monotone law (by simp at nd ⊢; grind) r t s l k
    exact monotone law (by simp at nd ⊢; grind) t r s l h
  rcases le_total r.b t.b with k|k
  · exact monotone law (by simp at nd ⊢; grind) s r t h k
  rcases le_total s.b t.b with l|l
  · exact monotone law (by simp at nd ⊢; grind) s t r l k
  exact monotone law (by simp at nd ⊢; grind) t s r l h

end Graviterra.Frontier.SectorRow
end
