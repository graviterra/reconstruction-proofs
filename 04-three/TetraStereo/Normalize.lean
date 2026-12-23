module
public import TetraStereo.SectorDefs
public import TetraStereo.Width

@[expose] public section
/-!
# Graviterra · Normalizing the three sectors at a maximal determinant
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
lemma normalize_sector (law : SectorLaw w) {R X Y Z : I}
    (dist : [R,X,Y,Z].Nodup)
    {p u b c : ℕ} (hp : 0 < p) (hu : 0 < u) (hb : 0 < b) (hc : 0 < c)
    (lu : u ≤ p) (lb : b ≤ p) (lc : c ≤ p)
    (rel : (p:ℝ) • counts (w R) + (u:ℝ) • counts (w X) =
      (b:ℝ) • counts (w Y) + (c:ℝ) • counts (w Z)) :
    Nonempty (SectorRow w R X Y Z) := by
  have rule := law.circuit dist hp hu hb hc rel
  have key : u ∣ p ∧ u ∣ b ∧ u ∣ c ∧ (u = b ∨ u = c ∨ b+c = p) ∧ b+c ≤ p+u ∧
      Nat.Coprime (p/u) (b/u) ∧ Nat.Coprime (p/u) (c/u) := by
    rcases lt_trichotomy (b+c) (p+u) with lt|eq|gt
    · obtain ⟨dp,_,db,dc,h,_,co,co'⟩ := rule.2 lt
      rw [min_eq_right lu] at dp db dc h co co'
      rw [max_eq_left lu] at co co'
      exact ⟨dp,db,dc,by omega,lt.le,co,co'⟩
    · obtain ⟨e,f,g⟩ := rule.1 eq.symm
      subst p
      subst b
      subst c
      simp [Nat.div_self hu]
    have perm : [Y,Z,R,X].Nodup := by simp at dist ⊢;grind
    have := (law.circuit perm hb hc hp hu rel.symm).2 gt
    omega
  obtain ⟨⟨P,rfl⟩,⟨B,rfl⟩,⟨C,rfl⟩,unit,le,g,h⟩ := key
  simp only [Nat.mul_div_cancel_left _ hu] at g h
  have zp : 0 < P := Nat.pos_of_mul_pos_left hp
  have zb : 0 < B := Nat.pos_of_mul_pos_left hb
  have zc : 0 < C := Nat.pos_of_mul_pos_left hc
  rw [← Nat.mul_add] at le
  have sum : B+C ≤ P+1 := Nat.le_of_mul_le_mul_left (by rwa [Nat.mul_add u P,Nat.mul_one]) hu
  have one : B = 1 ∨ C = 1 ∨ B+C=P := by
    rcases unit with e|e|e
    · exact Or.inl (Nat.eq_of_mul_eq_mul_left hu (by rwa [Nat.mul_one,eq_comm]))
    · exact Or.inr (Or.inl (Nat.eq_of_mul_eq_mul_left hu (by rwa [Nat.mul_one,eq_comm])))
    exact Or.inr (Or.inr (Nat.eq_of_mul_eq_mul_left hu (by rwa [Nat.mul_add])))
  refine ⟨⟨P,B,C,zp,zb,zc,Nat.le_of_mul_le_mul_left lb hu,
    Nat.le_of_mul_le_mul_left lc hu,sum,one,g,h,?_⟩⟩
  simp only [Nat.cast_mul,mul_smul,← smul_add] at rel
  exact (smul_right_injective (D → ℝ) (Nat.cast_ne_zero.mpr hu.ne' : (u:ℝ) ≠ 0)) rel

end Graviterra.Frontier
end
