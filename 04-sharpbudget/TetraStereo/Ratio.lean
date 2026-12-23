module
public import TetraStereo.Six
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Graviterra · Sharpness of the least-budget inequality
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/

noncomputable section
namespace Graviterra.Double
open Finset Replication.FiniteBudget Graviterra.Capacity Graviterra.Budgets

def countVec (x y z t : ℤ) : Pt := ![(x+z).toNat,(y+z).toNat,z.toNat,t.toNat]

lemma count_properties {n : ℕ} {x y z t : ℤ} (h : legal n x y z t) :
    projX (countVec x y z t) = x ∧ projY (countVec x y z t) = y ∧
    (cost (countVec x y z t) : ℤ) = x+y+3*z+t ∧ cost (countVec x y z t) ≤ n := by
  unfold legal at h
  simp [projX,projY,countVec,cost,Fin.sum_univ_succ]
  omega

lemma projected (a : Row) {n x y z t : ℤ} (h : legal n x y z t) :
    eval a (countVec x y z t) =
      a 0*x + a 1*y + (a 0+a 1+a 2)*z + a 3*t := by
  have e1 : ((x+z).toNat : ℝ) = x+ (z : ℝ) := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg h.1,Int.cast_add]
  have e2 : ((y+z).toNat : ℝ) = y+ (z : ℝ) := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg h.2.1,Int.cast_add]
  have e3 : (z.toNat : ℝ) = z := by rw [← Int.cast_natCast,Int.toNat_of_nonneg h.2.2.1]
  have e4 : (t.toNat : ℝ) = t := by rw [← Int.cast_natCast,Int.toNat_of_nonneg h.2.2.2.1]
  simp [eval,countVec,Fin.sum_univ_succ,e1,e2,e3,e4]
  ring

lemma span_by {n : ℕ} {P : ℤ → ℤ → ℤ → ℤ → Prop} {a : Row} {H : Pt → ℝ}
    (span : full P) (valid : ∀ x y z t, P x y z t → legal n x y z t)
    (hit : ∀ x y z t, P x y z t → eval a (countVec x y z t) = H (countVec x y z t)) :
    Ties.dim (active a H n) = Fintype.card (Fin 4) := by
  apply (full_iff _ _ _).mpr
  intro b hb
  have eq := span (a 0-b 0) (a 1-b 1) ((a 0+a 1+a 2)-(b 0+b 1+b 2)) (a 3-b 3)
  have values (x y z t) (h : P x y z t) :
      (a 0-b 0)*x + (a 1-b 1)*y + ((a 0+a 1+a 2)-(b 0+b 1+b 2))*z + (a 3-b 3)*t = 0 := by
    have hh := valid _ _ _ _ h
    have hv := hit _ _ _ _ h
    have he := hv.trans (hb _ (count_properties hh).2.2.2 hv).symm
    rw [projected a hh,projected b hh] at he
    linear_combination he
  obtain ⟨e1,e2,e3,e4⟩ := eq values
  funext i
  fin_cases i <;> simp <;> linarith

theorem six_ready (n : ℕ) (hn : 12 ≤ n) (d : Bool) :
    Ready (profiles n d) (height n d) n := by
  have time : (12:ℤ) ≤ n := by omega
  rintro (⟨i,j⟩|i)
  · obtain ⟨⟨x,y,z,t,h,hx,hy,gap⟩,sp⟩ := common n (sgn i) (sgn j) time (sgn_pair i) (sgn_pair j)
    obtain ⟨ex,ey,ec,le⟩ := count_properties h
    refine ⟨⟨countVec x y z t,le,?_⟩,?_⟩
    · apply common_strict n d i j (by omega) <;> simp only [ex,ey,ec] <;> assumption
    apply span_by sp (fun _ _ _ _ h => h.1)
    rintro x y z t ⟨h,hx,hy,gap⟩
    obtain ⟨ex,ey,ec,_⟩ := count_properties h
    apply records_high (maxima n d)
    apply common_strict n d i j (by omega) <;> simp only [ex,ey,ec] <;> assumption
  obtain ⟨⟨x,y,z,t,h,hpos,gap⟩,sp⟩ :=
    extra n (sgn i) (other d i) time (sgn_pair i) (other_pair d i)
  obtain ⟨ex,ey,ec,le⟩ := count_properties h
  refine ⟨⟨countVec x y z t,le,?_⟩,?_⟩
  · apply extra_strict n d i <;> simp only [ex,ey,ec,← sgn_add] <;> assumption
  apply span_by sp (fun _ _ _ _ h => h.1)
  rintro x y z t ⟨h,hpos,gap⟩
  obtain ⟨ex,ey,ec,_⟩ := count_properties h
  apply extra_match n d i <;> simp only [ex,ey,ec,← sgn_add] <;> assumption

theorem agreement (n : ℕ) (hn : 12 ≤ n) (p : Pt) (hp : cost p < 2*n) :
    height n false p = height n true p := by
  have eq := (cutoff n (by omega)).1 (projX p) (projY p) (cost p) (by omega)
  exact congrArg (fun z : ℤ => (z : ℝ)) eq

theorem disagreement (n : ℕ) (hn : 12 ≤ n) :
    ∃ p, cost p = 2*n ∧ height n false p = 2 ∧ height n true p = 0 := by
  obtain ⟨h,e₁,e₂⟩ := (cutoff n (by omega)).2.1
  have h' : legal (↑(2*n:ℕ)) 1 1 0 (2*(n:ℤ)-2) := by push_cast; exact h
  obtain ⟨ex,ey,ec,_⟩ := count_properties h'
  let p := countVec 1 1 0 (2*(n:ℤ)-2)
  have ep : (cost p : ℤ) = 2*(n:ℤ) := by unfold p; omega
  refine ⟨p,by omega,?_⟩
  unfold height
  rw [ep]
  simp only [p,ex,ey,side,ite_true,Bool.false_eq_true,ite_false,e₁,e₂]
  norm_num

theorem exact_ratio (n : ℕ) (hn : 12 ≤ n) (d : Bool) :
    Fintype.card Ix = 6 ∧
    IsLeast {R | Ready (profiles n d) (height n d) R} n ∧
    IsLeast {L | Known (profiles n d) (height n d) L} (2*n) := by
  have lower (L : ℕ) (hl : Known (profiles n d) (height n d) L) : 2*n ≤ L := by
    by_contra! le
    have same (p : Pt) (hp : cost p ≤ L) : height n (!d) p = height n d p := by
      cases d
      · exact (agreement n hn p (by omega)).symm
      exact agreement n hn p (by omega)
    obtain ⟨e,he⟩ := hl Ix (profiles n (!d)) le_rfl (fun p hp => by
      unfold Records; rw [← same p hp]; exact maxima n (!d) p)
    obtain ⟨p,_,h₁,h₂⟩ := disagreement n hn
    have eq : height n (!d) p = height n d p := by
      obtain ⟨j,hj⟩ := (maxima n (!d) p).2
      obtain ⟨i,hi⟩ := (maxima n d p).2
      refine le_antisymm ?_ ?_
      · obtain ⟨k,rfl⟩ := e.surjective j
        rw [he] at hj
        exact hj.symm.trans_le ((maxima n d p).1 _)
      rw [← he i] at hi
      exact hi.symm.trans_le ((maxima n (!d) p).1 _)
    cases d <;> simp [h₁,h₂] at eq
  have ready := six_ready n hn d
  refine ⟨by simp [Ix],⟨ready,?_⟩,⟨doubled_suffices (maxima n d) ready,fun L h => lower L h⟩⟩
  intro R h
  have bound := lower (2*R) (doubled_suffices (maxima n d) h)
  omega

end Graviterra.Double
end
