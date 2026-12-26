module
public import TetraStereo.IsolationBalance
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
@[expose] public noncomputable section
open Finset Matrix Module
open scoped Classical
namespace Graviterra.Isolation
open Graviterra.Absorption
variable {d k R H : ℕ} {B : ℤ} {x : Word d} {g : Gaps d k}



def residualCap (x : Word d) : ℕ := ((size x).toNat+1)^2*(d+1) + ((size x).toNat+1)*(d+1)

theorem missing_row (h : isolates g x B) (hd : 0 < d) (hg : bounded g H)
    (hr : 0 < R) (hb : (R:ℤ)*(size x+d) ≤ B) (no : ¬EqTest g x) :
    ∃ (v : Idx k → ℝ) (a : Idx k), v a = 0 ∧ (∀ j, 0 ≤ v j) ∧
      1 ≤ 2*∑ j, v j ∧ (∑ j, v j) ≤ 1 ∧
      ∀ i, |(R:ℝ)*value g v i| ≤ residualCap x * H := by
  obtain ⟨u,hu⟩ := mass_bound h hd hg hr hb
  let T := (d+1:ℝ)*H
  let c := (size x:ℝ)+1
  have sx : 0 ≤ size x := sum_nonneg fun i _ => (h.pos i).le
  have cp : 0 ≤ c := by unfold c;positivity
  have tp : 0 ≤ T := by unfold T;positivity
  have ep : (residualCap x:ℝ)*H = c*(c*T)+c*T := by
    unfold residualCap c T
    have e : ((size x).toNat:ℝ) = size x := by exact_mod_cast Int.toNat_of_nonneg sx
    push_cast
    rw [e]
    ring
  have uc (i) : |(R:ℝ)*value g u.p i| ≤ c*T := two_sided h u.p u.nonneg tp hu i
  by_cases pos : ∀ i, 0 < u.p i
  · have f : size x+1 ≤ B := by
      have t : size x+d ≤ (R:ℤ)*(size x+d) := le_mul_of_one_le_left (by omega) (by omega)
      omega
    obtain ⟨v,a,b,vh,va,vb,cap⟩ := balance_failure h hd f no u pos
    have vc (i) : |(R:ℝ)*value g v i| ≤ c*(c*T) := by
      refine two_sided h v (fun j => (vh j).1) (mul_nonneg cp tp) ?_ i
      intro j
      apply (mul_le_mul_of_nonneg_left (cap j) (Nat.cast_nonneg (α:=ℝ) R)).trans
      simpa only [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) R)] using uc j
    by_cases big : 1 ≤ 2*∑ j, v j
    · refine ⟨v,a,va,fun j => (vh j).1,big,
        (sum_le_sum fun j _ => (vh j).2).trans_eq u.prob,fun i => ?_⟩
      rw [ep]
      exact (vc i).trans (le_add_of_nonneg_right (mul_nonneg cp tp))
    refine ⟨fun j => u.p j-v j,b,sub_eq_zero.mpr vb.symm,
      fun j => sub_nonneg.mpr (vh j).2,?_,?_,fun i => ?_⟩
    · rw [sum_sub_distrib,u.prob];linarith
    · rw [sum_sub_distrib,u.prob]
      exact sub_le_self _ (sum_nonneg fun j _ => (vh j).1)
    · have e : value g (fun j => u.p j-v j) i = value g u.p i - value g v i := by
        simp only [value,sub_mul,sum_sub_distrib]
      rw [ep,e,mul_sub,add_comm]
      exact (abs_sub _ _).trans (add_le_add (uc i) (vc i))
  · push Not at pos
    obtain ⟨a,ha⟩ := pos
    refine ⟨u.p,a,ha.antisymm (u.nonneg _),u.nonneg,by rw [u.prob];norm_num,u.prob.le,?_⟩
    intro i
    rw [ep]
    exact (uc i).trans (le_add_of_nonneg_left (mul_nonneg cp (mul_nonneg cp tp)))

def avgForm (g : Gaps d k) (v : Idx k → ℝ) (u : Cube d R) :=
  ∑ a, v a * form (g a) u

theorem compressed {v : Idx k → ℝ} {C : ℕ}
    (hr : 0 < R) (small : ∀ i, |(R:ℝ)*value g v i| ≤ C * H) (u : Cube d R) :
    |avgForm g v u| ≤ (d:ℝ)*C*H := by
  have e : avgForm g v u = ∑ j, value g v (some j) * digit u j := by
    unfold avgForm value form
    simp only [Int.cast_sum,Int.cast_mul,mul_sum,sum_mul,mul_assoc]
    rw [sum_comm]
  rw [e]
  apply (abs_sum_le_sum_abs _ _).trans
  have cap (j) : |value g v (some j) * digit u j| ≤ (C:ℝ) * H := by
    rw [abs_mul,abs_of_nonneg (show (0:ℝ) ≤ digit u j by exact_mod_cast (digit_bound u j).1),
      mul_comm]
    have e := small (some j)
    rw [abs_mul,abs_of_pos (by exact_mod_cast hr : (0:ℝ) < R)] at e
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast (digit_bound u j).2 :
      (digit u j:ℝ) ≤ R) (abs_nonneg _)).trans e
  simpa [mul_assoc] using sum_le_sum (s:=univ) fun j _ => cap j

theorem delete_sep (h : isolates g x B) (hr : 0 < R) (hb : (R:ℤ)*(size x+d) ≤ B)
    (a : Idx k) {u v : Cube d R} (ne : u ≠ v) :
    ∃ b, b ≠ a ∧ (R:ℤ) ≤ |form (g b) u - form (g b) v| := by
  have neg (w z : Cube d R) (hwz : w ≠ z) :
      ∃ i, form (g i) w - form (g i) z ≤ -(R:ℤ) := by
    have hv := mt (h.test _ (pert_valid h w z hr hb)).mp (pert_off h hwz)
    unfold win at hv
    push Not at hv
    obtain ⟨i,hi⟩ := hv
    rw [pert_score] at hi
    exact ⟨i,by nlinarith [h.center i]⟩
  obtain ⟨i,hi⟩ := neg u v ne
  obtain ⟨j,hj⟩ := neg v u ne.symm
  by_cases he : i = a
  · subst i
    exact ⟨j,fun e => by subst j;omega, le_trans (by linarith) (le_abs_self _)⟩
  exact ⟨i,he,le_trans (by linarith) (neg_le_abs _)⟩

end Graviterra.Isolation
