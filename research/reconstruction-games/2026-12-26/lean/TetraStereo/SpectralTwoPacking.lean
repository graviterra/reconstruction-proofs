module
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-! # Graviterra. Integer packing after deletion of any one rival -/
@[expose] public section
namespace Graviterra.Isolation
open Finset
abbrev Word (d : ℕ) := Option (Fin d) → ℤ
abbrev Cube (d R : ℕ) := Fin d → Fin (R+1)
abbrev Gaps (d k : ℕ) := Option (Fin k) → Word d

variable {d k R H : ℕ} {B : ℤ}
variable {x : Word d} {g : Gaps d k}

def size (w : Word d) : ℤ := ∑ i, w i
def score (c w : Word d) : ℤ := ∑ i, c i * w i
def valid (B : ℤ) (w : Word d) := (∀ i, 0 ≤ w i) ∧ 0 < size w ∧ size w ≤ B
def ray (x w : Word d) := ∀ i, w (some i)*x none = w none*x (some i)
def win (g : Gaps d k) (w : Word d) := ∀ a, 0 < score (g a) w
def bounded (g : Gaps d k) (H : ℕ) := ∀ a i, |g a i| ≤ (H : ℤ)
structure isolates (g : Gaps d k) (x : Word d) (B : ℤ) : Prop where
  pos (i) : 0 < x i
  fits : size x ≤ B
  test (w) : valid B w → (win g w ↔ ray x w)

theorem isolates.center (h : isolates g x B) (a) : 1 ≤ score (g a) x := by
  have hw : valid B x := ⟨fun i => (h.pos i).le,
    sum_pos (fun i _ => h.pos i) univ_nonempty,h.fits⟩
  have hp := (h.test _ hw).mpr (fun i => mul_comm _ _) a
  omega

def digit (u : Cube d R) (i : Fin d) : ℤ := (u i).val
def perturb (x : Word d) (u v : Cube d R) : Word d
  | none => R * x none
  | some i => R*x (some i) + (digit u i - digit v i)
def form (c : Word d) (u : Cube d R) : ℤ := ∑ i, c (some i)*digit u i

theorem digit_bound (u : Cube d R) (i : Fin d) : 0 ≤ digit u i ∧ digit u i ≤ R := by
  unfold digit
  omega

theorem pert_valid (h : isolates g x B) (u v : Cube d R) (hr : 0 < R)
    (hb : (R:ℤ)*(size x + d) ≤ B) : valid B (perturb x u v) := by
  have hp : 0 < (R:ℤ)*x none := mul_pos (by omega) (h.pos _)
  have hn (i : Option (Fin d)) : 0 ≤ perturb x u v i := by
    cases i with
    | none => exact hp.le
    | some i =>
      rw [perturb]
      have hi : 1 ≤ x (some i) := by have := h.pos (some i); omega
      nlinarith [digit_bound u i,digit_bound v i]
  refine ⟨hn,sum_pos' (fun i _ => hn i) ⟨none,mem_univ _,hp⟩,?_⟩
  have he : (∑ i, (digit u i - digit v i)) ≤ (d:ℤ)*R := by
    have h' := sum_le_sum (s:=univ) (fun i _ => show digit u i - digit v i ≤ (R:ℤ)
      by have := digit_bound u i; have := digit_bound v i; omega)
    simpa using h'
  simp only [size,Fintype.sum_option,perturb,sum_add_distrib,←mul_sum] at hb ⊢
  linarith

theorem pert_off (h : isolates g x B) {u v : Cube d R} (hne : u ≠ v) :
    ¬ray x (perturb x u v) := by
  intro hh
  apply hne
  funext i
  have he := hh i
  rw [perturb,perturb] at he
  have eq : (digit u i - digit v i)*x none = 0 := by linarith
  have hd := sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right (h.pos _).ne')
  unfold digit at hd
  exact Fin.ext (by exact_mod_cast hd)

theorem pert_score (c : Word d) (x : Word d) (u v : Cube d R) :
    score c (perturb x u v) = (R:ℤ)*score c x + (form c u - form c v) := by
  simp only [score,Fintype.sum_option,perturb,mul_add,mul_sub,sum_add_distrib,
    sum_sub_distrib,mul_left_comm (c _) (R:ℤ),←mul_sum,form]
  ring

theorem separates (h : isolates g x B) (hr : 0 < R) (hb : (R:ℤ)*(size x + d) ≤ B)
    {u v : Cube d R} (hne : u ≠ v) :
    ∃ j : Fin k, (R:ℤ) ≤ |form (g (some j)) u - form (g (some j)) v| := by
  have neg (a b : Cube d R) (hab : a ≠ b) :
      ∃ j, form (g j) a - form (g j) b ≤ -(R:ℤ) := by
    have hno := mt (h.test _ (pert_valid h a b hr hb)).mp (pert_off h hab)
    unfold win at hno
    push Not at hno
    obtain ⟨j,hj⟩ := hno
    rw [pert_score] at hj
    exact ⟨j,by nlinarith [h.center j]⟩
  obtain ⟨j,hj⟩ := neg u v hne
  obtain ⟨l,hl⟩ := neg v u hne.symm
  cases j with
  | some j => exact ⟨j,le_trans (by linarith : (R:ℤ) ≤ -(_ - _)) (neg_le_abs _)⟩
  | none =>
    cases l with
    | none => linarith
    | some l => exact ⟨l,le_trans (by linarith) (le_abs_self _)⟩


theorem box_bound (hg : bounded g H) (u : Cube d R) (j) :
    |form (g j) u| ≤ (d:ℤ)*H*R := by
  apply (abs_sum_le_sum_abs _ _).trans
  have h : ∀ i : Fin d, |g j (some i)*digit u i| ≤ (H:ℤ)*R := by
    intro i
    rw [abs_mul,abs_of_nonneg (digit_bound u i).1]
    exact mul_le_mul (hg _ _) (digit_bound u i).2 (digit_bound u i).1 (by omega)
  simpa [mul_assoc] using sum_le_sum (s:=univ) (fun i _ => h i)

private theorem quotient_unique (r x y : ℤ) (hr : 0 < r) (h : x/r = y/r) : |x-y| < r := by
  have hx := Int.emod_add_mul_ediv x r
  have hy := Int.emod_add_mul_ediv y r
  rw [h] at hx
  have hx' := Int.emod_lt_of_pos x hr
  have hy' := Int.emod_lt_of_pos y hr
  have hx0 := Int.emod_nonneg x hr.ne'
  have hy0 := Int.emod_nonneg y hr.ne'
  rw [abs_lt]
  omega

theorem price (h : isolates g x B) (hg : bounded g H)
    (hr : 0 < R) (hb : (R:ℤ)*(size x + d) ≤ B) :
    (R+1)^d ≤ (2*d*H+1)^k := by
  let z (u : Cube d R) (j : Fin k) := form (g (some j)) u + (d:ℤ)*H*R
  have hn (u : Cube d R) (j : Fin k) : 0 ≤ z u j / R :=
    Int.ediv_nonneg (by unfold z; linarith [(abs_le.mp (box_bound hg u (some j))).1]) (by omega)
  have hu (u : Cube d R) (j : Fin k) : (z u j / R).toNat < 2*d*H+1 := by
    have hu' : z u j / R < (2:ℤ)*d*H+1 := by
      rw [Int.ediv_lt_iff_lt_mul (by omega : (0:ℤ)<R)]
      unfold z
      linarith [(abs_le.mp (box_bound hg u (some j))).2]
    have hc : (2:ℤ)*d*H+1 = ((2*d*H+1:ℕ):ℤ) := by push_cast; rfl
    omega
  let pack : Cube d R → Cube k (2*d*H) := fun u j => ⟨_,hu u j⟩
  have hi : Function.Injective pack := by
    intro u v he
    by_contra hne
    obtain ⟨j,hj⟩ := separates h hr hb hne
    have hv : (z u j / R).toNat = (z v j / R).toNat :=
      congrArg Fin.val (congrFun he j)
    have hq := quotient_unique R (z u j) (z v j) (by omega)
      (by have := hn u j; have := hn v j; omega)
    unfold z at hq
    rw [add_sub_add_right_eq_sub] at hq
    exact hj.not_gt hq
  simpa [Cube,Fintype.card_fun] using Fintype.card_le_of_injective pack hi

theorem linear (h : isolates g x B) (hg : bounded g H) (hd : 0 < d)
    (hr : 0 < R) (hb : (R:ℤ)*(size x + d) ≤ B) : R ≤ H := by
  let i : Fin d := ⟨0,hd⟩
  let u : Cube d R := fun j => if j=i then ⟨1,by omega⟩ else ⟨0,by omega⟩
  let v : Cube d R := fun _ => ⟨0,by omega⟩
  have hne : u ≠ v := by
    intro he
    have heq := congrArg Fin.val (congrFun he i)
    simp [u,v] at heq
  obtain ⟨j,hj⟩ := separates h hr hb hne
  have he (c : Word d) : form c u = c (some i) := by
    unfold form
    rw [sum_eq_single i]
    · simp [digit,u]
    · intro a _ ha; simp [digit,u,ha]
    · simp
  rw [he,show form _ v = 0 by simp [form,v,digit],sub_zero] at hj
  exact_mod_cast hj.trans (hg _ _)

end Graviterra.Isolation
