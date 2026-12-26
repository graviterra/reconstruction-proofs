module
public import TetraStereo.IsolationResidual
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
@[expose] public noncomputable section
open Finset Matrix Module
open scoped Classical
namespace Graviterra.Isolation
open Graviterra.Absorption
variable {d k R H : ℕ} {B : ℤ} {x : Word d} {g : Gaps d k}


abbrev Aug (d R : ℕ) := Cube d R × Fin (R+1)
def translated (g : Gaps d k) (L : ℕ) (w : Aug d R) (i : Idx k) :=
  form (g i) w.1 + (L:ℤ)*w.2.val

/-- An extra independent digit is detected by the weighted sum of the retained
rows. No singular-value decomposition or volume comparison is needed. -/
theorem order_digit {a : Idx k} {v : Idx k → ℝ} {L M : ℕ}
    (va : v a = 0) (nn : ∀ i, 0 ≤ v i)
    (big : 1 ≤ 2 * ∑ i, v i) (little : (∑ i, v i) ≤ 1)
    (cap : ∀ w : Cube d R, |avgForm g v w| ≤ M)
    (enough : 4*M+2*R < L) (w z : Aug d R)
    (small : ∀ i, i ≠ a → |translated g L w i - translated g L z i| < (R:ℤ)) :
    w.2 ≤ z.2 := by
  have h0 : (∑ i, v i * (translated g L w i:ℝ)) -
      (∑ i, v i * (translated g L z i:ℝ)) ≤ R := by
    rw [← sum_sub_distrib]
    refine le_trans (b:=∑ i, v i * R) (sum_le_sum fun i _ => ?_) ?_
    · rw [← mul_sub]
      by_cases he : i = a
      · simp [he,va]
      have hh := (abs_lt.mp (small i he)).2
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hh.le) (nn i)
    · rw [← sum_mul]
      exact mul_le_of_le_one_left (by positivity) little
  have eq (u : Aug d R) : ∑ i, v i * (translated g L u i:ℝ) =
      avgForm g v u.1 + (∑ i, v i) * ((L:ℝ)*u.2.val) := by
    simp only [translated,Int.cast_add,Int.cast_mul,Int.cast_natCast,mul_add,sum_add_distrib,
      sum_mul,avgForm]
  rw [eq,eq] at h0
  by_contra! h
  have hl : (4:ℝ)*M+2*R < L := by exact_mod_cast enough
  have lt : (z.2.val:ℝ)+1 ≤ w.2.val := by exact_mod_cast (show z.2.val+1 ≤ w.2.val from h)
  have p : 0 ≤ ∑ i, v i := sum_nonneg fun i _ => nn i
  have s := mul_le_mul_of_nonneg_left lt (mul_nonneg p (Nat.cast_nonneg (α:=ℝ) L))
  linarith [(abs_le.mp (cap w.1)).1,(abs_le.mp (cap z.1)).2,
    mul_le_mul_of_nonneg_right big (Nat.cast_nonneg (α:=ℝ) L)]

private theorem slot_unique (r x y : ℤ) (hr : 0 < r) (h : x/r = y/r) : |x-y| < r := by
  have hx := Int.emod_add_mul_ediv x r
  have hy := Int.emod_add_mul_ediv y r
  rw [h] at hx
  have hx' := Int.emod_lt_of_pos x hr
  have hy' := Int.emod_lt_of_pos y hr
  have hx0 := Int.emod_nonneg x hr.ne'
  have hy0 := Int.emod_nonneg y hr.ne'
  rw [abs_lt];omega

def factor (x : Word d) := 2*d + (4*d*residualCap x + 3) + 1

theorem extra_digit (h : isolates g x B) (hg : bounded g H) (hd : 0 < d)
    (hr : 0 < R) (hb : (R:ℤ)*(size x+d) ≤ B) (no : ¬EqTest g x) :
    (R+1)^(d+1) ≤ (factor x * H)^k := by
  obtain ⟨v,a,va,nn,big,little,small⟩ := missing_row h hd hg hr hb no
  have hH := linear h hg hd hr hb
  let M := d*residualCap x*H
  let L := (4*d*residualCap x + 3)*H
  have bigL : 4*M+2*R < L := by unfold M L; nlinarith
  have cap : ∀ w : Cube d R, |avgForm g v w| ≤ M := fun w => by
    simpa only [M,Nat.cast_mul] using compressed hr small w
  let F (w : Aug d R) (i : Idx k) := translated g L w i + (d:ℤ)*H*R
  have hn (w : Aug d R) (i) : 0 ≤ F w i / R := by
    apply Int.ediv_nonneg _ (by omega)
    unfold F translated
    linarith [(abs_le.mp (box_bound hg w.1 i)).1,
      mul_nonneg (Int.natCast_nonneg L) (Int.natCast_nonneg w.2.val)]
  have hu (w : Aug d R) (i) : (F w i / R).toNat < factor x * H := by
    have cp : (F w i/R) < (↑(factor x * H):ℤ) := by
      rw [Int.ediv_lt_iff_lt_mul (by omega : (0:ℤ)<R)]
      have t := mul_le_mul_of_nonneg_left (show (w.2.val:ℤ) ≤ R by omega) (Int.natCast_nonneg L)
      have b : (0:ℤ) < H*R := mul_pos (by omega) (by omega)
      unfold F translated factor
      unfold L at *
      push_cast at *
      linarith [(abs_le.mp (box_bound hg w.1 i)).2]
    have := hn w i
    omega
  let pack : Aug d R → {i : Idx k // i ≠ a} → Fin (factor x * H) :=
    fun w i => ⟨_,hu w i.1⟩
  have close (w z) (he : pack w = pack z) (i) (hi : i ≠ a) :
      |translated g L w i - translated g L z i| < (R:ℤ) := by
    have e : (F w i / R).toNat = (F z i / R).toNat := congrArg Fin.val (congrFun he ⟨i,hi⟩)
    have r := slot_unique R (F w i) (F z i) (by omega) (by have := hn w i;have := hn z i;omega)
    simpa only [F,add_sub_add_right_eq_sub] using r
  have inj : Function.Injective pack := by
    intro w z he
    have ord := order_digit va nn big little cap bigL
    have eq := (ord w z (close w z he)).antisymm (ord z w (close z w he.symm))
    refine Prod.ext ?_ eq
    by_contra ne
    obtain ⟨i,hi,e⟩ := delete_sep h hr hb a ne
    have t := close w z he i hi
    simp only [translated,eq,add_sub_add_right_eq_sub] at t
    exact e.not_gt t
  have f := Fintype.card_le_of_injective _ inj
  simpa [Aug,Cube,Fintype.card_fun,Fintype.card_subtype_compl,Idx,pow_succ] using f

/-- The strict power gap of TWO. This estimate needs no restriction k ≤ d. -/
theorem strict_power_gap (h : isolates g x B) (hg : bounded g H) (hd : 0 < d)
    (hb : size x+d ≤ B) (no : ¬EqTest g x) :
    B^(d+1) ≤ (size x+d)^(d+1) * (factor x:ℤ)^k * (H:ℤ)^k := by
  let K := size x+d
  have hx : 0 < size x := sum_pos (fun i _ => h.pos i) univ_nonempty
  have hp : 0 < K := by unfold K; omega
  let R := (B/K).toNat
  have hu : 1 ≤ B/K := (Int.le_ediv_iff_mul_le hp).mpr (by rw [one_mul];exact hb)
  have he : (R:ℤ) = B/K := by unfold R;omega
  have hr : 0 < R := by omega
  have hbR : (R:ℤ)*K ≤ B := (Int.le_ediv_iff_mul_le hp).mp he.le
  have ht : B < ((R:ℤ)+1)*K := (Int.ediv_lt_iff_lt_mul hp).mp (by omega)
  have e : ((R:ℤ)+1)^(d+1) ≤ ((factor x:ℤ)*H)^k := by
    exact_mod_cast extra_digit (B:=B) (g:=g) (x:=x) (by assumption) hg hd hr hbR no
  apply (pow_le_pow_left₀ (by omega : 0 ≤ B) ht.le (d+1)).trans
  rw [mul_pow]
  apply (mul_le_mul_of_nonneg_right e (pow_nonneg hp.le _)).trans
  unfold K
  rw [mul_pow]
  exact le_of_eq (by ring)

end Graviterra.Isolation
