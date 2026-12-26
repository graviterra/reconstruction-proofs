module
public import TetraStereo.HubLimits
public import Mathlib.NumberTheory.Real.Irrational
/-! Graviterra · The integer penalty in the hub example of ONE. -/
@[expose] public noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Graviterra.Capped.Hub
variable {k : ℕ} {r t δ a z ε : ℝ}

theorem step (hi : Irrational r) (hp : 0 < ε) :
    ∃ p q : ℤ, 0 < (p:ℝ) - r*q ∧ (p:ℝ) - r*q ≤ ε := by
  obtain ⟨m,hm⟩ := exists_nat_gt (1/ε)
  have hw : 0 < (m:ℝ) := lt_trans (by positivity) hm
  obtain ⟨j,l,hl,_,he⟩ := Real.exists_int_int_abs_mul_sub_le r
    (show 0 < m by exact_mod_cast hw)
  have hh : |(l:ℝ)*r-j| ≤ ε := he.trans (by
    rw [div_le_iff₀ (by positivity)]
    linarith [(div_lt_iff₀ hp).mp hm])
  have hne : (l:ℝ)*r ≠ j := by
    intro e
    apply hi.ne_rat (j/l)
    push_cast
    exact (eq_div_iff (by positivity)).mpr (by linarith)
  rcases lt_or_gt_of_ne hne with h|h
  · exact ⟨j,l,by linarith,by linarith [(abs_le.mp hh).1]⟩
  refine ⟨-j,-l,?_,?_⟩ <;> push_cast <;> linarith [(abs_le.mp hh).2]

theorem adjust (hr : 0 < r) (hi : Irrational r) (hp : 0 < ε) (hz : 0 ≤ z) :
    ∃ C : ℝ, ∀ L : ℝ, 0 ≤ L →
      ∃ n y : ℕ, L ≤ n ∧ (n:ℝ) ≤ L+C ∧ z ≤ y-r*n ∧ y-r*n ≤ z+ε := by
  obtain ⟨p,q,hs,hb⟩ := step hi hp
  let s := (p:ℝ)-r*q
  have sp : 0 < s := hs
  let A := (1/s+1)*|(q:ℝ)|
  refine ⟨A+1+A,fun L hL => ?_⟩
  let u := ⌈L+A⌉
  let w := z + r*u
  let v := ⌊w⌋
  let b := ⌈(w-v)/s⌉
  have bf : (v:ℝ) ≤ w := Int.floor_le _
  have bs : w - v ≤ (b:ℝ)*s := (div_le_iff₀ sp).mp (Int.le_ceil _)
  have bd : (b:ℝ)-1 < (w-v)/s := by
    linarith [show (b:ℝ) < (w-v)/s+1 from Int.ceil_lt_add_one _]
  have bt := (lt_div_iff₀ sp).mp bd
  have bl : 0 ≤ (b:ℝ) := le_of_mul_le_mul_right (by linarith) sp
  have bu : (b:ℝ) ≤ 1/s+1 := by
    have : (b:ℝ)-1 ≤ 1/s := (le_div_iff₀ sp).mpr (by
      linarith [show w < (v:ℝ)+1 from Int.lt_floor_add_one _])
    linarith
  have bu' : |(b:ℝ)*q| ≤ A := by
    rw [abs_mul,abs_of_nonneg bl]
    exact mul_le_mul_of_nonneg_right bu (abs_nonneg _)
  let n := u+b*q
  let y := v+b*p
  have nl : L ≤ (n:ℝ) := by
    unfold n
    push_cast
    linarith [show L+A ≤ (u:ℝ) from Int.le_ceil _,(abs_le.mp bu').1]
  have nu : (n:ℝ) ≤ L+(A+1+A) := by
    unfold n
    push_cast
    linarith [show (u:ℝ) < L+A+1 from Int.ceil_lt_add_one _,(abs_le.mp bu').2]
  have eq : (y:ℝ)-r*n-z = b*s-(w-v) := by
    unfold n y s w
    push_cast
    ring
  have yl : z ≤ (y:ℝ)-r*n := by linarith
  have yu : (y:ℝ)-r*n ≤ z+ε := by linarith [show s ≤ ε from hb]
  have hn : 0 ≤ n := by exact_mod_cast hL.trans nl
  have hy : 0 ≤ y := by
    have : 0 ≤ (y:ℝ) := by linarith [mul_nonneg hr.le (hL.trans nl)]
    exact_mod_cast this
  refine ⟨n.toNat,y.toNat,?_⟩
  rw [←Int.cast_natCast n.toNat, Int.toNat_of_nonneg hn, ←Int.cast_natCast y.toNat,
    Int.toNat_of_nonneg hy]
  exact ⟨nl,nu,yl,yu⟩

end Graviterra.Capped.Hub
