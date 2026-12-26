module
public import TetraStereo.DigitsPrices
public import Mathlib.Algebra.Polynomial.Eval.Degree
/-! Graviterra · Integer costs along a ray of score caps. -/
@[expose] public noncomputable section
open Filter Finset
open scoped Classical Pointwise
namespace Graviterra.Capped.Digits
variable {M N : Type} [AddCommMonoid M] [AddCommMonoid N]

open Polynomial Depth

variable {I J : Type} [Fintype I] [Fintype J] {t n : ℕ}
variable {P N : J → Set I} {p : List ℕ}

def along (z d : Pack J t) : Polynomial ℚ :=
  ∑ i, ∑ j, X^j.val *
    (C (z.2 i j:ℚ) + (X - C (z.1:ℚ)) * C ((d.2 i j:ℚ) / d.1))

theorem along_eval (z d : Pack J t) (h : 0 < d.1) (k : ℕ) :
    (along z d).eval ((z+k • d).1:ℚ) = (cost (z+k • d):ℚ) := by
  simp only [along,eval_finsetSum,eval_mul,eval_pow,eval_X,eval_add,eval_sub,eval_C,
    cost,value,decode,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow]
  refine sum_congr rfl (fun i _ => sum_congr rfl fun j _ => ?_)
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul,Nat.cast_add,Nat.cast_mul]
  have hp : (d.1:ℚ) ≠ 0 := by positivity
  field_simp
  ring

def Exact (P N : J → Set I) (n y : ℕ) := ∀ T, Budget P N n T ↔ y ≤ T

def Quasi (P N : J → Set I) (b : ℕ) (f : ℕ → Polynomial ℚ) :=
  0 < b ∧ ∀ᶠ n : ℕ in atTop, ∃ y, Exact P N n y ∧ (f (n%b)).eval (n:ℚ) = (y:ℚ)

theorem stride [Nonempty I] (h : Profile P N univ p) (dis : ∀ j, Disjoint (P j) (N j)) :
    ∃ b L : ℕ, 0 < b ∧ ∀ m : ℕ, L ≤ m →
    ∃ f : Polynomial ℚ, ∀ k : ℕ,
    ∃ y, Exact P N (m+k*b) y ∧ f.eval ((m+k*b:ℕ):ℚ) = (y:ℚ) := by
  let t := p.length-1+1
  obtain ⟨b,R,hb,w⟩ := rays (optimal (t:=t) P N)
  obtain ⟨L,u⟩ := eventually_atTop.1 (window h dis)
  refine ⟨b,L+R+1,hb,fun m hm => ?_⟩
  obtain ⟨z,hz,good⟩ := (best_iff (by omega : 0 < m) (u m (by omega))).1
  obtain ⟨d,hd,hw⟩ := w z good (by omega)
  refine ⟨along z d,fun k => ?_⟩
  have e : (z+k • d).1 = m+k*b := by simp [hd,hz]
  refine ⟨cost (z+k • d),(best_iff (by omega : 0 < m+k*b)
    (u (m+k*b) (by omega))).2 _ e (hw k),?_⟩
  rw [←e]
  exact along_eval z d (by omega) k

/-- Eventual quasi-polynomiality without invoking a parametric integer programming theorem. -/
theorem quasipolynomial [Nonempty I] (h : Profile P N univ p) (dis : ∀ j, Disjoint (P j) (N j)) :
    ∃ b f, Quasi P N b f := by
  obtain ⟨b,L,hb,s⟩ := stride h dis
  have hl (r : ℕ) : L ≤ L*b+r := by
    have := Nat.le_mul_of_pos_right L hb
    omega
  choose f hf using fun r => s (L*b+r) (hl r)
  refine ⟨b,f,hb,?_⟩
  filter_upwards [eventually_ge_atTop (L*b)] with n hn
  have e : L*b + n%b + (n/b - L)*b = n := by
    rw [Nat.sub_mul]
    have := Nat.div_add_mod n b
    have hh := Nat.le_div_iff_mul_le hb |>.mpr hn
    have hmul := Nat.mul_le_mul_right b hh
    rw [Nat.mul_comm b] at this
    omega
  simpa only [e] using hf (n%b) (n/b-L)

end Graviterra.Capped.Digits
