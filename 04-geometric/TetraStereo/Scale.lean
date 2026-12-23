module
public import TetraStereo.Normalize
public import TetraStereo.Bridge
public import Mathlib.Tactic.FinCases
@[expose] public section
/-! Graviterra · The first transfer from signed edge coordinates.
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra. -/
noncomputable section
namespace Graviterra.Transfer
open Graviterra.Simple Graviterra.Height
open scoped Classical
set_option maxHeartbeats 1200000

def val (x : V) : Fin 4 → ℕ := ![x.a,x.b,x.c,x.d]
def pack (x : Fin 4 → ℕ) : V := ⟨x 0,x 1,x 2,x 3⟩
def pt (p : ℕ) (x : V) : Point := fun i => (val x i:ℝ) / p

def basis (p : ℕ) (a : V) (x : Point) (i : Fin 4) : ℝ :=
  if i=1 then p * x 1 else x i + ((2*p - val a i : ℕ) : ℝ)*x 1

def dig (p : ℕ) (a y : V) (i : Fin 4) :=
  if i=1 then y.b else (val y i + (2*p - val a i)*y.b)/p

structure Chart (L : AddSubgroup Point) (p : ℕ) (a : V) : Prop where
  pos : 0 < p
  small : ∀ i, val a i ≤ 2*p
  lattice : ∀ x, x ∈ L ↔ ∀ i, ∃ z : ℤ, basis p a x i = z

variable {L : AddSubgroup Point} {P H C : Finset Point} {q : Point}
  {g : Point → Point →ₗ[ℝ] ℝ} {p : ℕ} {a Q : V}

theorem val_pack (u : Fin 4 → ℕ) (i) : val (pack u) i = u i := by
  fin_cases i <;> rfl

theorem val_inj : Function.Injective val := by
  intro x y h
  exact congrArg pack h

theorem pos_real (r : Chart L p a) : 0 < (p:ℝ) := by exact_mod_cast r.pos

theorem pt_le (hp : 0 < p) (v w : V) :
    pt p v ≤ pt p w ↔ below v w = true := by
  have h : 0 < (p:ℝ) := by exact_mod_cast hp
  have eq (i) : pt p v i ≤ pt p w i ↔ val v i ≤ val w i := by
    simp [pt,div_le_div_iff_of_pos_right h]
  simp only [Pi.le_def,eq,below,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · intro z;exact ⟨⟨⟨z 0,z 1⟩,z 2⟩,z 3⟩
  rintro ⟨⟨⟨A,B⟩,C⟩,D⟩ i
  fin_cases i <;> assumption

theorem pt_inj (hp : 0 < p) : Function.Injective (pt p) := by
  intro x y h
  apply val_inj
  ext i
  have e := congrFun h i
  change (val x i:ℝ) / p = val y i / (p:ℝ) at e
  exact_mod_cast (div_left_inj₀ (by exact_mod_cast hp.ne' : (p:ℝ) ≠ 0)).mp e

theorem pt_diff (hp : 0 < p) {v w : V} (le : pt p w ≤ pt p v) :
    pt p (diff v w) = pt p v - pt p w := by
  have h := (pt_le hp w v).mp le
  simp [below] at h
  ext i
  fin_cases i <;> simp [pt,val,diff,Nat.cast_sub h.1.1.1,Nat.cast_sub h.1.1.2,
    Nat.cast_sub h.1.2,Nat.cast_sub h.2,sub_div]

theorem pt_exists (r : Chart L p a) {x : Point} (hx : x ∈ L) (nn : 0 ≤ x) :
    ∃ y, pt p y = x := by
  have eq (i) : ∃ n : ℕ, (n:ℝ) = x i * p := by
    obtain ⟨u,hu⟩ := (r.lattice x).mp hx 1
    simp only [basis,ite_true] at hu
    have int : ∃ m : ℤ, (m:ℝ) = x i * p := by
      by_cases e : i=1
      · exact ⟨u,by rw [← hu,e,mul_comm]⟩
      obtain ⟨v,hv⟩ := (r.lattice x).mp hx i
      rw [basis,ite_eq_right e] at hv
      refine ⟨v*p-(2*p-val a i:ℕ)*u,?_⟩
      rw [Int.cast_sub,Int.cast_mul,Int.cast_mul,Int.cast_natCast,Int.cast_natCast,← hv,← hu]
      ring
    obtain ⟨m,hm⟩ := int
    have mr : (0:ℝ) ≤ m := hm ▸ mul_nonneg (nn i) (pos_real r).le
    have mz : 0 ≤ m := by exact_mod_cast mr
    exact ⟨m.toNat,by rw [← Int.cast_natCast,Int.toNat_of_nonneg mz,hm]⟩
  choose u hu using eq
  exact ⟨pack u,funext fun i => by rw [pt,val_pack,hu,mul_div_cancel_right₀ _ (pos_real r).ne']⟩

theorem chart (pos : 0 < p) (small : ∀ i, val a i ≤ 2*p) (axis : a.b = 1)
    (form : ∀ x : Point, x ∈ L ↔ ∃ k : ℤ, ∀ i, ∃ z : ℤ,
      x i = (z:ℝ) + (k:ℝ) * (val a i:ℝ) / p) : Chart L p a := by
  have real : (0:ℝ) < p := by exact_mod_cast pos
  have ax : val a 1 = 1 := axis
  refine ⟨pos,small,?_⟩
  intro x
  rw [form]
  constructor
  · rintro ⟨k,hk⟩ i
    obtain ⟨z,hz⟩ := hk 1
    rw [ax,Nat.cast_one,mul_one] at hz
    by_cases e : i=1
    · refine ⟨p*z+k,?_⟩
      rw [basis,ite_eq_left e,hz,Int.cast_add,Int.cast_mul,Int.cast_natCast]
      field_simp
    obtain ⟨w,hw⟩ := hk i
    refine ⟨w + (2*p - val a i:ℕ)*z + 2*k,?_⟩
    rw [basis,ite_eq_right e,hw,hz]
    push_cast [Nat.cast_sub (small i)]
    field_simp;ring
  intro h
  obtain ⟨k,hk⟩ := h 1
  simp only [basis,ite_true] at hk
  refine ⟨k,?_⟩
  intro i
  by_cases e : i=1
  · subst i;refine ⟨0,?_⟩;rw [ax,← hk];field_simp;simp
  obtain ⟨z,hz⟩ := h i
  rw [basis,ite_eq_right e,Nat.cast_sub (small i)] at hz
  refine ⟨z - 2*k,?_⟩
  push_cast at hz ⊢
  rw [← hk,← hz];field_simp;ring

theorem dig_eq (r : Chart L p a) {y : V} (ly : pt p y ∈ L) (i) :
    basis p a (pt p y) i = (dig p a y i:ℝ) := by
  have pp := pos_real r
  have b : val y 1 = y.b := rfl
  by_cases e : i=1
  · simp only [basis,dig,e,ite_true,pt,b,mul_div_cancel₀ _ pp.ne']
  let t := val y i + (2*p - val a i)*y.b
  have h : basis p a (pt p y) i = (t:ℝ)/p := by
    simp only [basis,ite_eq_right e,pt,b,t,Nat.cast_add,Nat.cast_mul,add_div,mul_div_assoc]
  obtain ⟨z,hz⟩ := (r.lattice _).mp ly i
  rw [h] at hz
  have zn : 0 ≤ (z:ℝ) := by rw [← hz];positivity
  have te := (div_eq_iff pp.ne').mp hz
  have t' : t = z.toNat*p := by
    have zz : 0 ≤ z := by exact_mod_cast zn
    have t'' : (t:ℝ) = (z.toNat:ℝ) * p := by
      rw [← Int.cast_natCast z.toNat,Int.toNat_of_nonneg zz,te]
    exact_mod_cast t''
  rw [h,dig,ite_eq_right e]
  change (t:ℝ)/p = ((t/p:ℕ):ℝ)
  rw [t',Nat.mul_div_cancel _ r.pos,Nat.cast_mul,mul_div_cancel_right₀ _ pp.ne']

end Graviterra.Transfer
