module
public import TetraStereo.DigitsCarry
public import Mathlib.Algebra.BigOperators.Fin
/-! Graviterra · Integer costs along a ray of score caps. -/
@[expose] public noncomputable section
open Filter Finset
open scoped Classical Pointwise
namespace Graviterra.Capped.Digits
variable {M N : Type} [AddCommMonoid M] [AddCommMonoid N]


variable {I J : Type} {n t : ℕ}

abbrev Pack (J : Type) (t : ℕ) := ℕ × (J → Fin t → ℕ)

def valid (z : Pack J t) := 0 < z.1 ∧ ∀ i j, z.2 i j < z.1
def decode (n : ℕ) (d : Fin t → ℕ) := ∑ j, n^j.val * d j
def value (z : Pack J t) (i : J) := decode z.1 (z.2 i)
def cost [Fintype J] (z : Pack J t) := ∑ j, value z j

theorem encode (hn : 0 < n) (x : ℕ) (hx : x < n^t) :
    ∃ d : Fin t → ℕ, (∀ j, d j < n) ∧ decode n d = x := by
  induction t generalizing x with
  | zero =>
    simp only [pow_zero] at hx
    exact ⟨fun _ => 0,fun _ => hn,by simp [decode,show x=0 by omega]⟩
  | succ t ih =>
    rw [pow_succ] at hx
    obtain ⟨v,hv,e⟩ := ih (x/n) ((Nat.div_lt_iff_lt_mul hn).mpr hx)
    let d : Fin (t+1) → ℕ := Fin.cases (x%n) v
    refine ⟨d,?_,?_⟩
    · intro j
      exact Fin.cases (motive:=fun i => d i < n) (Nat.mod_lt _ hn) (fun j => hv j) j
    · have h : decode n d = x%n + n * decode n v := by
        rw [decode, Fin.sum_univ_succ,decode,mul_sum]
        simp [d,pow_succ',mul_assoc]
      rw [h,e,Nat.mod_add_div]

def domain (J : Type) [Fintype J] (t : ℕ) : Domain (Pack J t) where
  base z := z.1
  valid := valid
  add := by intro x y;simp
  pos z hz := by exact_mod_cast hz.1
  semi := by
    have b : Lin (fun z : Pack J t => (z.1:ℤ)) := by intro x y;simp
    have c (i : J) (j : Fin t) : Lin (fun z : Pack J t => (z.2 i j:ℤ)) := by intro x y;simp
    have h := (b.lower 1).both (Semi.all fun i => Semi.all fun j =>
      (b.minus (c i j)).lower 1)
    apply h.change
    intro z
    simp only [valid]
    refine and_congr (by omega) (forall_congr' fun i => forall_congr' fun j => ?_)
    omega

theorem value_word [Fintype J] (i : J) :
    Word (domain J t) (fun z => (value z i:ℤ)) := by
  have h (j : Fin t) : Word (domain J t) (fun z => (z.2 i j:ℤ)) := by
    apply Word.digit (by intro x y;simp)
    intro z hz
    change |(z.2 i j:ℤ)| ≤ (z.1:ℤ)
    rw [abs_of_nonneg (by positivity)]
    have hh := hz.2 i j
    omega
  have g (j : Fin t) (k : ℕ) :
      Word (domain J t) (fun z => (z.1:ℤ)^k * z.2 i j) := by
    induction k with
    | zero => simpa using h j
    | succ k ih =>
      simpa only [pow_succ',mul_assoc,domain] using ih.shift
  simpa [value,decode] using Word.sum univ (fun j : Fin t => g j j.val)

theorem cost_word [Fintype J] :
    Word (domain J t) (fun z => (cost z:ℤ)) := by
  simpa [cost] using Word.sum univ (fun j => value_word (t:=t) (J:=J) j)

end Graviterra.Capped.Digits
