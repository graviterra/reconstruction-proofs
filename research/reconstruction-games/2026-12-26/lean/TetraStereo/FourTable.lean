module
public import TetraStereo.FourCount
/-! Graviterra · Exact count for the four-probe fractional example. -/
@[expose] public noncomputable section
open Finset
open scoped Classical
namespace Graviterra.Isolation.Four


def first (p a b c d : ℤ) := p*(-3*a+b+c+d)+c-d
def second (p a b c d : ℤ) := (p+1)*(a-6*b+2*c+3*d)+c-d
def outcome (p B a b c d : ℤ) : ℤ × ℤ × ℤ :=
  let n := a+b+c+d
  let X := first p a b c d
  let Y := second p a b c d
  ((3*B+1)*X+3*n,(3*B+1)*Y+2*n,(3*B+1)*(-X-Y)+n)
def won (s : ℤ × ℤ × ℤ) := 0 < s.1 ∧ 0 < s.2.1 ∧ 0 < s.2.2
def clear (s : ℤ × ℤ × ℤ) := s.1 ≠ 0 ∧ s.2.1 ≠ 0 ∧ s.2.2 ≠ 0 ∧
  s.1 ≠ s.2.1 ∧ s.1 ≠ s.2.2 ∧ s.2.1 ≠ s.2.2

theorem ranked (p B a b c d : ℤ) (hp : 3 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hn : 0 < a+b+c+d)
    (ht : a+b+c+d ≤ B) (hm : B < p*(p+1)) :
    clear (outcome p B a b c d) ∧
    (won (outcome p B a b c d) ↔ a=b ∧ b=c ∧ c=d) := by
  let n := a+b+c+d
  let X := first p a b c d
  let Y := second p a b c d
  have nn (x t : ℤ) (h : 0 < t) (j : t ≤ 3*B) : (3*B+1)*x+t ≠ 0 := by
    have hx := priority_sign (u:=x) (p:=t) (S:=1) (M:=3*B) (by omega) (by omega)
    rw [mul_one] at hx
    omega
  change 0 < n at hn
  change n ≤ B at ht
  constructor
  · unfold clear outcome
    dsimp only
    change (3*B+1)*X+3*n ≠ 0 ∧ (3*B+1)*Y+2*n ≠ 0 ∧ (3*B+1)*(-X-Y)+n ≠ 0 ∧
      (3*B+1)*X+3*n ≠ (3*B+1)*Y+2*n ∧ (3*B+1)*X+3*n ≠ (3*B+1)*(-X-Y)+n ∧
      (3*B+1)*Y+2*n ≠ (3*B+1)*(-X-Y)+n
    exact ⟨nn X _ (by omega) (by omega),nn Y _ (by omega) (by omega),
      nn _ _ (by omega) (by omega),
      fun h => nn (X-Y) n (by omega) (by omega) (by linarith),
      fun h => nn (X-(-X-Y)) (2*n) (by omega) (by omega) (by linarith),
      fun h => nn (Y-(-X-Y)) n (by omega) (by omega) (by linarith)⟩
  have hh : (X=0 ∧ Y=0) ↔ (a=b ∧ b=c ∧ c=d) :=
    fractional_kernel p a b c d hp ha hb hc hd (ht.trans_lt hm)
  rw [←hh]
  change ((0 < (3*B+1)*X+3*n) ∧ 0 < (3*B+1)*Y+2*n ∧ 0 < (3*B+1)*(-X-Y)+n) ↔ _
  have H (x t : ℤ) (h : 0 < t) (j : t ≤ 3*B) : 0 < (3*B+1)*x+t ↔ 0 ≤ x := by
    simpa using (priority_sign (u:=x) (p:=t) (S:=1) (M:=3*B) (by omega) (by omega)).1
  rw [H X _ (by omega) (by omega), H Y _ (by omega) (by omega), H _ n hn (by omega)]
  omega

end Graviterra.Isolation.Four
