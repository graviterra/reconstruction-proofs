module
public import TetraStereo.Multiple

@[expose] public section
/-!
# Graviterra · Parallel mixed-cone exclusions
Michael J Reale, Ph.D. and ChatGPT Astra (AI)

Each accepted lane supplies an integral linear combination involving two
different contacts with strictly positive coefficients. No primality or
normal-form assumption is required on the contacts or coefficients.
-/
namespace Graviterra.Four.Bits

def mix (x y z w : B) (a b c d : B) :=
  add (add (mul a x) (mul b y)) (add (mul c z) (mul d w))

def linear (x y z w : V) (a b c d : B) : V :=
  ⟨mix x.a y.a z.a w.a a b c d,
   mix x.b y.b z.b w.b a b c d,
   mix x.c y.c z.c w.c a b c d,
   mix x.d y.d z.d w.d a b c d⟩

def lit (m : ℕ) : ℕ → ℕ → B
  | 0, _ => []
  | n+1,t => (if t%2 = 1 then m else 0)::lit m n (t/2)

theorem val_lit (m n t i : ℕ) (on : m.testBit i = true) :
    val (lit m n t) i ≤ t := by
  induction n generalizing t with
  | zero => simp [lit,val]
  | succ n ih =>
    have := ih (t/2)
    rw [lit,val]
    split <;> simp [on] <;> omega

theorem linear_at (x y z w : V) (a b c d : B) (i : ℕ) :
    point (linear x y z w a b c d) i =
    plus (plus (times (val a i) (point x i)) (times (val b i) (point y i)))
      (plus (times (val c i) (point z i)) (times (val d i) (point w i))) := by
  simp only [point,linear,mix,val_mul,val_add,plus,times]

def good (N : ℕ) (x y z w t : V) (a b c d k : B) : ℕ :=
  let h := weight t
  let m := nz a &&& nz b &&& distinct x y &&& nz h
  rm m (lt (lit m 4 N) h ||| distinct (linear x y z w a b c d) (scale k t))

theorem good_at {N i : ℕ} {x y z w t : V} {a b c d k : B}
    (h : (good N x y z w t a b c d k).testBit i = true) :
    0 < val a i ∧ 0 < val b i ∧ point x i ≠ point y i ∧ 0 < wt (point t i) ∧
    wt (point t i) ≤ N ∧
    plus (plus (times (val a i) (point x i)) (times (val b i) (point y i)))
      (plus (times (val c i) (point z i)) (times (val d i) (point w i))) =
    times (val k i) (point t i) := by
  simp only [good,rm_at,Bool.and_eq_true,Nat.testBit_or,Bool.not_eq_true',
    Bool.or_eq_false_iff] at h
  obtain ⟨on,le,e⟩ := h
  rw [lt_at,decide_eq_false_iff_not] at le
  have bd := (le_of_not_gt le).trans (val_lit _ 4 N i on)
  rw [weight_at] at bd
  simp only [Nat.testBit_and,Bool.and_eq_true,nz_at,decide_eq_true_eq,
    distinct_at,weight_at] at on
  obtain ⟨⟨⟨pa,pb⟩,ne⟩,pt⟩ := on
  refine ⟨pa,pb,ne,pt,bd,?_⟩
  rw [←linear_at,←scale_at]
  exact same_at e

#print axioms good_at
end Graviterra.Four.Bits

