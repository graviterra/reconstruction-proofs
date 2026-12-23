module
public import Mathlib.Data.Nat.Basic
@[expose] public section
/-! Graviterra · An exhaustive first reduction in scaled edge coordinates. -/
namespace Graviterra.Sieve
structure V where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
def wt (x : V) := x.a + x.b + x.c + x.d
structure Root where
  p : ℕ
  a : V
  u : V
  n : ℕ

def swap (a x : V) := if a.a == 1 then V.mk x.b x.a x.c x.d else x
def anchors (p : ℕ) (q : V) : List V :=
  [⟨q.a-p,q.b,q.c,q.d⟩,⟨q.a,q.b-p,q.c,q.d⟩,⟨q.a,q.b,q.c-p,q.d⟩,⟨q.a,q.b,q.c,q.d-p⟩]

def cost (w x : V) := w.a*x.a + w.b*x.b + w.c*x.c + w.d*x.d
def pos (w : V) := 0 < w.a ∧ 0 < w.b ∧ 0 < w.c ∧ 0 < w.d
def above (p : ℕ) (q : V) := p < q.a ∧ p < q.b ∧ p < q.c ∧ p < q.d

def Eligible (p : ℕ) (a q : V) :=
  ∃ w, pos w ∧ cost w a % p = 0 ∧ ∀ v ∈ anchors p q, cost w v ≤ 29*p

def times (n : ℕ) (x : V) : V := ⟨n*x.a,n*x.b,n*x.c,n*x.d⟩
def plus (x y : V) : V := ⟨x.a+y.a,x.b+y.b,x.c+y.c,x.d+y.d⟩
def sub (x y : V) : V := ⟨x.a-y.a,x.b-y.b,x.c-y.c,x.d-y.d⟩
def under (q y : V) := q.a ≤ y.a ∧ q.b ≤ y.b ∧ q.c ≤ y.c ∧ q.d ≤ y.d
def lattice (p : ℕ) (a y : V) :=
  ∃ k, y.a % p = k*a.a % p ∧ y.b % p = k*a.b % p ∧
    y.c % p = k*a.c % p ∧ y.d % p = k*a.d % p

def Primitive (p : ℕ) (a q : V) :=
  ∀ y, lattice p a y → ∀ v ∈ anchors p q, ∀ n d : ℕ, 0 < n → n < d → times d y ≠ times n v

end Graviterra.Sieve
namespace Graviterra.Simple

structure V where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  deriving DecidableEq

def wt (x : V) := x.a + x.b + x.c + x.d
def add (x y : V) : V := ⟨x.a+y.a,x.b+y.b,x.c+y.c,x.d+y.d⟩
def diff (x y : V) : V := ⟨x.a-y.a,x.b-y.b,x.c-y.c,x.d-y.d⟩
def mul (n : ℕ) (x : V) : V := ⟨n*x.a,n*x.b,n*x.c,n*x.d⟩
def below (x y : V) : Bool := x.a ≤ y.a && x.b ≤ y.b && x.c ≤ y.c && x.d ≤ y.d
def on (p : ℕ) (a y : V) : Bool :=
  y.a % p == a.a*y.b % p && y.c % p == a.c*y.b % p && y.d % p == a.d*y.b % p
def code (p : ℕ) (a y : V) : ℕ :=
  (y.a+(2*p-a.a)*y.b) / p % 2 + 2*(y.b%2)
  + 4*((y.c+(2*p-a.c)*y.b) / p % 2) + 8*((y.d+(2*p-a.d)*y.b) / p % 2)

def base (p k : ℕ) (a : V) (b : ℕ) : V :=
  ⟨(a.a*b+p*(k%2))%(2*p),b,(a.c*b+p*(k/4%2))%(2*p),(a.d*b+p*(k/8%2))%(2*p)⟩

def seeds (p : ℕ) (a q : V) : List (ℕ × V) :=
  [⟨0,0,0,0⟩,⟨p,0,0,0⟩,⟨0,p,0,0⟩,⟨0,0,p,0⟩,⟨0,0,0,p⟩,q].map fun v =>
    (code p a v,v)
def free (p : ℕ) (a q : V) (k : ℕ) : Bool :=
  k < 16 && (seeds p a q).all fun s => !(s.1 == k)

def slot (p k : ℕ) (a q g : V) : Prop :=
  g.a+p ≤ q.a ∧ g.b+p ≤ q.b ∧ g.c+p ≤ q.c ∧ g.d+p ≤ q.d ∧
  g.b%2 = k/2%2 ∧
  g.a%(2*p) = (base p k a g.b).a ∧
  g.c%(2*p) = (base p k a g.b).c ∧
  g.d%(2*p) = (base p k a g.b).d

/-- In anchor coordinates W(v) has a negative component. -/
def Known (f : ℕ → V) (xs : List (ℕ × V)) := ∀ x ∈ xs, f x.1 = x.2

/-- d y = n v + ∑ sᵢ(q-p eᵢ), with all coefficients nonnegative. -/
def Span (p : ℕ) (q v y : V) (n d : ℕ) (s : V) :=
   add (mul d y) (mul p s) = add (mul n v) (mul (wt s) q)

def Spread (s : V) :=
  s.a < wt s ∧ s.b < wt s ∧ s.c < wt s ∧ s.d < wt s

/-- Extremality against the four anchors and the first descent step on mixtures. -/
structure Contacts (p : ℕ) (a q : V) (f : ℕ → V) : Prop where
  index : 0 < p
  large : p < wt q
  fixed : Known f (seeds p a q)
  bounded : ∀ k, free p a q k → slot p k a q (f k)
  extreme : ∀ k, free p a q k → ∀ d, 0 < d → ∀ s,
    ¬ Span p q (diff q (f k)) (diff q (f k)) 0 d s
  descent : ∀ k, free p a q k → ∀ y, on p a y → ∀ n d, 0 < d → ∀ s,
    Span p q (diff q (f k)) y n d s → (Spread s ∨ (0 < n ∧ 0 < wt s)) →
    below q y ∧ below (f (code p a (diff y q))) (diff y q)


end Graviterra.Simple
namespace Graviterra.Residues

structure V where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  deriving DecidableEq

def coords (x : V) := [x.a,x.b,x.c,x.d]
def wt (x : V) := x.a + x.b + x.c + x.d

structure Root where
  p : ℕ
  a : V
  u : V
  n : ℕ
  deriving DecidableEq

def residue (p : ℕ) (x : V) (k : ℕ) : V :=
  ⟨x.a*k%p,x.b*k%p,x.c*k%p,x.d*k%p⟩

def Allowed (p : ℕ) (x : V) : Prop :=
  x.a < p ∧ x.b < p ∧ x.c < p ∧ x.d < p ∧ ∀ k, 0 < k → k < p → p < wt (residue p x k)

def Equivalent (p : ℕ) (x y : V) : Prop :=
  ∃ k < p, Nat.gcd k p = 1 ∧ List.Perm (coords (residue p x k)) (coords y)

def axisBase (p r : ℕ) : ℕ := if r = 0 then 2*p else p+r

def make (p : ℕ) (a : V) (k : ℕ) : Root :=
  let v := residue p a k
  let u := V.mk (axisBase p v.a) (axisBase p v.b) (axisBase p v.c) (axisBase p v.d)
  ⟨p,a,u,(30*p-wt u)/p⟩

def Above (p : ℕ) (q : V) := p < q.a ∧ p < q.b ∧ p < q.c ∧ p < q.d

def Shift (r : Root) (t : V) : V :=
  ⟨r.u.a+t.a*r.p,r.u.b+t.b*r.p,r.u.c+t.c*r.p,r.u.d+t.d*r.p⟩
def reps : List (ℕ × V) := [
  (2,⟨0,1,1,1⟩),
  (2,⟨1,1,1,1⟩),
  (3,⟨0,1,1,2⟩),
  (3,⟨1,1,1,1⟩),
  (3,⟨1,1,1,2⟩),
  (3,⟨1,1,2,2⟩),
  (4,⟨0,1,1,3⟩),
  (4,⟨1,1,1,2⟩),
  (4,⟨1,1,1,3⟩),
  (4,⟨1,1,2,3⟩),
  (4,⟨1,1,3,3⟩),
  (5,⟨0,1,1,4⟩),
  (5,⟨0,1,2,3⟩),
  (5,⟨1,1,1,3⟩),
  (5,⟨1,1,1,4⟩),
  (5,⟨1,1,2,2⟩),
  (5,⟨1,1,2,3⟩),
  (5,⟨1,1,2,4⟩),
  (5,⟨1,1,3,4⟩),
  (5,⟨1,1,4,4⟩),
  (5,⟨1,2,3,4⟩),
  (6,⟨0,1,1,5⟩),
  (6,⟨1,1,1,4⟩),
  (6,⟨1,1,1,5⟩),
  (6,⟨1,1,2,3⟩),
  (6,⟨1,1,2,5⟩),
  (6,⟨1,1,3,5⟩),
  (6,⟨1,1,4,5⟩),
  (6,⟨1,1,5,5⟩),
  (6,⟨1,2,3,5⟩)]

def Ordered (a q : V) :=
  (a.a = a.b → q.a ≤ q.b) ∧ (a.b = a.c → q.b ≤ q.c) ∧ (a.c = a.d → q.c ≤ q.d)


end Graviterra.Residues
namespace Graviterra.Join
def cv (v : Residues.V) : Sieve.V := ⟨v.a,v.b,v.c,v.d⟩
def cr (r : Residues.Root) : Sieve.Root := ⟨r.p,cv r.a,cv r.u,r.n⟩
def finalV (v : Sieve.V) : Simple.V := ⟨v.a,v.b,v.c,v.d⟩

def Weighted :=
  ∀ p, 2 ≤ p → p ≤ 6 → ∀ a : Residues.V, (p,a) ∈ Residues.reps →
  ∀ k < p, ∀ q, Residues.Above p q →
  Residues.residue p q 1 = Residues.residue p a k → Residues.Ordered a q →
  Sieve.Eligible p (cv a) (cv q) → Sieve.Primitive p (cv a) (cv q) →
  ∀ f, ¬ Simple.Contacts p
    (finalV (Sieve.swap (cv a) (cv a))) (finalV (Sieve.swap (cv a) (cv q))) f

theorem weighted_exclusion : Weighted := by sorry
end Graviterra.Join

