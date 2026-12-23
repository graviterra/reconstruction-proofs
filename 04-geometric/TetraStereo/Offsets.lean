module
public import Mathlib.Data.Nat.Basic
@[expose] public section
/-! Graviterra · Two-parity exclusions in the scaled edge lattice. -/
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
def outside (p : ℕ) (q v : V) : Bool :=
  !below (mul (wt q-p) v) (mul (wt v) q)

/-- A mixed point is a positive multiple of v plus nonzero anchor terms, or
    a combination of at least two anchors. The witness uses integer arithmetic. -/
def mixed (p : ℕ) (q v y : V) (n d : ℕ) : Bool :=
  let m := wt q-p
  let l := add (mul (d*m) y) (mul (n*wt v) q)
  let r := add (mul (n*m) v) (mul (d*wt y) q)
  0 < d && below l r &&
    (if n = 0 then
      let s := diff r l
      s.a < wt s && s.b < wt s && s.c < wt s && s.d < wt s
    else !(l == r))

def Known (f : ℕ → V) (xs : List (ℕ × V)) := ∀ x ∈ xs, f x.1 = x.2

/-- Necessary conditions in the scaled lattice with a unit second coordinate
of the residue generator. The offset law is just the first descent step. -/
structure Frame (p : ℕ) (a q : V) (f : ℕ → V) : Prop where
  positive : 0 < p
  fixed : Known f (seeds p a q)
  bounded : ∀ k, free p a q k → slot p k a q (f k)
  exposed : ∀ k, free p a q k → outside p q (diff q (f k))
  offsets : ∀ k, free p a q k → ∀ y, on p a y → ∀ n d, mixed p q (diff q (f k)) y n d →
    below q y ∧ below (f (code p a (diff y q))) (diff y q)

def atIndex (i : ℕ) : V :=
  ⟨i%1000,i/1000%1000,i/1000000%1000,i/1000000000%1000⟩

def Impossible (i : ℕ) :=
  ∀ f, ¬ Frame (i/1000000000000000000000000) (atIndex (i/1000000000000)) (atIndex i) f

end Graviterra.Simple
