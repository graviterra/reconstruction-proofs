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

def steps (x y t n : ℕ) :=
  let lo := if x == y then t else 0
  List.range' lo (n+1-lo)

def layer (s : Root) (i : ℕ) :=
  (steps s.a.a s.a.b i (s.n-i)).flatMap fun j =>
  (steps s.a.b s.a.c j (s.n-i-j)).flatMap fun k =>
  (steps s.a.c s.a.d k (s.n-i-j-k)).map fun l =>
    V.mk (s.u.a+i*s.p) (s.u.b+j*s.p) (s.u.c+k*s.p) (s.u.d+l*s.p)

def encode (x : V) := x.a + 1000*x.b + 1000000*x.c + 1000000000*x.d
def swap (a x : V) := if a.a == 1 then V.mk x.b x.a x.c x.d else x
def label (s : Root) (q : V) :=
  s.p * 1000000000000000000000000 + 1000000000000 * encode (swap s.a s.a) + encode (swap s.a q)

def price (s : Root) (q : V) : Bool :=
  wt s.a % s.p != 0 && 30*s.p < wt q + min (min q.a q.b) (min q.c q.d)

def scaled (s : Root) (y : V) : Bool :=
  let i := if s.a.a == 1 then y.a else y.b
  y.a % s.p == i*s.a.a % s.p && y.b % s.p == i*s.a.b % s.p &&
  y.c % s.p == i*s.a.c % s.p && y.d % s.p == i*s.a.d % s.p

def inside (m p r q y : ℕ) : Bool := m*y ≤ r*q && r*q < m*(y+p)

def obstructs (s : Root) (q y : V) : Bool :=
  let m := wt q - s.p
  let r := wt y
  0 < r && scaled s y &&
  (y.a < q.a || y.b < q.b || y.c < q.c || y.d < q.d) &&
  inside m s.p r q.a y.a && inside m s.p r q.b y.b &&
  inside m s.p r q.c y.c && inside m s.p r q.d y.d

def Possible (s : Root) (q : V) : Prop :=
  price s q = false ∧ ∀ y, obstructs s q y = false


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

def spread (s : V) :=
  s.a < wt s ∧ s.b < wt s ∧ s.c < wt s ∧ s.d < wt s

/-- The equation is d y = ∑ sᵢ(q-p eᵢ), with d positive and s nonnegative.
At least two distinct anchors occur exactly when spread holds. -/
def Dominates (p : ℕ) (a q : V) :=
  ∀ y, lattice p a y → ∀ d : ℕ, 0 < d → ∀ s, spread s →
    plus (times d y) (times p s) = times (wt s) q → under q y

theorem total_bound {p : ℕ} {a q : V} (hq : above p q)
    (prices : Eligible p a q) : wt q ≤ 30*p := by sorry

theorem price_bound {p : ℕ} {a q : V} (hq : above p q) (valid : Eligible p a q)
    (nontrivial : wt a % p ≠ 0) : wt q + min (min q.a q.b) (min q.c q.d) ≤ 30*p := by sorry

theorem mixed_or_anchor {p : ℕ} {a q y s : V} {d : ℕ}
    (primitive : Primitive p a q) (dom : Dominates p a q) (lat : lattice p a y)
    (pos : 0 < wt s) (small : s.a < d ∧ s.b < d ∧ s.c < d ∧ s.d < d)
    (eq : plus (times d y) (times p s) = times (wt s) q) : under q y := by sorry

theorem cell {p : ℕ} {a q y : V}
    (hp : 0 < p) (hq : above p q)
    (primitive : Primitive p a q) (dom : Dominates p a q)
    (lat : lattice p a y) (nonzero : 0 < wt y)
    (ha : inside (wt q-p) p (wt y) q.a y.a)
    (hb : inside (wt q-p) p (wt y) q.b y.b)
    (hc : inside (wt q-p) p (wt y) q.c y.c)
    (hd : inside (wt q-p) p (wt y) q.d y.d) : under q y := by sorry

theorem possible {p : ℕ} {a q : V} (hp : 0 < p) (hq : above p q)
    (prices : Eligible p a q) (prim : Primitive p a q) (dom : Dominates p a q) :
    Possible ⟨p,a,q,0⟩ q := by sorry

end Graviterra.Sieve
