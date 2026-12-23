module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases

@[expose] public section
/-!
# Graviterra · Smooth tops in ordered integral edge coordinates
Michael J Reale, Ph.D. and ChatGPT Astra (AI)
-/
namespace Graviterra.Smooth
open Finset
structure Q where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  deriving DecidableEq

def wt (x : Q) := x.a+x.b+x.c+x.d
def plus (x y : Q) : Q := ⟨x.a+y.a,x.b+y.b,x.c+y.c,x.d+y.d⟩
def times (n : ℕ) (x : Q) : Q := ⟨n*x.a,n*x.b,n*x.c,n*x.d⟩
def divisor (x : Q) := (x.a.gcd x.b).gcd (x.c.gcd x.d)
def zero : Q := ⟨0,0,0,0⟩
def code (x : Q) := x.a%2 + 2*(x.b%2) + 4*(x.c%2) + 8*(x.d%2)
def Below (x y : Q) := x.a ≤ y.a ∧ x.b ≤ y.b ∧ x.c ≤ y.c ∧ x.d ≤ y.d
def Pos (x : Q) := 0 < x.a ∧ 0 < x.b ∧ 0 < x.c ∧ 0 < x.d
def anchors (q : Q) : List Q :=
  [⟨q.a-1,q.b,q.c,q.d⟩, ⟨q.a,q.b-1,q.c,q.d⟩,
   ⟨q.a,q.b,q.c-1,q.d⟩, ⟨q.a,q.b,q.c,q.d-1⟩]
def cost (w x : Q) := w.a*x.a + w.b*x.b + w.c*x.c + w.d*x.d
def Linear (f : Q → ℝ) := ∀ x y, f (plus x y) = f x + f y
def Inside (D : Finset Q) (x : Q) := ∀ f : Q → ℝ, Linear f →
  ∀ b, (∀ y ∈ D, b ≤ f y) → b ≤ f x

/-- In the lattice basis given by the negatives of the four primitive edge
directions, the four anchors occur and every point is below the top. -/
structure Frame (N : ℕ) (w q : Q) (U : Finset Q) : Prop where
  ordered : q.a ≤ q.b ∧ q.b ≤ q.c ∧ q.c ≤ q.d
  positive : Pos q
  prices : Pos w
  top : N < cost w q
  light : ∀ x ∈ U, 0 < cost w x ∧ cost w x ≤ N
  size : U.card = 14
  box : ∀ x ∈ U, Below x q
  axes : ∀ x ∈ anchors q, x ∈ U
  parity : ∀ i < 16, ∃ x ∈ insert zero (insert q U), code x = i
  empty : ∀ x, Inside (insert zero (insert q U)) x → x ∈ insert zero (insert q U)
  exposed : ∃ g : Q → Q → ℝ, ∀ v ∈ U, Linear (g v) ∧ g v v = 0 ∧
    0 < g v q ∧ ∀ u ∈ U, u ≠ v → 0 < g v u

theorem lin_zero {f : Q → ℝ} (h : Linear f) : f zero = 0 := by
  have e : f zero = f zero + f zero := h zero zero
  linarith

theorem lin_nat {f : Q → ℝ} (h : Linear f) (k : ℕ) (x : Q) : f (times k x) = k * f x := by
  induction k with
  | zero => simp [times, ← show zero = Q.mk 0 0 0 0 from rfl, lin_zero h]
  | succ k ih =>
    have e : times (k+1) x = plus (times k x) x := by simp [times,plus,Nat.succ_mul]
    rw [e,h,ih,Nat.cast_succ]; ring

def box (M : ℕ) : List Q :=
  (List.range (M+1)).flatMap fun a =>
  (List.range (M+1)).flatMap fun b =>
  (List.range (M+1)).flatMap fun c =>
  (List.range (M+1)).map fun d => ⟨a,b,c,d⟩

theorem in_box {M : ℕ} {x : Q} (h : wt x ≤ M) : x ∈ box M := by
  rcases x with ⟨a,b,c,d⟩
  simp only [wt] at h
  simp [box]
  omega

theorem average {x p : Q} (h : code x = code p) : ∃ y, plus y y = plus x p := by
  unfold code at h
  refine ⟨⟨(x.a+p.a)/2,(x.b+p.b)/2,(x.c+p.c)/2,(x.d+p.d)/2⟩,?_⟩
  simp only [plus,Q.mk.injEq]
  omega

theorem invariantHull (A S : Finset Q) (ne : S.Nonempty)
    (step : ∀ x ∈ S, ∃ p ∈ A, ∃ y ∈ S, plus y y = plus x p) :
    ∃ x ∈ S, Inside A x := by
  let closed := fun T : Finset Q =>
    T.Nonempty ∧ ∀ x ∈ T, ∃ p ∈ A, ∃ y ∈ T, plus y y = plus x p
  let family := S.powerset.filter closed
  have fam : S ∈ family := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl S), ne, step⟩
  obtain ⟨T,hT,minT⟩ := exists_min_image family card ⟨S,fam⟩
  obtain ⟨inc,nT,nextT⟩ := mem_filter.mp hT
  have sub := mem_powerset.mp inc
  obtain ⟨x,hx⟩ := nT
  refine ⟨x,sub hx,?_⟩
  intro f add b support
  let U := T.filter (fun z => b ≤ f z)
  have nonempty : U.Nonempty := by
    obtain ⟨z,hz,maxz⟩ := exists_max_image T f ⟨x,hx⟩
    obtain ⟨p,hp,y,hy,e⟩ := nextT z hz
    have eq := congrArg f e
    rw [add,add] at eq
    have := support p hp
    have := maxz y hy
    exact ⟨z,mem_filter.mpr ⟨hz,by linarith⟩⟩
  have su : U ⊆ T := filter_subset _ _
  have member : U ∈ family := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (Subset.trans su sub), nonempty, ?_⟩
    intro z hz
    obtain ⟨p,hp,y,hy,e⟩ := nextT z (su hz)
    have eq := congrArg f e
    rw [add,add] at eq
    have := (mem_filter.mp hz).2
    have := support p hp
    exact ⟨p,hp,y,mem_filter.mpr ⟨hy,by linarith⟩,e⟩
  have eq := eq_of_subset_of_card_le su (minT U member)
  have : x ∈ U := eq.symm ▸ hx
  exact (mem_filter.mp this).2

end Graviterra.Smooth
