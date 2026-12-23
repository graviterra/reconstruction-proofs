module
public import TetraStereo.Sieve
import Mathlib.Tactic.Ring
@[expose] public section
/-! Graviterra · From ordinary anchor hypotheses to the first-stage sieve. -/
namespace Graviterra.Sieve
set_option maxHeartbeats 1800000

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

private theorem low (w x : ℕ) (h : 0 < w) : x ≤ w*x := by
  simpa using Nat.mul_le_mul_right x h

private theorem twice (w x : ℕ) (h : 1 < w) : 2*x ≤ w*x := Nat.mul_le_mul_right x h

theorem total_bound {p : ℕ} {a q : V} (hq : above p q)
    (prices : Eligible p a q) : wt q ≤ 30*p := by
  obtain ⟨w,⟨wa,wb,wc,wd⟩,_,ok⟩ := prices
  have est := ok ⟨q.a-p,q.b,q.c,q.d⟩ (by simp [anchors])
  have a0 := low w.a (q.a-p) wa
  have b1 := low w.b q.b wb
  have c1 := low w.c q.c wc
  have d1 := low w.d q.d wd
  unfold above at hq
  unfold wt
  simp only [cost] at est
  omega

theorem price_bound {p : ℕ} {a q : V} (hq : above p q) (valid : Eligible p a q)
    (nontrivial : wt a % p ≠ 0) : wt q + min (min q.a q.b) (min q.c q.d) ≤ 30*p := by
  obtain ⟨w,hw,hint,ok⟩ := valid
  obtain ⟨wa,wb,wc,wd⟩ := hw
  have side : 1 < w.a ∨ 1 < w.b ∨ 1 < w.c ∨ 1 < w.d := by
    by_contra h
    apply nontrivial
    simpa [wt,cost,show w.a = 1 by omega,show w.b = 1 by omega,
      show w.c = 1 by omega,show w.d = 1 by omega] using hint
  simp [anchors,cost] at ok
  have a0 := low w.a (q.a-p) wa
  have b0 := low w.b (q.b-p) wb
  have a1 := low w.a q.a wa
  have b1 := low w.b q.b wb
  have c1 := low w.c q.c wc
  have d1 := low w.d q.d wd
  unfold wt
  unfold above at hq
  rcases side with ha|hb|hc|hd
  · have := twice w.a q.a ha
    omega
  · have := twice w.b q.b hb
    omega
  · have := twice w.c q.c hc
    omega
  · have := twice w.d q.d hd
    omega

private theorem horizontal (p d y n q : ℕ) (e : d*y+p*n = n*q) :
    d*y = n*(q-p) := by
  rw [Nat.mul_sub,Nat.mul_comm n p,←e]
  omega

theorem mixed_or_anchor {p : ℕ} {a q y s : V} {d : ℕ}
    (primitive : Primitive p a q) (dom : Dominates p a q) (lat : lattice p a y)
    (pos : 0 < wt s) (small : s.a < d ∧ s.b < d ∧ s.c < d ∧ s.d < d)
    (eq : plus (times d y) (times p s) = times (wt s) q) : under q y := by
  by_cases multi : spread s
  · exact dom y lat d (Nat.zero_lt_of_lt small.1) s multi eq
  have single : s.a = wt s ∨ s.b = wt s ∨ s.c = wt s ∨ s.d = wt s := by
    unfold spread wt at multi
    unfold wt
    omega
  exfalso
  simp only [plus,times,V.mk.injEq] at eq
  obtain ⟨A,B,C,D⟩ := eq
  have thin := primitive y lat
  rcases single with ha|hb|hc|hd
  · apply thin ⟨q.a-p,q.b,q.c,q.d⟩ (by simp [anchors]) _ d pos (by omega)
    simp only [times,V.mk.injEq]
    have z : s.b = 0 ∧ s.c = 0 ∧ s.d = 0 := by unfold wt at ha;omega
    rw [ha] at A
    simp only [z.1,z.2.1,z.2.2,Nat.mul_zero,Nat.add_zero] at B C D
    exact ⟨horizontal _ _ _ _ _ A,B,C,D⟩
  · apply thin ⟨q.a,q.b-p,q.c,q.d⟩ (by simp [anchors]) _ d pos (by omega)
    simp only [times,V.mk.injEq]
    have z : s.a = 0 ∧ s.c = 0 ∧ s.d = 0 := by unfold wt at hb;omega
    rw [hb] at B
    simp only [z.1,z.2.1,z.2.2,Nat.mul_zero,Nat.add_zero] at A C D
    exact ⟨A,horizontal _ _ _ _ _ B,C,D⟩
  · apply thin ⟨q.a,q.b,q.c-p,q.d⟩ (by simp [anchors]) _ d pos (by omega)
    simp only [times,V.mk.injEq]
    have z : s.a = 0 ∧ s.b = 0 ∧ s.d = 0 := by unfold wt at hc;omega
    rw [hc] at C
    simp only [z.1,z.2.1,z.2.2,Nat.mul_zero,Nat.add_zero] at A B D
    exact ⟨A,B,horizontal _ _ _ _ _ C,D⟩
  · apply thin ⟨q.a,q.b,q.c,q.d-p⟩ (by simp [anchors]) _ d pos (by omega)
    simp only [times,V.mk.injEq]
    have z : s.a = 0 ∧ s.b = 0 ∧ s.c = 0 := by unfold wt at hd;omega
    rw [hd] at D
    simp only [z.1,z.2.1,z.2.2,Nat.mul_zero,Nat.add_zero] at A B C
    exact ⟨A,B,C,horizontal _ _ _ _ _ D⟩

private theorem component {m p r y q s : ℕ} (e : s+m*y = r*q) :
    p*m*y+p*s = p*r*q := by
  calc
    _ = p*(s+m*y) := by ring
    _ = _ := by rw [e]; ring

/-- Convert the half-open anchor cell inequalities into an ordinary integral
multiple of y expressed as a nonnegative combination of the four anchors. -/
theorem cell {p : ℕ} {a q y : V}
    (hp : 0 < p) (hq : above p q)
    (primitive : Primitive p a q) (dom : Dominates p a q)
    (lat : lattice p a y) (nonzero : 0 < wt y)
    (ha : inside (wt q-p) p (wt y) q.a y.a)
    (hb : inside (wt q-p) p (wt y) q.b y.b)
    (hc : inside (wt q-p) p (wt y) q.c y.c)
    (hd : inside (wt q-p) p (wt y) q.d y.d) : under q y := by
  let m := wt q-p
  let r := wt y
  let s := sub (times r q) (times m y)
  have a1 (v u : ℕ) (h : inside m p r v u) : r*v-m*u + m*u = r*v := by
    simp only [inside,Bool.and_eq_true,decide_eq_true_eq] at h
    exact Nat.sub_add_cancel h.1
  have a2 (v u : ℕ) (h : inside m p r v u) : r*v-m*u < p*m := by
    simp only [inside,Bool.and_eq_true,decide_eq_true_eq,Nat.mul_add] at h
    rw [Nat.mul_comm p]
    omega
  have h1 : plus s (times m y) = times r q := by
    simp only [s,plus,times,sub,V.mk.injEq]
    exact ⟨a1 _ _ ha,a1 _ _ hb,a1 _ _ hc,a1 _ _ hd⟩
  have weight : wt s = p*r := by
    have hw := congrArg wt h1
    have add (a b : V) : wt (plus a b) = wt a + wt b := by simp [wt,plus]; ring
    have scale (a : ℕ) (b : V) : wt (times a b) = a*wt b := by simp [wt,times]; ring
    have eq : wt q = m+p := by unfold m; unfold above at hq; unfold wt; omega
    rw [add,scale,scale,eq] at hw
    apply Nat.add_right_cancel (m := m*wt y)
    rw [hw]
    unfold r
    ring
  refine mixed_or_anchor (s:=s) (d:=p*m) primitive dom lat
    (by rw [weight]; exact Nat.mul_pos hp nonzero) ⟨a2 _ _ ha,a2 _ _ hb,a2 _ _ hc,a2 _ _ hd⟩ ?_
  rw [weight]
  simp only [plus,times,V.mk.injEq] at h1 ⊢
  exact ⟨component h1.1,component h1.2.1,component h1.2.2.1,component h1.2.2.2⟩

theorem possible {p : ℕ} {a q : V} (hp : 0 < p) (hq : above p q)
    (prices : Eligible p a q) (prim : Primitive p a q) (dom : Dominates p a q) :
    Possible ⟨p,a,q,0⟩ q := by
  constructor
  · by_contra h
    simp only [price,Bool.not_eq_false,Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq] at h
    exact (Nat.not_le_of_lt h.2) (price_bound hq prices h.1)
  · intro y
    by_contra h
    simp only [obstructs,Bool.not_eq_false,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨hy,hs⟩,short⟩,ha⟩,hb⟩,hc⟩,hd⟩ := h
    have lat : lattice p a y := by
      simp only [scaled,Bool.and_eq_true,beq_iff_eq] at hs
      exact ⟨_,hs.1.1.1,hs.1.1.2,hs.1.2,hs.2⟩
    have bounded := cell hp hq prim dom lat hy ha hb hc hd
    unfold under at bounded
    omega

end Graviterra.Sieve
