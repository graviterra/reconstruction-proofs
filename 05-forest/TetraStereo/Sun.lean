module

public import TetraStereo.Replication.Graph
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Basic.Real.Basic

@[expose] public section

/-! Graviterra · The 3-sun example. Ported from the Paper 5 archive to Lean 4.37.1. -/

/- From DelayPrices.lean -/

/-!
# Linear lower bounds for a transfer certificate

On an edge with prices A ≥ B, the two transfer inequalities certify
the smaller of 2B and (A+B)/2 per position at the tail.
-/
namespace Replication.GraphMargin.DelayCut

def Points (x r s : ℕ) : Prop := x ≤ r + s ∧ 2*x ≤ 3*r + s
def rate (A B : ℕ) : ℕ := if B ≤ A then min (2*B) ((A+B)/2) else 0

theorem pay {x r s : ℕ} (h : Points x r s) (A B : ℕ) :
    rate A B * x ≤ A*r + B*s := by
  obtain ⟨h₁,h₂⟩ := h
  by_cases e : B ≤ A
  · let k := rate A B
    have h3 : k ≤ 2*B ∧ 2*k ≤ A+B ∧ B ≤ k := by
      simp only [k,rate,ite_eq_left e]
      omega
    change k * x ≤ _
    have p := Nat.mul_le_mul_left (2*B-k) h₁
    have q := Nat.mul_le_mul_left (k-B) h₂
    have u : (2*B-k) + 2*(k-B) = k := by omega
    have v : (2*B-k) + 3*(k-B) ≤ A := by omega
    have w : (2*B-k) + (k-B) = B := by omega
    calc
      _ = (2*B-k)*x + (k-B)*(2*x) := by rw [← mul_assoc, mul_comm (k-B) 2, ← add_mul,u]
      _ ≤ (2*B-k)*(r+s) + (k-B)*(3*r+s) := Nat.add_le_add p q
      _ = ((2*B-k)+3*(k-B))*r + ((2*B-k)+(k-B))*s := by ring
      _ ≤ _ := by rw [w]; exact Nat.add_le_add_right (Nat.mul_le_mul_right r v) _
  · simp [rate,e]

def Route (d : Fin 3) (a b u au ua bu ub : ℕ) : Prop :=
  (if d = 2 then Points u ua au else Points a au ua) ∧
  (if d = 0 then Points b bu ub else Points u ub bu)

def out (d : Bool) (A B : ℕ) := if d then rate A B else 0

theorem arc {x y r s : ℕ} (d : Bool) (h : if d then Points x r s else Points y s r)
    (A B : ℕ) :
    out d A B * x + out (!d) B A * y ≤ A*r + B*s := by
  cases d
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    simpa [out, add_comm] using pay h B A
  · simp only [↓reduceIte] at h
    simpa [out] using pay h A B

abbrev Prices := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

abbrev Good (i j k : Fin 3) (t p : Prices) (n : ℕ) :=
  let A := p.1
  let B := p.2.1
  let C := p.2.2.1
  let U := p.2.2.2.1
  let V := p.2.2.2.2.1
  let W := p.2.2.2.2.2
  A ≤ t.1 + rate A B + rate A C + out (i != 2) A U + out (j != 2) A V ∧
  B ≤ t.2.1 + rate B C + out (i == 0) B U + out (k != 2) B W ∧
  C ≤ t.2.2.1 + out (j == 0) C V + out (k == 0) C W ∧
  U ≤ t.2.2.2.1 + out (!(i != 2)) U A + out (!(i == 0)) U B ∧
  V ≤ t.2.2.2.2.1 + out (!(j != 2)) V A + out (!(j == 0)) V C ∧
  W ≤ t.2.2.2.2.2 + out (!(k != 2)) W B + out (!(k == 0)) W C ∧
  n ≤ A+B+C+U+V+W

set_option maxHeartbeats 1800000 in
theorem price_bound
    {a b c u v w ab ba ac ca bc cb au ua bu ub av va cv vc bw wb cw wc : ℕ}
    (ha : 1 + ab + ac + au + av ≤ a)
    (hb : 1 + ba + bc + bu + bw ≤ b)
    (hc : 1 + ca + cb + cv + cw ≤ c)
    (hu : 1 + ua + ub ≤ u)
    (hv : 1 + va + vc ≤ v)
    (hw : 1 + wb + wc ≤ w)
    (p : Points a ab ba) (q : Points a ac ca) (r : Points b bc cb)
    {i j k : Fin 3} (x : Route i a b u au ua bu ub) (y : Route j a c v av va cv vc)
    (z : Route k b c w bw wb cw wc)
    (t P : Prices) (n : ℕ) (ok : Good i j k t P n) :
    n ≤ t.1*a + t.2.1*b + t.2.2.1*c + t.2.2.2.1*u + t.2.2.2.2.1*v + t.2.2.2.2.2*w := by
  rcases P with ⟨A,B,C,U,V,W⟩
  obtain ⟨hA,hB,hC,hU,hV,hW,tot⟩ := ok
  have first {s l m o : ℕ} {d : Fin 3} (h : if d = 2 then Points o m l else Points s l m)
      (R T : ℕ) := arc (x:=s) (y:=o) (r:=l) (s:=m) (d != 2) (by simpa using h) R T
  have last {s l m o : ℕ} {d : Fin 3} (h : if d = 0 then Points s l m else Points o m l)
      (R T : ℕ) := arc (x:=s) (y:=o) (r:=l) (s:=m) (d == 0) (by simpa using h) R T
  linarith only [Nat.mul_le_mul_left A ha, Nat.mul_le_mul_left B hb,
    Nat.mul_le_mul_left C hc, Nat.mul_le_mul_left U hu, Nat.mul_le_mul_left V hv,
    Nat.mul_le_mul_left W hw, Nat.mul_le_mul_right a hA, Nat.mul_le_mul_right b hB,
    Nat.mul_le_mul_right c hC, Nat.mul_le_mul_right u hU, Nat.mul_le_mul_right v hV,
    Nat.mul_le_mul_right w hW, tot, pay p A B, pay q A C, pay r B C, first x.1 A U,
    last x.2 B U, first y.1 A V, last y.2 C V, first z.1 B W, last z.2 C W]

#print axioms pay
#print axioms arc
#print axioms price_bound
end Replication.GraphMargin.DelayCut
/- From DelayCut.lean -/

/-!
# Low-cost static activations on a triangle with three attached triangles

The central edges point from a to b to c and from a to c.
The three other vertices come after both their neighbors (0),
between them (1) or before both (2). All but one pattern admit prices
certifying 44. In the last pattern we vary the costs to bound individual
row counts and one two-row sum.
-/
namespace Replication.GraphMargin.DelayCut

private def prices : Fin 3 → Fin 3 → Fin 3 → Prices :=
  ![![![(45,15,5,1,1,1), (41,19,3,1,1,5), (29,9,3,1,1,23)],
      ![(41,11,3,1,5,1), (33,11,1,1,3,3), (21,5,1,1,3,11)],
      ![(29,11,3,1,43,1), (21,11,1,1,27,3), (15,5,1,1,21,11)]],
    ![![(61,11,5,13,1,1), (81,17,3,19,1,5), (33,5,3,7,1,17)],
      ![(57,9,3,11,5,1), (49,9,1,11,3,3), (25,3,1,5,3,9)],
      ![(47,9,3,11,61,1), (43,9,1,11,49,3), (19,3,1,5,25,9)]],
    ![![(35,11,5,81,1,1), (35,17,3,105,1,5), (19,5,3,41,1,17)],
      ![(35,9,3,73,5,1), (27,9,1,65,3,3), (15,3,1,29,3,9)],
      ![(23,9,3,61,37,1), (15,9,1,49,21,3), (9,3,1,23,15,9)]]]

set_option maxHeartbeats 2000000 in
private theorem verified : ∀ i j k : Fin 3, (i = 0 ∧ j = 1 ∧ k = 2) ∨
    Good i j k (1,1,1,1,1,1) (prices i j k) 44 := by decide +kernel

theorem low_counts
    {a b c u v w ab ba ac ca bc cb au ua bu ub av va cv vc bw wb cw wc : ℕ}
    (ha : 1 + ab + ac + au + av ≤ a)
    (hb : 1 + ba + bc + bu + bw ≤ b)
    (hc : 1 + ca + cb + cv + cw ≤ c)
    (hu : 1 + ua + ub ≤ u)
    (hv : 1 + va + vc ≤ v)
    (hw : 1 + wb + wc ≤ w)
    (p : Points a ab ba) (q : Points a ac ca) (r : Points b bc cb)
    {i j k : Fin 3} (x : Route i a b u au ua bu ub) (y : Route j a c v av va cv vc)
    (z : Route k b c w bw wb cw wc)
    (small : a+b+c+u+v+w ≤ 43) :
    1 ≤ a ∧ 4 ≤ b ∧ 11 ≤ u ∧ 2 ≤ w ∧ 24 ≤ c+v := by
  have go := price_bound ha hb hc hu hv hw p q r x y z
  rcases verified i j k with ⟨rfl,rfl,rfl⟩|large
  · have L := go (1,3,1,1,1,1) (25,7,1,1,3,13) 50 (by decide +kernel)
    have M := go (1,1,1,3,1,1) (33,9,1,3,3,15) 64 (by decide +kernel)
    have N := go (1,1,1,1,1,3) (21,5,1,1,3,15) 46 (by decide +kernel)
    have O := go (1,1,3,1,3,1) (45,9,3,1,9,23) 90 (by decide +kernel)
    clear hb hc hu hv hw
    dsimp only at L M N O
    omega
  · have g := go _ _ _ large
    dsimp only at g
    omega
#print axioms low_counts
end Replication.GraphMargin.DelayCut
/- From DelaySunGraph.lean -/

/-!
# A six-vertex example for the static activation bounds

The graph is the 3-sun. Vertices 2, 3, 4 form a triangle. The three
other vertices complete one extra triangle each. The common prohibited
length is three, hence the common edge weight is two.
-/
namespace Replication.GraphMargin.DelaySun
open Finset

theorem sum_six (a : Fin 6 → ℕ) :
    ∑ i, a i = a 0 + (a 1 + (a 2 + (a 3 + (a 4 + a 5)))) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rfl

def graph : Graph (Fin 6) where
  q := ![![0,0,2,2,0,0],
         ![0,0,2,0,2,0],
         ![2,2,0,2,2,0],
         ![2,0,2,0,2,2],
         ![0,2,2,2,0,2],
         ![0,0,0,2,2,0]]
  symm := by decide +kernel
  diag := by decide +kernel

/-- Ranks for the order 0,4,1,3,2,5. -/
def order : Fin 6 → ℕ := ![0,2,4,3,1,5]

/-- Entry i,j counts activations of i caused by j. The edge between
5 and 3 contributes one in each direction. -/
def transfers : Fin 6 → Fin 6 → ℕ :=
  ![![0,0,2,8,0,0],
    ![0,0,2,0,0,0],
    ![0,0,0,0,0,0],
    ![0,0,2,0,0,1],
    ![0,6,2,8,0,4],
    ![0,0,0,1,0,0]]

/-- The static necessary conditions on the ordered activation totals.
Here the row sum plus one counts all activated positions of a vertex. -/
theorem certificate :
    (∀ i, transfers i i = 0) ∧
    (∑ i, (1 + ∑ j, transfers i j)) = 42 ∧
    ∀ i j, 0 < graph.q i j →
      (1 + ∑ k, transfers i k ≤ transfers i j + transfers j i ∧
        graph.q i j * (1 + ∑ k, transfers i k) ≤
          (graph.q i j + 1) * transfers i j + transfers j i) ∨
      (1 + ∑ k, transfers j k ≤ transfers j i + transfers i j ∧
        graph.q i j * (1 + ∑ k, transfers j k) ≤
          (graph.q i j + 1) * transfers j i + transfers i j) := by
  simp only [sum_six]
  decide +kernel

#print axioms sum_six
#print axioms certificate
end Replication.GraphMargin.DelaySun
/- From DelaySunNames.lean -/

/-!
# Ordering the central triangle of the 3-sun

A relation covering the edges with no directed triangle admits an
ordered naming of the three central vertices. Each attached leaf is
then named by the pair of central vertices it sees.
-/
namespace Replication.GraphMargin.DelaySun

theorem names (R : Fin 6 → Fin 6 → Prop)
    (hR : ∀ i j, graph.q i j = 2 → R i j ∨ R j i)
    (cycle : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → R i j → R j k → R k i → False) :
    ∃ a b c u v w : Fin 6, R a b ∧ R a c ∧ R b c ∧
      graph.q a u = 2 ∧ graph.q b u = 2 ∧ graph.q a v = 2 ∧ graph.q c v = 2 ∧
      graph.q b w = 2 ∧ graph.q c w = 2 ∧ graph.q a b = 2 ∧
      ({a,b,c,u,v,w} : Finset (Fin 6)).card = 6 ∧
      (∀ f : Fin 6 → ℕ, ∑ i, f i = f a + f b + f c + f u + f v + f w) := by
  rcases hR 2 3 rfl with h23 | h32 <;>
    rcases hR 2 4 rfl with h24 | h42 <;>
    rcases hR 3 4 rfl with h34 | h43
  · refine ⟨2,3,4,0,1,5,h23,h24,h34,rfl,rfl,rfl,rfl,rfl,rfl,rfl,by decide +kernel,?_⟩
    intro f
    rw [sum_six]
    ac_rfl
  · refine ⟨2,4,3,1,0,5,h24,h23,h43,rfl,rfl,rfl,rfl,rfl,rfl,rfl,by decide +kernel,?_⟩
    intro f
    rw [sum_six]
    ac_rfl
  · exact (cycle 2 3 4 (by decide) (by decide) (by decide) h23 h34 h42).elim
  · refine ⟨4,2,3,1,5,0,h42,h43,h23,rfl,rfl,rfl,rfl,rfl,rfl,rfl,by decide +kernel,?_⟩
    intro f
    rw [sum_six]
    ac_rfl
  · refine ⟨3,2,4,0,5,1,h32,h34,h24,rfl,rfl,rfl,rfl,rfl,rfl,rfl,by decide +kernel,?_⟩
    intro f
    rw [sum_six]
    ac_rfl
  · exact (cycle 3 2 4 (by decide) (by decide) (by decide) h32 h24 h43).elim
  · refine ⟨3,4,2,5,0,1,h34,h32,h42,rfl,rfl,rfl,rfl,rfl,rfl,rfl,by decide +kernel,?_⟩
    intro f
    rw [sum_six]
    ac_rfl
  · refine ⟨4,3,2,5,1,0,h43,h42,h32,rfl,rfl,rfl,rfl,rfl,rfl,rfl,by decide +kernel,?_⟩
    intro f
    rw [sum_six]
    ac_rfl

#print axioms names
end Replication.GraphMargin.DelaySun
/- From DelaySunRows.lean -/

/-!
# Four response lengths on the 3-sun

The first edge forces the two initial responses to sum to at least
four. Adding w at b costs two more positions, exhausting the available
slack at a and b. The two edges to u must then be paid entirely at u.
-/
namespace Replication.GraphMargin.DelaySun
open Finset

theorem exclude (a b u w : Fin 6) (ab : graph.q a b = 2) (au : graph.q a u = 2)
    (bu : graph.q b u = 2) (bw : graph.q b w = 2) (aw : a ≠ w)
    (F : Fin 6 → Finset (Fin 6) → ℕ) (pos : ∀ i S, 0 < F i S)
    (start : ∀ i, F i ∅ = 1) (mon : ∀ i, Monotone (F i))
    (law : ∀ i j, i ≠ j → ∀ S T : Finset (Fin 6), j ∉ S → i ∉ T →
      graph.q i j ≤ (F i (insert j S) - F i S) / F j T + (F j (insert i T) - F j T) / F i S)
    (A B U W : ℕ) (ha : F a univ ≤ A) (hb : F b univ ≤ B) (hu : F u univ ≤ U)
    (hw : F w univ ≤ W) (pa : 1 ≤ A) (pb : 4 ≤ B) (pu : 11 ≤ U)
    (pw : 2 ≤ W) (tiny : A+B+U+W ≤ 19) : False := by
  have ne {i j : Fin 6} (e : graph.q i j = 2) : i ≠ j := by
    rintro rfl
    rw [graph.diag] at e
    omega
  have first := law a b (ne ab) ∅ ∅ (notMem_empty _) (notMem_empty _)
  simp only [ab,start,insert_empty_eq,Nat.div_one] at first
  have ap := pos a {b}
  have bp := pos b {a}
  have al := (mon a (subset_univ {b})).trans ha
  have wl := (mon w (subset_univ {b})).trans hw
  have next := law b w (ne bw) {a} ∅ (by simpa using aw.symm) (notMem_empty _)
  simp only [bw,start,insert_empty_eq,Nat.div_one] at next
  have small : F w {b} - 1 < F b {a} := by omega
  rw [Nat.div_eq_of_lt small,add_zero] at next
  have bl := (mon b (subset_univ (insert w {a}))).trans hb
  have fullA : F a (insert u {b}) - F a {b} = 0 := by
    have := (mon a (subset_univ (insert u {b}))).trans ha
    omega
  have left := law a u (ne au) {b} ∅ (by simpa using (ne bu).symm) (notMem_empty _)
  rw [au,fullA,Nat.zero_div,zero_add,start,insert_empty_eq] at left
  have l := (Nat.le_div_iff_mul_le ap).mp left
  have uw : u ≠ w := by
    rintro rfl
    have := (mon u (subset_univ {a})).trans hw
    omega
  have fullB : F b (insert u (insert w {a})) - F b (insert w {a}) = 0 := by
    have := (mon b (subset_univ (insert u (insert w {a})))).trans hb
    omega
  have right := law b u (ne bu) (insert w {a}) {a}
    (by simp [uw,(ne au).symm]) (by simpa using (ne ab).symm)
  rw [bu,fullB,Nat.zero_div,zero_add] at right
  have r := (Nat.le_div_iff_mul_le (pos b (insert w {a}))).mp right
  have := (mon u (subset_univ (insert b {a}))).trans hu
  omega

#print axioms exclude
end Replication.GraphMargin.DelaySun
/- From DelaySunCost.lean -/

/-!
# The two certificates together exclude all costs below 44

Both sets of inequalities are necessary for the same vector of positive
position counts. The two sets of witnesses need no other compatibility.
-/
namespace Replication.GraphMargin.DelaySun
open Finset DelayCut

theorem joint_cost (N : Fin 6 → ℕ) (d : Fin 6 → Fin 6 → ℕ)
    (room : ∀ i, 1 + ∑ j, d i j ≤ N i)
    (edge : ∀ i j, graph.q i j = 2 →
      Points (1 + ∑ k, d i k) (d i j) (d j i) ∨
      Points (1 + ∑ k, d j k) (d j i) (d i j))
    (F : Fin 6 → Finset (Fin 6) → ℕ) (pos : ∀ i S, 0 < F i S)
    (start : ∀ i, F i ∅ = 1) (mon : ∀ i, Monotone (F i))
    (bound : ∀ i, F i univ ≤ N i)
    (law : ∀ i j, i ≠ j → ∀ S T : Finset (Fin 6), j ∉ S → i ∉ T →
      graph.q i j ≤ (F i (insert j S) - F i S) / F j T + (F j (insert i T) - F j T) / F i S) :
    44 ≤ ∑ i, N i := by
  by_contra! small
  let X := fun i => 1 + ∑ j, d i j
  let R := fun i j => Points (X i) (d i j) (d j i)
  have step {i j k : Fin 6} (ne : i ≠ k) (h : R j k) : d j i < d k j := by
    have z := sum_le_sum_of_subset_of_nonneg (f := d j)
      (subset_univ ({i,k} : Finset (Fin 6))) (fun _ _ _ => Nat.zero_le _)
    rw [sum_pair ne] at z
    have s : 1 + ∑ t, d j t ≤ d j k + d k j := h.1
    omega
  have cycle (i j k : Fin 6) (e : i ≠ j) (f : i ≠ k) (g : j ≠ k)
      (p : R i j) (q : R j k) (r : R k i) : False :=
    (step f q).not_ge ((step e.symm r).trans (step g.symm p)).le
  obtain ⟨a,b,c,u,v,w,p,q,r,au,bu,av,cv,bw,cw,ab,_,tot⟩ := names R edge cycle
  have ne {i j} (h : graph.q i j = 2) : i ≠ j := by
    rintro rfl
    rw [graph.diag] at h
    omega
  have leaf {i j k} (e : i ≠ j) (h : R i j) (l : graph.q i k = 2) (m : graph.q j k = 2) :
      ∃ t, DelayCut.Route t (X i) (X j) (X k) (d i k) (d k i) (d j k) (d k j) := by
    rcases edge _ _ l with z|z <;> rcases edge _ _ m with y|y
    · exact ⟨0,by simpa [DelayCut.Route] using And.intro z y⟩
    · exact ⟨1,by simpa [DelayCut.Route] using And.intro z y⟩
    · exact (cycle i j k e (ne l) (ne m) h y z).elim
    · exact ⟨2,by simpa [DelayCut.Route] using And.intro z y⟩
  have distinct (i : Fin 6) := tot (fun j => if j = i then 1 else 0)
  have ac : a ≠ c := by
    rintro rfl
    have := distinct a
    simp at this
    omega
  have bc : b ≠ c := by
    rintro rfl
    have := distinct b
    simp at this
    omega
  have aw : a ≠ w := by
    rintro rfl
    have := distinct a
    simp at this
  obtain ⟨_,x⟩ := leaf (ne ab) p au bu
  obtain ⟨_,y⟩ := leaf ac q av cv
  obtain ⟨_,z⟩ := leaf bc r bw cw
  have row (i) : X i = 1 + (d i a + d i b + d i c + d i u + d i v + d i w) :=
    congrArg (1+·) (tot (d i))
  have sx := sum_le_sum (s := univ) (f := X) (g := N) (fun i _ => room i)
  rw [tot X] at sx
  have cost : X a + X b + X c + X u + X v + X w ≤ 43 := Nat.le_of_lt_succ (sx.trans_lt small)
  have h := low_counts (a:=X a) (b:=X b) (c:=X c) (u:=X u) (v:=X v) (w:=X w)
    (by rw [row a]; omega) (by rw [row b]; omega) (by rw [row c]; omega)
    (by rw [row u]; omega) (by rw [row v]; omega) (by rw [row w]; omega)
    p q r x y z cost
  have cap (i) : X i ≤ N i := room i
  rw [tot N] at small
  exact exclude a b u w ab au bu bw aw F pos start mon law _ _ _ _
    (bound a) (bound b) (bound u) (bound w) (h.1.trans (cap a)) (h.2.1.trans (cap b))
    (h.2.2.1.trans (cap u)) (h.2.2.2.1.trans (cap w))
    (by have := cap c; have := cap v; omega)

#print axioms joint_cost
end Replication.GraphMargin.DelaySun
/- From DelaySun.lean -/

/-!
# The path minimum on the 3-sun

The lower bound counts just the paths of lengths zero, one and two.
All 512 ways to orient the nine edges obey this bound, even if cyclic.
The attaining order has no paths of length three.
-/
namespace Replication.GraphMargin.DelaySun
open Finset

private def toll (b : Bool) (n : ℕ) : ℕ := if b then 2*n else 0

/-- The nine bits direct edges 02,03,12,14,23,24,34,35,45.
A true bit directs its edge towards the smaller label. -/
private def twoSteps (a b c d e g h j k : Bool) : ℕ :=
  let x₀ := 1 + (toll a 1 + toll b 1)
  let x₁ := 1 + (toll c 1 + toll d 1)
  let x₂ := 1 + (toll (!a) 1 + (toll (!c) 1 + (toll e 1 + toll g 1)))
  let x₃ := 1 + (toll (!b) 1 + (toll (!e) 1 + (toll h 1 + toll j 1)))
  let x₄ := 1 + (toll (!d) 1 + (toll (!g) 1 + (toll (!h) 1 + toll k 1)))
  let x₅ := 1 + (toll (!j) 1 + toll (!k) 1)
  let y₀ := 1 + (toll a x₂ + toll b x₃)
  let y₁ := 1 + (toll c x₂ + toll d x₄)
  let y₂ := 1 + (toll (!a) x₀ + (toll (!c) x₁ + (toll e x₃ + toll g x₄)))
  let y₃ := 1 + (toll (!b) x₀ + (toll (!e) x₂ + (toll h x₄ + toll j x₅)))
  let y₄ := 1 + (toll (!d) x₁ + (toll (!g) x₂ + (toll (!h) x₃ + toll k x₅)))
  let y₅ := 1 + (toll (!j) x₃ + toll (!k) x₄)
  y₀ + (y₁ + (y₂ + (y₃ + (y₄ + y₅))))

set_option maxHeartbeats 1600000 in
private theorem orientations : ∀ a b c d e g h j k, 44 ≤ twoSteps a b c d e g h j k := by
  decide +kernel

private def extend (f x : Fin 6 → ℕ) (i : Fin 6) : ℕ :=
  1 + ∑ j, if f j < f i then graph.q i j * x j else 0

private theorem extend_le (f x : Fin 6 → ℕ) (hx : ∀ i, x i ≤ paths graph f i)
    (i : Fin 6) : extend f x i ≤ paths graph f i := by
  rw [paths]
  apply Nat.add_le_add_left
  apply sum_le_sum
  intro j _
  by_cases e : f j < f i
  · rw [dite_eq_left e,ite_eq_left e]
    exact Nat.mul_le_mul_left _ (hx j)
  · simp [e]

set_option maxHeartbeats 1000000 in
theorem path_lower (f : Fin 6 → ℕ) (hf : Function.Injective f) :
    44 ≤ ∑ i, paths graph f i := by
  have h := extend_le f _ (extend_le f (fun _ => 1) (fun i => by rw [paths]; exact Nat.le_add_right _ _))
  refine le_trans ?_ (sum_le_sum (fun i _ => h i))
  have swap (i j : Fin 6) (ne : i ≠ j) : (¬ f j < f i) ↔ f i < f j := by
    have := hf.ne ne
    omega
  have nd (p : Prop) [Decidable p] : (!decide p) = true ↔ ¬p := by simp
  simpa only [twoSteps,toll,extend,sum_six,graph,Matrix.cons_val,
      zero_mul,ite_self,zero_add,add_zero,decide_eq_true_eq,nd,
      swap 0 2 (by decide),swap 0 3 (by decide),swap 1 2 (by decide),
      swap 1 4 (by decide),swap 2 3 (by decide),swap 2 4 (by decide),
      swap 3 4 (by decide),swap 3 5 (by decide),swap 4 5 (by decide)]
    using orientations (decide (f 2 < f 0)) (decide (f 3 < f 0)) (decide (f 2 < f 1))
      (decide (f 4 < f 1)) (decide (f 3 < f 2)) (decide (f 4 < f 2))
      (decide (f 4 < f 3)) (decide (f 5 < f 3)) (decide (f 5 < f 4))

theorem path_value : (∑ i, paths graph order i) = 44 := by
  let x : Fin 6 → ℕ := ![1,3,21,5,1,13]
  have he : ∀ i, extend order x i = x i := by
    simp only [extend,sum_six]
    decide +kernel
  have hx (i : Fin 6) : paths graph order i = x i := by
    induction i using (measure order).wf.induction with
    | h i ih =>
      rw [paths,← he i]
      apply congrArg (1 + ·)
      apply sum_congr rfl
      intro j _
      by_cases e : order j < order i
      · rw [dite_eq_left e,ite_eq_left e,ih j e]
      · simp [e]
  simp only [hx, sum_six]
  decide +kernel

/-- The activation totals pass the static tests at a cost strictly
below the path minimum. This does not exhibit a legal gain table. -/
theorem gap : Cheapest graph order ∧ (∑ i, paths graph order i) = 44 ∧
    (∑ i, (1 + ∑ j, transfers i j)) < ∑ i, paths graph order i := by
  have hi : ∀ i j, order i = order j → i = j := by decide +kernel
  refine ⟨⟨fun i j => hi i j,fun f hf => path_value.trans_le (path_lower f hf)⟩,
    path_value,?_⟩
  rw [certificate.2.1,path_value]
  decide

#print axioms path_lower
#print axioms path_value
#print axioms gap
end Replication.GraphMargin.DelaySun
/- From DelayJoint.lean -/

/-!
# A simultaneous necessary condition on every integer win

The two families of witnesses must fit in the same per-row counts.
This couples the activation and prefix inequalities without assuming
the positive gains within one row are equal.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset

variable {I : Type*} [Fintype I] [DecidableEq I]

structure FitsDelay (G : Graph I) (N : I → ℕ) (d : I → I → ℕ)
    (F : I → Finset I → ℕ) : Prop where
  room : ∀ i, 1 + (∑ j, d i j) ≤ N i
  edge : ∀ i j, 0 < G.q i j →
    (1 + (∑ k, d i k) ≤ d i j + d j i ∧
      G.q i j * (1 + ∑ k, d i k) ≤ (G.q i j + 1) * d i j + d j i) ∨
    (1 + (∑ k, d j k) ≤ d j i + d i j ∧
      G.q i j * (1 + ∑ k, d j k) ≤ (G.q i j + 1) * d j i + d i j)
  pos : ∀ i S, 0 < F i S
  start : ∀ i, F i ∅ = 1
  mono : ∀ i, Monotone (F i)
  bound : ∀ i, F i univ ≤ N i
  law : ∀ i j, i ≠ j → ∀ S T : Finset I, j ∉ S → i ∉ T →
    G.q i j ≤ (F i (insert j S) - F i S) / F j T + (F j (insert i T) - F j T) / F i S

theorem fits_delay {J : Type*} [Fintype J] (G : Graph I)
    (g : I → J → ℝ) (hg : Legal G g) (w : J → ℕ)
    (hw : ∀ i, 0 < ∑ j, g i j * (w j : ℝ)) :
    ∃ N d F, FitsDelay G N d F ∧ (∑ i, N i) ≤ ∑ j, w j := by
  classical
  obtain ⟨legal,win,card⟩ := positions G g hg w hw
  obtain ⟨F,p,s,m,_,budget,b,l⟩ := prefix_rows G _ legal win
  obtain ⟨d,_,r,e⟩ := activation_rows G.q G.diag G.symm _ legal.single win
    (prefix_block G _ legal)
  exact ⟨_,d,F,⟨r,e,p,s,m,b,l⟩,budget.trans_eq card⟩

#print axioms fits_delay
end Replication.GraphMargin
end
/- From DelayExact.lean -/

/-! # Unrestricted integer delay on the 3-sun at forbidden length three -/
noncomputable section
namespace Replication.GraphMargin.DelaySun
open Finset

theorem lower {J : Type*} [Fintype J] (g : Fin 6 → J → ℝ)
    (hg : Legal graph g) (w : J → ℕ) (hw : ∀ i, 0 < ∑ j, g i j * (w j : ℝ)) :
    44 ≤ ∑ j, w j := by
  obtain ⟨N,d,F,h,cost⟩ := fits_delay graph g hg w hw
  refine le_trans (joint_cost N d h.room ?_ F h.pos h.start h.mono h.bound h.law) cost
  intro i j eq
  have e := h.edge i j (by omega)
  rw [eq] at e
  exact e

universe v

theorem unrestricted :
    Cheapest graph order ∧ (∑ i, paths graph order i) = 44 ∧
    Legal graph (gains (ordered graph order)) ∧
    (∀ i, ∑ j, gains (ordered graph order) i j * (paths graph order j : ℝ) = 1) ∧
    ∀ {J : Type v} [Fintype J] (g : Fin 6 → J → ℝ), Legal graph g →
      ∀ w : J → ℕ, (∀ i, 0 < ∑ j, g i j * (w j : ℝ)) →
        (∑ i, paths graph order i) ≤ ∑ j, w j := by
  refine ⟨gap.1,path_value,legal_gains (order_form graph order gap.1.1),?_,?_⟩
  · intro i
    rw [gains_sum (ordered graph order) (fun j => (paths graph order j : ℝ))]
    have he := congrFun (paths_fixed graph order) i
    unfold step at he
    linarith
  · intro J _ g hg w hw
    rw [path_value]
    exact lower g hg w hw

#print axioms lower
#print axioms unrestricted
end Replication.GraphMargin.DelaySun
end
